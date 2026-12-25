#pragma once
#include "codec.h"
#include <algorithm>
#include <array>
#include <cerrno>
#include <chrono>
#include <climits>
#include <csignal>
#include <cstddef>
#include <cstring>
#include <dlfcn.h>
#include <fcntl.h>
#include <linux/filter.h>
#include <linux/seccomp.h>
#include <poll.h>
#include <sched.h>
#include <span>
#include <stdexcept>
#include <string>
#include <sys/mman.h>
#include <sys/prctl.h>
#include <sys/resource.h>
#include <sys/socket.h>
#include <sys/syscall.h>
#include <sys/wait.h>
#include <unistd.h>
#include <vector>

using Bytes = std::vector<uint8_t>;
using View = std::span<const uint8_t>;
using Clock = std::chrono::steady_clock;
using namespace std::chrono_literals;
using std::string;

inline void need(bool ok, const string &reason) {
    if (!ok) throw std::runtime_error(reason);
}

struct Target {
    string path;
    bool cli;
};

struct Result {
    string status;
    Bytes data;
    int64_t ns = 0;
    bool ok() const { return status == "ok"; }
    bool clean() const { return ok() || status == "rejected"; }
};

struct Fd {
    int fd;
    explicit Fd(int n) : fd(n) { need(n >= 0, "fd allocation failed"); }
    Fd(const Fd &) = delete;
    void close_now() { if (fd >= 0) close(fd); fd = -1; }
    ~Fd() { close_now(); }
};

// Place the end of the accessible range exactly at a guard page. Prefix bytes
// before dst are a canary, checked in the parent even if the decoder rejects.
struct Region {
    size_t page = sysconf(_SC_PAGESIZE);
    size_t len, prefix;
    uint8_t *base, *ptr;
    Region(size_t n, bool shared) {
        len = ((n + 64 + page-1) / page + 2)*page;
        base = (uint8_t*)mmap(nullptr, len, PROT_NONE,
                    MAP_ANONYMOUS | (shared ? MAP_SHARED : MAP_PRIVATE), -1, 0);
        need(base != MAP_FAILED, "mmap");
        need(!mprotect(base+page, len-2*page, PROT_READ|PROT_WRITE), "mprotect");
        ptr = base + len-page-n;
        prefix = ptr-(base+page);
        memset(base+page, 0xa5, len-2*page);
    }
    void freeze() { need(!mprotect(base+page, len-2*page, PROT_READ), "freeze"); }
    bool intact() const {
        return std::all_of(base+page, base+page+prefix, [](uint8_t x){return x==0xa5;});
    }
    Region(const Region &) = delete;
    ~Region() { munmap(base, len); }
};

// Enforce single-thread operation in native Linux adapters, including library
// constructors. This is a resource limit, not a sandbox for hostile programs.
static void limit_worker(size_t cap) {
    rlimit core{0,0}, mem{3ULL<<30,3ULL<<30}, output{cap,cap};
    if (setrlimit(RLIMIT_CORE, &core) || setrlimit(RLIMIT_AS, &mem) ||
        setrlimit(RLIMIT_FSIZE, &output)) _exit(125);
#define DENY(n) BPF_JUMP(BPF_JMP|BPF_JEQ|BPF_K, SYS_##n, 0, 1), BPF_STMT(BPF_RET|BPF_K, SECCOMP_RET_TRAP)
    sock_filter rules[]{
        BPF_STMT(BPF_LD|BPF_W|BPF_ABS, offsetof(seccomp_data,nr)),
        DENY(clone), DENY(clone3), DENY(fork), DENY(vfork), DENY(sched_setaffinity),
        BPF_STMT(BPF_RET|BPF_K, SECCOMP_RET_ALLOW)
    };
#undef DENY
    sock_fprog program{(unsigned short)std::size(rules), rules};
    if (prctl(PR_SET_NO_NEW_PRIVS,1,0,0,0) ||
        prctl(PR_SET_SECCOMP,SECCOMP_MODE_FILTER,&program)) _exit(125);
}

static bool readable(int fd, Clock::time_point deadline) {
    pollfd p{fd, POLLIN, 0};
    for (;;) {
        auto remaining = std::chrono::duration_cast<std::chrono::milliseconds>(deadline-Clock::now()).count();
        if (remaining < 0) return false;
        int n = poll(&p, 1, (int)remaining+1);
        if (n >= 0 || errno != EINTR) return n > 0;
    }
}

static Result invoke(const Target &target, bool encode, int level, View input, size_t cap,
                     int timeout_ms, uint8_t fill = 0xa9) {
    // Fork per operation. The codec is never loaded in the verifier process.
    int sockets[2];
    need(!socketpair(AF_UNIX, SOCK_SEQPACKET|SOCK_CLOEXEC, 0, sockets), "socketpair");
    Fd parent(sockets[0]), worker(sockets[1]);
    Region src(target.cli ? 0 : input.size(), false), dst(target.cli ? 0 : cap, true);
    Fd in(memfd_create("input",MFD_CLOEXEC)), out(memfd_create("output",MFD_CLOEXEC));
    if (target.cli) {
        need(write(in.fd,input.data(),input.size())==(ssize_t)input.size() && lseek(in.fd,0,SEEK_SET)==0,"CLI input");
    } else {
        if (!input.empty()) memcpy(src.ptr,input.data(),input.size());
        src.freeze();
        memset(dst.ptr,fill,cap);
    }
    auto lv = std::to_string(level), capacity = std::to_string(cap);
    auto start = Clock::now();
    auto deadline = start + std::chrono::milliseconds(timeout_ms);
    const pid_t pid = fork();
    need(pid >= 0,"fork failed");
    if (pid == 0) {
        parent.close_now();
        limit_worker(cap);
        if (target.cli) {
            if (dup2(in.fd,0)<0 || dup2(out.fd,1)<0) _exit(125);
            execl(target.path.c_str(),target.path.c_str(),encode?"encode":"decode",
                  lv.c_str(),capacity.c_str(),(char*)nullptr);
            _exit(126);
        }
        void *lib = dlopen(target.path.c_str(),RTLD_NOW|RTLD_LOCAL);
        if (!lib) { dprintf(2,"%s\n",dlerror()); _exit(126); }
        auto enc = (decltype(&codec_encode))dlsym(lib,"codec_encode");
        auto dec = (decltype(&codec_decode))dlsym(lib,"codec_decode");
        if (!enc || !dec) _exit(126);
        // A MAP_SHARED region can fault again in the child even if the
        // parent already populated it. Touch every output page before GO.
        memset(dst.ptr,fill,cap);
        char go;
        if (send(worker.fd,"R",1,MSG_NOSIGNAL)!=1 || recv(worker.fd,&go,1,0)!=1) _exit(125);
        size_t count = encode ? enc(src.ptr,input.size(),dst.ptr,cap,level)
                              : dec(src.ptr,input.size(),dst.ptr,cap);
        if (send(worker.fd,&count,sizeof(count),MSG_NOSIGNAL)!=sizeof(count)) _exit(125);
        _exit(0);
    }
    worker.close_now();
    int pidfd = syscall(SYS_pidfd_open, pid, 0);
    if (pidfd < 0) {
        kill(pid,SIGKILL);
        waitpid(pid,nullptr,0);
        throw std::runtime_error("pidfd_open failed, kernel 5.3+ required");
    }
    Fd done(pidfd);
    bool received = false;
    size_t count=0;
    char ready=0;
    if (!target.cli && readable(parent.fd,deadline) && recv(parent.fd,&ready,1,0)==1 && ready=='R') {
        start = Clock::now();
        received = send(parent.fd,"G",1,MSG_NOSIGNAL)==1 && readable(parent.fd,deadline) &&
                   recv(parent.fd,&count,sizeof(count),0)==sizeof(count);
    }
    auto end = Clock::now();
    bool timeout = !readable(done.fd,deadline);
    if (target.cli) end = Clock::now();
    if (timeout) kill(pid,SIGKILL);
    int status=0;
    while (waitpid(pid,&status,0)<0) need(errno==EINTR,"waitpid");
    auto ns = std::chrono::duration_cast<std::chrono::nanoseconds>(end-start).count();
    if (timeout) return {"timeout",{},ns};
    if (WIFSIGNALED(status)) return {"signal-"+std::to_string(WTERMSIG(status)),{},ns};
    if (!dst.intact()) return {"prefix-overwrite",{},ns};
    int code=WEXITSTATUS(status);
    if (target.cli) {
        if (code==1) return {"rejected",{},ns};
        if (code!=0) return {"exit-"+std::to_string(code),{},ns};
        off_t n=lseek(out.fd,0,SEEK_END);
        if (n<0 || (size_t)n>cap) return {"invalid-length",{},ns};
        Bytes data(n);
        need(pread(out.fd,data.data(),n,0)==n, "CLI read");
        return {"ok",std::move(data),ns};
    }
    if (code!=0 || !received) return {"worker-protocol-"+std::to_string(code),{},ns};
    if (count>cap) return {"invalid-length",{},ns};
    if (!count) return {"rejected",{},ns};
    return {"ok",Bytes(dst.ptr,dst.ptr+count),ns};
}

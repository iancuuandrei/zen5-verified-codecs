#!/usr/bin/env python3
"""Aggregate immutable referee output. No corpus files are opened here."""
import argparse
import hashlib
import json
import math
import os
from pathlib import Path
import statistics
import subprocess as sp

root = Path(__file__).resolve().parent
os.chdir(root)
bench = (root/'../../bench').resolve()
os.environ.update(TEMP=str(root/'tmp'), TMP=str(root/'tmp'), TMPDIR=str(root/'tmp'),
                  PYTHONDONTWRITEBYTECODE='1')
folders = ('silesia','holdout_sealed')
pairs = [('misa77',1),('misa77',3),('misa77',6),('zstd',1),('lz4',1),('lz4',9)]
levels = (1,3,6)
seal = '1df77a00a55dfa5a82b22a55443b8bef0b45b1f1ba57d1a214c6af7dee867ec7'

def sha(path):
    with open(path,'rb') as f:
        return hashlib.file_digest(f,'sha256').hexdigest()

def read(path):
    return json.loads(Path(path).read_text())

def need(value, reason):
    if not value:
        raise ValueError(reason)

def equal(a, b):
    need(math.isclose(a,b,abs_tol=1e-8,rel_tol=1e-12),(a,b))

def signed(stem, library, level, reverify):
    report = Path(stem+'.json')
    doc = read(report)
    need(doc['suite']=='all' and doc['cpu']==0 and doc['passes']==5 and doc['level']==level,stem)
    need(doc['pass'] and not doc['error'] and len(doc['files'])==19,stem)
    need(doc['candidate_sha256']==sha(library) and doc['referee_sha256']==sha(bench/'referee/referee'),stem)
    need(doc['corpus_seal_sha256']==seal and doc['flips']==4,stem)
    if reverify:
        sp.run(['python3','verify.py','--report',str(report.resolve())],cwd=bench,check=True)
    sp.run(['sha256sum','-c','--quiet',str(report)+'.sha256'],check=True)
    key = str(report)+'.pub.pem'
    sp.run(['openssl','dgst','-sha256','-verify',key,'-signature',str(report)+'.sig',report],
           stdout=sp.DEVNULL,check=True)
    result = dict(report=str(report),report_sha256=sha(report),public_key_sha256=sha(key),
                  candidate_sha256=sha(library),referee_sha256=doc['referee_sha256'],
                  started_unix=doc['started_unix'],finished_unix=doc['finished_unix'],
                  signature_verified=True,level=level,summary=doc['summary'])
    samples = {f:[] for f in folders}
    if library.name=='as64_astra.so':
        # These rows are deliberately kept separate from the signed evidence.
        log = Path(stem+'.log')
        lines = log.read_text().splitlines()
        need(len(lines)==2*len(doc['files']),('unexpected timing rows',log))
        result['encode_log']=str(log)
        result['encode_log_sha256']=sha(log)
        for file, line, end in zip(doc['files'],lines[::2],lines[1::2],strict=True):
            tag,l,n,p,ns=line.split()
            need((tag,int(l),int(n),int(p))==('AS64_ENCODE',level,file['original_bytes'],file['compressed_bytes']),line)
            need(end==f"{file['corpus']}/{file['file']} complete" and int(ns)>0,end)
            samples[file['corpus']].append(int(ns))
    for corpus,stats in result['summary'].items():
        rows = [r for r in doc['files'] if r['corpus']==corpus]
        total = sum(f['original_bytes'] for f in rows)
        packed = sum(f['compressed_bytes'] for f in rows)
        need(total==stats['original_bytes'] and packed==stats['compressed_bytes'],corpus)
        need(stats['failed_cases']==0 and stats['mutations']==11*len(rows),corpus)
        equal(stats['ratio'],total/packed)
        rates = [total*1000/sum(f['decode_ns'][k] for f in rows) for k in range(5)]
        equal(stats['median_MB_s'],statistics.median(rates))
        stats['decode_median_MB_s']=stats['median_MB_s']
        if samples[corpus]:
            stats['encode_ns_by_file_in_report_order']=samples[corpus]
            stats['encode_ns']=sum(samples[corpus])
            stats['encode_MB_s']=total*1000/stats['encode_ns']
    return result

def published(reference):
    path = bench/'baselines_zen5.json'
    data = read(path)
    meta = data['metadata']
    need(meta['seal']==seal and meta['cpu']==0 and meta['rounds']==3 and meta['decode_passes']==5,'baseline metadata')
    known={(f['corpus'],f['file']):(f['sha256'],f['original_bytes']) for f in read(reference)['files']}
    comparison = {}
    for family, l in pairs:
        key=f'{family}-{l}'
        comparison[key]={}
        for corpus in folders:
            def match(r):
                return (r['corpus'],r['codec'],r['level'])==(corpus,family,l)
            row, = [r for r in data['summary'] if match(r)]
            enc,dec=[],[]
            for trial in range(1,4):
                files=[r for r in data['observations'] if match(r) and r['round']==trial]
                need({(corpus,r['file']):(r['decoded_sha256'],r['original_bytes']) for r in files}==
                     {k:v for k,v in known.items() if k[0]==corpus},key)
                need(all(r['sha256']==r['decoded_sha256'] for r in files),key)
                n=sum(r['original_bytes'] for r in files)
                p=sum(r['compressed_bytes'] for r in files)
                need(n==row['original_bytes'] and p==row['compressed_bytes'],key)
                enc.append(1000*n/sum(r['encode_ns'] for r in files))
                dec.extend(1000*n/sum(r['decode_ns'][k] for r in files) for k in range(5))
            equal(row['ratio'],n/p)
            equal(row['decode_MB_s']['median'],statistics.median(dec))
            equal(row['encode_MB_s']['median'],statistics.median(enc))
            comparison[key][corpus]=dict(original_bytes=n,compressed_bytes=p,ratio=n/p,
                       encode_MB_s=statistics.median(enc),decode_median_MB_s=statistics.median(dec))
    return dict(source='../../bench/baselines_zen5.json',sha256=sha(path),rows=comparison)

def collect(args):
    as64 = {str(l):signed(args.prefix+f'report_L{l}',Path('as64_astra.so'),l,args.reverify) for l in levels}
    compat = read('compatibility.json')
    need(compat['codec_sha256']==sha('as64_astra.so'),'Lean checks apply to another library')
    need((compat['decoded'],compat['malformed_rejected'],compat['lean_decoded'])==(19,25,57),'compatibility')
    same=sum(item['reference_identical'] for item in compat['emitted'])
    need(all(sum(e['level']==level for e in compat['emitted'])==19 for level in levels),'sample sets')
    history=published(as64['3']['report'])
    observations=read(bench/'baselines_zen5.json')['observations']
    refs={}
    for family, l in pairs:
        key=f'{family}-{l}'
        name=args.prefix+f'reference_{family}_L{l}'
        r=signed(name,bench/f'referee/{family}.so',l,args.reverify)
        for folder in folders:
            need(r['summary'][folder]['compressed_bytes']==history['rows'][key][folder]['compressed_bytes'],key)
        archived={(o['corpus'],o['file']):o['compressed_sha256'] for o in observations
                  if o['codec']==family and o['level']==l}
        fresh={(o['corpus'],o['file']):o['compressed_sha256'] for o in read(r['report'])['files']}
        need(archived==fresh,('reference streams changed',key))
        r['matches_published_streams']=True
        refs[key]=r
    gap={}
    for f in folders:
        own=as64['3']['summary'][f]
        other=refs['misa77-3']['summary'][f]
        gap[f]=dict(packed_bytes_saved=other['compressed_bytes']-own['compressed_bytes'],
                    packed_percent_saved=100*(1-own['compressed_bytes']/other['compressed_bytes']),
                    median_decode_percent_change=100*(own['median_MB_s']/other['median_MB_s']-1))
    dis=sp.check_output(['objdump','-d','-M','intel','as64_astra.so'],text=True)
    ops={op:dis.count(op) for op in ('vgf2p8affineqb','vpexpandb','vpcompressb','vpermb')}
    need(min(ops.values())>0,'missing ISA')
    need('OK: 18752 scalar differential cases, 613 round trips, 517 independent size minima'
         in Path('sanitizer.log').read_text(),'missing sanitizer check')
    return dict(codec='AS64',island='Astra',generation=1,platform='AMD Ryzen 9 9955HX, WSL2 Ubuntu',
                source_sha256=sha('as64_avx512.cpp'),candidate_sha256=sha('as64_astra.so'),
                build='g++ -std=c++20 -O3 -march=native -fPIC -shared as64_avx512.cpp -o as64_astra.so',
                compiler='g++ 15.2.0, znver5',opcodes_in_disassembly=ops,
                protocol=dict(cpu=0,passes=5,suite='all',seal_sha256=seal,
                   decode='Signed referee v1, wall time from parent GO to reply. Median of five aggregate passes.',
                   encode='Unsigned steady_clock duration inside codec_encode. One encode per file. Throughput is total source bytes times 1000 divided by summed nanoseconds. Size and order checked against signed records.',
                   baselines='Published direct ctypes calls. Three encode rounds, fifteen timed decode passes. Medians from baselines_zen5.json checked against raw observations.',
                   units='Decimal MB/s, original bytes. Ratio is original bytes divided by packed bytes.'),
                levels=as64,reference_runs=refs,published_baselines=history,
                level3_vs_current_misa77_3=gap,
                validation=dict(golden_decoded=19,malformed_rejected=25,lean_decoded=57,lean_per_level=19,
                    same_encoded_frame_as_lean=same,lean=compat['lean_version'],
                    compatibility_sha256=sha('compatibility.json'),sanitizer_sha256=sha('sanitizer.log'),
                    differential_cases=18752,roundtrips=613,exhaustive_minima=517,
                    mutation_checks=sum(x['mutations'] for lev in as64.values() for x in lev['summary'].values()),
                    signed_failures=sum(x['failed_cases'] for lev in as64.values() for x in lev['summary'].values()),
                    note='The Lean proofs apply to the reference implementation. C++ is tested against that reference. A zero-byte success and rejection share ABI return value zero.'),
                public_trials_sha256=sha('public_trials.json'),
                generation_2=[
                   'Test eight-byte literal copies on text-heavy batches. Measure the extra repair rate and cycles per command.',
                   'Investigate another near-distance source on equal-cost matches when it avoids an overlap. Keep the packed byte count fixed.',
                   'Compare adaptive block boundaries with 65,535-byte pieces before revising the format. A larger history or entropy-coded literals would require a new format and new proofs.'])

def table(rows):
    lines=['| Codec and level | Packed bytes | Ratio | Decode MB/s | Encode MB/s |',
           '|:--|--:|--:|--:|--:|']
    for label, stats in rows:
        enc=stats.get('encode_MB_s')
        encstr='—' if enc is None else f'{enc:,.3f}'
        lines.append(f"| {label} | {stats['compressed_bytes']:,} | {stats['ratio']:.8f}× | "
                     f"{stats['decode_median_MB_s']:,.3f} | {encstr} |")
    return '\n'.join(lines)

def markdown(s,args):
    levels=s['levels']
    refs=s['reference_runs']
    base=s['published_baselines']['rows']
    gap=s['level3_vs_current_misa77_3']
    rows=[]
    def add(paragraph): rows.append(paragraph.strip())
    add('# AS64 on Zen 5 · Astra, generation 1')
    ss,hs=[gap[k] for k in folders]
    add(f"""**AS64 level 3 produced {ss['packed_percent_saved']:.2f}% fewer bytes on Silesia and {hs['packed_percent_saved']:.2f}% fewer on the sealed holdout than misa77 level 3.** Median decode was {ss['median_decode_percent_change']:.2f}% faster on Silesia and {hs['median_decode_percent_change']:.2f}% faster on the holdout in the adjacent CPU 0 referee runs. These are single runs. WSL scheduling, clock speed and other activity can change the ranking.

Level 3 cleared 2.4× on Silesia. No level reached the published 5,257.445 MB/s Silesia record. Level 6 delivered the smallest AS64 stream at {levels['6']['summary']['silesia']['ratio']:.5f}×, short of the 3× goal. Level 6 encoded Silesia at {levels['6']['summary']['silesia']['encode_MB_s']:.3f} MB/s, compared with {levels['3']['summary']['silesia']['encode_MB_s']:.3f} MB/s for level 3.""")
    add('## Referee measurements')
    add("""All runs used the Ryzen 9 9955HX under WSL2 Ubuntu, logical CPU 0, one worker at a time, suite `all` and five timed decodes per file. Rates use decimal MB of original data per second. Each decode rate is the median of five aggregate passes. Each ratio includes the entire frame.

The referee signs sizes and decode durations. It omits encode durations. AS64 logged one internal steady-clock measurement per encode before returning to the worker. The unsigned logs match the level, input size, packed size and file order in the signed reports. Encode throughput divides total original bytes by summed encode time. A dash means the reference adapter supplied no timing for that operation. Published encode medians follow in a separate table.""")
    labels=['Silesia','Sealed holdout']
    for folder,label in zip(folders,labels):
        q=levels['1']['summary'][folder]
        add(f"### {label} · {q['files']} files · {q['original_bytes']:,} bytes")
        data=[(f"[**AS64 {l}**]({lev['report']})",lev['summary'][folder]) for l,lev in levels.items()]
        data.extend((f"[{k}]({lev['report']})",lev['summary'][folder]) for k,lev in refs.items())
        add(table(data))
    add('## Published direct-library baselines')
    add("""The [original table](../../bench/BASELINES.md) used Python ctypes on CPU 0, three shuffled encode rounds and 15 decode observations. The referee measures from the parent's start message to the worker's reply. Timing boundaries and load differ. The current controls reproduced all 114 published compressed-file hashes. The rows below were recomputed from [the archived observations](../../bench/baselines_zen5.json) using the same file hashes as the signed runs.""")
    for folder,label in zip(folders,labels):
        add('### '+label)
        add(table((k,v[folder]) for k,v in base.items()))
    add('## Interoperability and exact capacities')
    add(f"""- C++ reproduced all **19/19** original byte strings from the Lean frames and rejected all **25/25** malformed byte strings exported from `Tests.badCases`. The harness checked manifest lengths and FNV-1a fingerprints.
- Lean 4.37.1 decoded and byte-compared **57/57** C++ streams, all 19 fixtures at each level. {s['validation']['same_encoded_frame_as_lean']} streams also matched the original frame byte-for-byte. The [format](../../competitors/astra_lean/SPEC.md) permits different valid parses. See [per-frame results](compatibility.json).
- The ABI returns zero for both an empty output and a rejection. The [test binary](checks.cpp) separately checks successful parsing of the empty frame and rejection of its truncated version.
- Clang AddressSanitizer and UndefinedBehaviorSanitizer passed [18,752 differential cases, 613 round trips and 517 independent minimum-size comparisons](sanitizer.log). The differential tests include long escapes, malformed planes, maximum command count, random substitutions and short capacities.
- The referee checked 57 original-file encodes, 57 warmups, 285 timed decodes and 627 mutations across AS64 levels. All reports passed `python3 verify.py --report`, including signatures and corpus seals. The Lean proof applies to the reference codec. The C++ implementation has empirical interoperability and bounds tests.""")
    add('### Mutations across both corpora')
    lines=['| Level | Rejected | Accepted with changed output | Accepted unchanged | Failed |',
           '|--:|--:|--:|--:|--:|']
    for l,r in levels.items():
        counts=[sum(row[k] for row in r['summary'].values()) for k in
                ('rejected','accepted_changed','accepted_identical','failed_cases')]
        lines.append('| '+l+' | '+' | '.join(map(str,counts))+' |')
    add('\n'.join(lines))
    add('AS64 has no checksum. A mutation can create another valid frame. The referee checked for crashes and dirty rejections on mutations without an external oracle. The separate scalar differential tests checked acceptance and bytes.')
    add('## Implementation and profiling')
    add("""The [C++20 implementation](as64_avx512.cpp) resets history at 65,535-byte boundaries, emits raw data on a tie, checks the exact side-plane lengths and requires EOF after the zero terminator.

- Level 1 uses a six-byte hash and skips ahead in long literal runs.
- Level 3 follows up to 64 candidates in a four-byte hash chain and defers a match when the next position has a better score.
- Level 6 minimizes serialized cost within each fixed block. Deleting suffixes right to left exposes the longest previous match among the two remaining neighbours. A separate search covers every cheaper distance through 256. The suffix dynamic program includes all length prices at 7, 262, 19 and 274, the unextended literal tail and the 8-byte directory. Equal byte costs favour fewer commands. This does not optimize the choice of block boundaries.

The decoder reconstructs metadata in 64-command batches. GFNI extracts the match field, byte expansion restores the sparse streams, and byte compression lists exceptional lanes when an extension needs a word. Saturating prefix sums determine positions and expose overflow before stores. Distance checks compare the biased offset with the available block history. VPERMB assembles a periodic tile for short overlap and advances by a multiple of the period. The 16-, 32- and 64-byte copies have explicit room checks and a checked tail path.""")
    add('The shipped disassembly contains '+', '.join(f"`{k}` ({v})" for k,v in s['opcodes_in_disassembly'].items())+'. Counts are static instruction sites.')
    add("""The [public tuning log](public_trials.json) records seven rotated direct-call passes on CPU 4 over identical early level 3 streams. Compare within each row because system load changed between tests. All numbers below are Silesia decode MB/s.

| Experiment | First version | Alternate version |
|:--|--:|--:|
| Scalar offsets vs vector offsets, both 32/32 | 1,198 | 1,404 |
| Fixed 32/32 Clang vs adaptive GCC | 3,473 | 3,573 |
| Adaptive GCC vs fourfold unrolling | 3,627 | 3,607 |
| One group vs 12 groups precomputed | 1,753 | 1,666 |

In the same compiler comparison, adaptive Clang measured 3,434 MB/s. The final choice uses GCC with one group at a time. The later lazy search reduced the complete Silesia stream from 87,547,989 to 86,876,977 bytes. No sealed file was opened for tuning.""")
    add('A second build produced a byte-identical shared object. The timings measure the total effect of each change. These tests recorded no hardware branch or store-forwarding counters.')
    add('## Generation 2')
    add('\n'.join(f'{i}. {item}' for i,item in enumerate(s['generation_2'],1)))
    add('## Reproduce and verify')
    add("""Run from this directory. The supplied binary was built with GCC 15.2.0 targeting `znver5`. The scripts keep temporary files here on D. The build script accepts an output parameter so a rebuild can be compared without replacing the signed candidate.

```bash
bash build.sh tmp/rebuilt.so
cmp as64_astra.so tmp/rebuilt.so
python3 -B summarize.py --reverify
```

For the cross-check use PowerShell 7 with the installed Lean toolchain and the existing read-only reference build.

```powershell
.\\cross.ps1
```

The following WSL commands run the sanitizer harness and produce fresh reports using a new prefix. Referee reports cannot be overwritten.

```bash
bash sanitize.sh
bash run_referee.sh repeat_
bash run_controls.sh repeat_
python3 -B summarize.py --prefix repeat_ --reverify
```""")
    add(f"""The [machine-readable results]({args.prefix}summary.json) include per-pass speeds, encode nanoseconds, binary digests, signed report digests and ephemeral public-key digests. Retain the digests independently to detect replacement of an entire bundle.

- Candidate SHA-256 `{s['candidate_sha256']}`
- Source SHA-256 `{s['source_sha256']}`
- Corpus seal SHA-256 `{seal}`""")
    return '\n\n'.join(rows)+'\n'

if __name__=='__main__':
    p=argparse.ArgumentParser()
    p.add_argument('--prefix',default='')
    p.add_argument('--reverify',action='store_true')
    args=p.parse_args()
    need(all(ch.isalnum() or ch in '-_' for ch in args.prefix),'prefix')
    s=collect(args)
    Path(args.prefix+'summary.json').write_text(json.dumps(s,indent=2)+'\n')
    Path(args.prefix+'RESULTS.md').write_text(markdown(s,args))
    print('Compared',len(s['levels']),'AS64 and',len(s['reference_runs']),'reference reports.')


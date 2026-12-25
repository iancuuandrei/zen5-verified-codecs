import ctypes as ct
from pathlib import Path

buffer=ct.create_string_buffer

def codec(path):
    lib = ct.CDLL(str(Path(path).resolve()))
    args = [ct.c_void_p,ct.c_size_t]*2
    lib.codec_decode.argtypes = args
    lib.codec_encode.argtypes = args+[ct.c_int]
    lib.codec_decode.restype = lib.codec_encode.restype = ct.c_size_t
    return lib

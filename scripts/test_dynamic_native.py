"""Compile shared-library fixtures and check ET_DYN correspondence in Lean."""

from pathlib import Path
import ctypes
import shutil
import subprocess
import tempfile


ROOT = Path(__file__).resolve().parents[1]
LEAN = ROOT / "aethel-lean"
IDENTITY_SOURCE = ROOT / "tests/native/dynamic_identity.aethel"
MISMATCH_SOURCE = ROOT / "tests/native/dynamic_identity_mismatch.aethel"


def run(argv, cwd, expected=0):
    result = subprocess.run(argv, cwd=cwd, capture_output=True, timeout=120)
    if result.returncode != expected:
        raise AssertionError(
            f"{argv}: expected exit {expected}, got {result.returncode}\n"
            f"{result.stdout.decode(errors='replace')}"
            f"{result.stderr.decode(errors='replace')}"
        )
    return result.stdout.decode(errors="replace")


def compile_libraries(work):
    zig = shutil.which("zig")
    clang = shutil.which("clang")
    if not zig or not clang:
        raise RuntimeError("test requires zvm-managed Zig 0.17.0 and Clang 17")
    version = run([zig, "version"], ROOT).strip()
    if version != "0.17.0":
        raise RuntimeError(f"expected zvm-managed Zig 0.17.0, found {version}")
    clang_version = run([clang, "--version"], ROOT).splitlines()[0]
    if "clang version 17." not in clang_version:
        raise RuntimeError(f"expected Clang 17, found {clang_version}")

    zig_identity_source = work / "identity.zig"
    zig_identity_source.write_text(
        "export fn aethel_identity(value: u32, output: *u32) callconv(.c) u8 { "
        "output.* = value; return 0; }\n"
    )
    zig_identity = work / "libidentity-zig.so"
    run([zig, "build-lib", "-dynamic", "-O", "ReleaseFast",
         f"-femit-bin={zig_identity}", zig_identity_source], ROOT)

    zig_slice_source = work / "slice.zig"
    zig_slice_source.write_text(
        "export fn aethel_slice_write(ptr: [*]u8, len: usize, value: u8) "
        "callconv(.c) u8 { if (len == 0) return 1; ptr[0] = value; return 0; }\n"
    )
    zig_slice = work / "libslice-zig.so"
    run([zig, "build-lib", "-dynamic", "-O", "ReleaseFast",
         f"-femit-bin={zig_slice}", zig_slice_source], ROOT)

    clang_identity_source = work / "identity.c"
    clang_identity_source.write_text(
        "#include <stdint.h>\n"
        "uint8_t aethel_identity(uint32_t value, uint32_t *output) { "
        "*output = value; return 0; }\n"
    )
    clang_identity = work / "libidentity-clang.so"
    run([clang, "-O2", "-fPIC", "-shared", clang_identity_source,
         "-o", clang_identity], ROOT)

    clang_slice_source = work / "slice.c"
    clang_slice_source.write_text(
        "#include <stddef.h>\n#include <stdint.h>\n"
        "uint8_t aethel_slice_write(uint8_t *ptr, size_t len, uint8_t value) { "
        "if (len == 0) return 1; ptr[0] = value; return 0; }\n"
    )
    clang_slice = work / "libslice-clang.so"
    run([clang, "-O2", "-fPIC", "-shared", clang_slice_source,
         "-o", clang_slice], ROOT)

    return zig_identity, clang_identity, zig_slice, clang_slice


def exercise_host_calls(libraries):
    zig_identity, clang_identity, zig_slice, clang_slice = libraries
    for path in (zig_identity, clang_identity):
        library = ctypes.CDLL(str(path))
        identity = library.aethel_identity
        identity.argtypes = [ctypes.c_uint32, ctypes.POINTER(ctypes.c_uint32)]
        identity.restype = ctypes.c_uint8
        for value in (0, 1, 0xDEADBEEF, 0xFFFFFFFF):
            output = ctypes.c_uint32(0)
            status = identity(value, ctypes.byref(output))
            assert status == 0 and output.value == value, (path, value, status, output.value)

    for path in (zig_slice, clang_slice):
        library = ctypes.CDLL(str(path))
        write_slice = library.aethel_slice_write
        write_slice.argtypes = [ctypes.POINTER(ctypes.c_uint8), ctypes.c_size_t, ctypes.c_uint8]
        write_slice.restype = ctypes.c_uint8
        assert write_slice(None, 0, 0xA5) == 1
        for length in (1, 3):
            memory = (ctypes.c_uint8 * length)(*([0x11] * length))
            status = write_slice(memory, length, 0xA5)
            assert status == 0 and memory[0] == 0xA5
            assert list(memory)[1:] == [0x11] * (length - 1)


def main():
    with tempfile.TemporaryDirectory(prefix="aethel-dynamic-native-") as temp:
        work = Path(temp)
        libraries = compile_libraries(work)
        exercise_host_calls(libraries)

        run(["lake", "env", "lean", "-o",
             ".lake/build/lib/lean/Aethel/Native/DynamicELF.olean",
             "Aethel/Native/DynamicELF.lean"], LEAN)
        run(["lake", "env", "lean", "-o",
             ".lake/build/lib/lean/Aethel/Laws/TypedExpression.olean",
             "Aethel/Laws/TypedExpression.lean"], LEAN)
        run(["lake", "env", "lean", "-o",
             ".lake/build/lib/lean/Aethel/Native/DynamicSlice.olean",
             "Aethel/Native/DynamicSlice.lean"], LEAN)
        run(["lake", "env", "lean", "-o",
             ".lake/build/lib/lean/Aethel/Native/DynamicTypedExpression.olean",
             "Aethel/Native/DynamicTypedExpression.lean"], LEAN)
        output = run(["lake", "env", "lean", "--run", "DynamicNativeCheck.lean",
                      *(str(path) for path in libraries), str(IDENTITY_SOURCE),
                      str(MISMATCH_SOURCE)], LEAN)
        print(output, end="")
        print("host calls matched the independent identity and slice specifications")


if __name__ == "__main__":
    main()

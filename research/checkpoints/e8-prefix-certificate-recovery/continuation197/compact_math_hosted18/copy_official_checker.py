#!/usr/bin/env python3
"""Copy the already-qualified official checker; execute no checker, Lean, or provider."""
from pathlib import Path
import argparse, hashlib, json, os, time

EXPECTED_SHA256 = "4265f596843b1f2e9cce8bcd0a3d2015f1f6dbe4ef578b40fc6489317e2eabf9"

def need(ok, message):
    if not ok: raise RuntimeError(message)

def pin(path):
    n = path.stat().st_size
    git = hashlib.sha1(b"blob " + str(n).encode() + b"\0")
    digest = hashlib.sha256()
    total = 0
    with path.open("rb") as source:
        while True:
            chunk = source.read(1048576)
            if not chunk: break
            total += len(chunk)
            need(total <= n, "Checker changed size during read")
            git.update(chunk); digest.update(chunk)
    need(total == n, "Checker ended before its recorded size")
    return {"git_blob": git.hexdigest(), "bytes": total, "sha256": digest.hexdigest()}

def main(root):
    started = time.monotonic()
    output = root / "runtime-tools"
    output.mkdir(exist_ok=False)
    receipt = {"schema": "p196.root197.official-checker-copy.v1",
               "status": "COPY_STARTED_NO_EXECUTION", "checker_invocations": 0,
               "lean_invocations": 0, "provider_invocations": 0,
               "native_result_modified": False}
    partial = output / "lean4checker.partial"
    try:
        control = json.loads((root / "controls/CONTROL.json").read_bytes())
        runtime = json.loads((root / "evidence/preentry/RUNTIME.json").read_bytes())
        need(runtime["status"] == "QUALIFIED_EXISTING_RUNTIME", "Runtime was not qualified")
        runtime_root = Path(os.environ["RUNNER_TEMP"]) / "p196-2fda-native162/tools/runtime"
        source = runtime_root / "checker/.lake/build/bin/lean4checker"
        need(source.is_file() and not source.is_symlink() and
             source.resolve().is_relative_to(runtime_root.resolve()), "Unsafe checker source")
        expected = runtime["checker"]["pin"]
        need(runtime["checker"]["path"] == str(source) and
             control["runtime"]["checker_sha256"] == expected["sha256"] == EXPECTED_SHA256 and
             control["runtime_checker_copy"]["expected_original_pin"] == expected,
             "Checker differs from the exact qualified original")
        before = pin(source)
        need(before == expected, "Qualified checker bytes changed")
        with source.open("rb") as src, partial.open("xb") as dst:
            while True:
                chunk = src.read(1048576)
                if not chunk: break
                dst.write(chunk)
        copied = pin(partial)
        need(copied == expected and pin(source) == before, "Checker copy is not byte-exact")
        target = output / "lean4checker"
        partial.rename(target)
        target.chmod(0o444)
        receipt.update({"status": "EXACT_OFFICIAL_CHECKER_COPIED_NO_EXECUTION",
                        "source": str(source), "qualified_runtime": pin(root / "evidence/preentry/RUNTIME.json"),
                        "copied_relative": "runtime-tools/lean4checker", "pin": copied,
                        "source_unchanged": True})
    except BaseException as error:
        if partial.exists(): partial.unlink()
        receipt.update({"status": "CHECKER_COPY_FAILED_NO_EXECUTION",
                        "error_type": type(error).__name__, "message": str(error)})
    receipt["elapsed_seconds"] = time.monotonic() - started
    receipt["timing_qualification"] = "Separate data-copy elapsed time; not added to the prior native RESULT."
    text = json.dumps(receipt, indent=2, sort_keys=True) + "\n"
    (output / "CHECKER_COPY_RECEIPT.json").write_text(text)
    print("ROOT197_OFFICIAL_CHECKER_COPY " + json.dumps(receipt, sort_keys=True), flush=True)
    return 0 if receipt["status"] == "EXACT_OFFICIAL_CHECKER_COPIED_NO_EXECUTION" else 1

if __name__ == "__main__":
    parser = argparse.ArgumentParser()
    parser.add_argument("--root", required=True)
    args = parser.parse_args()
    raise SystemExit(main(Path(args.root).resolve()))

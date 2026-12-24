#!/usr/bin/env python3
"""Install the exact accepted 38-module artifact using file checks only."""
import argparse
import hashlib
import json
import os
from pathlib import Path, PurePosixPath
import re
import stat
import sys

PACKET = "research/ci/serotine57_t5_canonical"
BOOTSTRAP_SHA = "c502b1c447ba1f9f5dee335a52b0ba1243b7a9d8ca197c89080f3231918b1b26"
TOOLCHAIN = "leanprover/lean4:v4.19.0"
LEAN_SHA = "92c3d35b5bfaa5e0fea413a775d504cf46cd95e1345df61c2274f76779e7e023"
CHECKER_SHA = "4265f596843b1f2e9cce8bcd0a3d2015f1f6dbe4ef578b40fc6489317e2eabf9"

def need(ok, message):
    if not ok:
        raise ValueError(message)

def sha(raw):
    return hashlib.sha256(raw).hexdigest()

def read(path, maximum=256 * 1024**2):
    path = Path(os.path.abspath(path))
    need(all(not p.is_symlink() for p in (path, *path.parents)), "Symlink rejected")
    info = path.stat()
    need(stat.S_ISREG(info.st_mode) and info.st_size <= maximum, "Invalid input file")
    raw = path.read_bytes()
    need(len(raw) == info.st_size, "Input changed")
    return raw

def member(root, name):
    p = PurePosixPath(name)
    need(not p.is_absolute() and ".." not in p.parts and str(p) == name and "\\" not in name,
         "Invalid artifact path")
    return root / name

def load(path, expected=None):
    raw = read(path, 8 * 1024**2)
    need(expected is None or sha(raw) == expected, "JSON digest mismatch: " + str(path))
    def unique(pairs):
        out = {}
        for k, v in pairs:
            need(k not in out, "Repeated JSON key")
            out[k] = v
        return out
    value = json.loads(raw, object_pairs_hook=unique)
    need(isinstance(value, dict), "JSON object required")
    return value

def save(path, value):
    path.parent.mkdir(parents=True, exist_ok=True)
    temporary = path.with_name(path.name + ".pending")
    temporary.write_text(json.dumps(value, indent=2, sort_keys=True) + "\n")
    os.replace(temporary, path)

def verify(args):
    control = load(args.manifest, args.expected_manifest)
    need(control["mode"] == "REUSE_IMMUTABLE_ACCEPTED_IMPORTS", "Wrong intake mode")
    controls = {r["path"]: r for r in control["files"]}
    need(len(controls) == len(control["files"]), "Repeated control path")
    donor_path = PACKET + "/import-donor.json"
    donor = load(args.repo / donor_path, controls[donor_path]["sha256"])
    need(sha(read(Path(__file__))) == controls[PACKET + "/reuse_imports.py"]["sha256"], "Helper changed")
    need(donor["artifact_id"] == 17795473441 and donor["run_id"] == 51653028348
         and donor["source_commit"] == "b60737af4355da5f1de9d7d3e17041c3e4908c5d"
         and donor["bootstrapped_inputs_sha256"] == BOOTSTRAP_SHA, "Unexpected donor")
    b = load(args.artifact_root / "bootstrapped-inputs.json", BOOTSTRAP_SHA)
    need(b["status"] == "FRESH_IMPORT_BOOTSTRAP_ACCEPTED"
         and b["source_count"] == b["official_replay_count"] == 38, "Incomplete donor")
    need(set(b["modules"]) == set(b["fresh_accepted_keys"]) == set(donor["modules"]), "Module scope mismatch")
    for name, expected in donor["evidence_sha256"].items():
        need(sha(read(member(args.artifact_root, name))) == expected, "Donor evidence mismatch")
    runtime = load(args.runtime_receipt, args.expected_runtime_receipt)
    need(runtime["lean_binary"]["sha256"] == LEAN_SHA
         and runtime["checker_binary"]["sha256"] == CHECKER_SHA
         and runtime["checker_source_commit"] == "e11f65c651edd58d68ba260015d2bfde5102cd7f"
         and runtime["install_provenance"]["archive_sha256"] == "6fe3ce97a58f44e2b3567d455b994eacec5bfe9ae7774f2a573444480ba813fe",
         "Current runtime differs from accepted official runtime")
    need(sha(read(args.toolchain / "bin/lean")) == LEAN_SHA and sha(read(args.checker)) == CHECKER_SHA,
         "Actual runtime binary mismatch")
    need(not (args.toolchain / "lib/lean/P196").exists(), "Runtime P196 shadowing")
    files = {r["path"]: r for r in b["files"]}
    need(len(files) == len(b["files"]) == 306 and sum(r["bytes"] for r in files.values()) < 128 * 1024**2,
         "Unexpected inventory size")
    allowed = {"objects/lean/lean-toolchain", "objects/lean/.lake/kernel-replay-ok.json"}
    for module in donor["modules"]:
        need(re.fullmatch(r"P196(?:\.[A-Za-z0-9_]+)+", module) is not None, "Invalid module")
        stem = module.replace(".", "/")
        allowed.add("objects/lean/" + stem + ".lean")
        allowed.update("objects/lean/.lake/build/lib/lean/" + stem + s
                       for s in (".olean", ".trace", ".ilean", ".olean.hash", ".ilean.hash"))
        allowed.update("objects/lean/.lake/build/ir/" + stem + s for s in (".c", ".c.hash"))
    need(set(files) == allowed, "Missing or extra import file")
    actual = set()
    for path in (args.artifact_root / "objects").rglob("*"):
        need(not path.is_symlink(), "Artifact symlink")
        if path.is_file():
            actual.add(path.relative_to(args.artifact_root).as_posix())
    need(actual == allowed, "Uninventoried artifact object")
    for name, row in files.items():
        raw = read(member(args.artifact_root, name))
        need(len(raw) == row["bytes"] and sha(raw) == row["sha256"], "Inventory hash mismatch")
    need(read(args.repo / "lean/lean-toolchain").decode().strip() == TOOLCHAIN
         and read(args.artifact_root / "objects/lean/lean-toolchain").decode().strip() == TOOLCHAIN,
         "Toolchain text mismatch")
    ledger = load(args.artifact_root / "accepted-ledger.json")
    need(ledger == b["fresh_accepted_keys"] == load(args.artifact_root / "objects/lean/.lake/kernel-replay-ok.json"),
         "Fresh ledger mismatch")
    for module, pin in donor["modules"].items():
        stem = module.replace(".", "/")
        src = read(args.artifact_root / ("objects/lean/" + stem + ".lean"))
        need(src == read(args.repo / ("lean/" + stem + ".lean")) and sha(src) == pin["source_sha256"], "Source mismatch")
        obj = read(args.artifact_root / ("objects/lean/.lake/build/lib/lean/" + stem + ".olean"))
        trace = read(args.artifact_root / ("objects/lean/.lake/build/lib/lean/" + stem + ".trace"))
        r = b["modules"][module]
        need(sha(TOOLCHAIN.encode() + obj + trace) == ledger[module] == pin["fresh_kernel_key"] == r["fresh_kernel_key"]
             and sha(obj) == pin["object_sha256"] == r["object_sha256"]
             and sha(trace) == pin["trace_sha256"] == r["trace_sha256"]
             and sha(src) == r["source_sha256"], "Fresh object identity mismatch")
        need(load(args.artifact_root / "receipts" / (module + ".json")) == r
             and r["status"] == "FRESH_OBJECT_OFFICIALLY_REPLAYED", "Module receipt mismatch")
        replay = r["replay"]
        log = read(member(args.artifact_root, replay["log"]))
        need(replay["status"] == "PASSED" and replay["returncode"] == 0
             and not replay["timed_out"] and not replay["interrupted"]
             and replay["process_group_cleanup"] == "REAPED"
             and len(log) == replay["log_bytes"] and sha(log) == replay["log_sha256"]
             and re.findall(r"(?m)^replaying\s+(\S+)\s*$", log.decode()) == [module], "Official replay evidence mismatch")
    return b, files

def main():
    parser = argparse.ArgumentParser(description=__doc__)
    for name in ("repo", "artifact-root", "manifest", "toolchain", "checker", "runtime-receipt", "output"):
        parser.add_argument("--" + name, type=Path, required=True)
    parser.add_argument("--expected-manifest", required=True)
    parser.add_argument("--expected-runtime-receipt", required=True)
    parser.add_argument("--check-installed", action="store_true")
    args = parser.parse_args()
    for key, value in vars(args).items():
        if isinstance(value, Path):
            setattr(args, key, Path(os.path.abspath(value)))
    need(not args.output.exists() and not args.output.is_symlink()
         and not any(args.output.is_relative_to(p) for p in (args.repo, args.artifact_root, args.toolchain)),
         "Use a fresh external output directory")
    args.output.mkdir(parents=True)
    result = {"status": "INPUT_BINDING", "old_dependency_builds": 0, "old_dependency_replays": 0,
              "native_invocations": [], "copied_files": [], "errors": []}
    save(args.output / "progress.json", result)
    try:
        bootstrap, files = verify(args)
        copies = {name: row for name, row in files.items() if name.startswith("objects/lean/.lake/")}
        need(len(copies) == 267, "Unexpected Lake cache size")
        if not args.check_installed:
            cache = args.repo / "lean/.lake"
            need(not cache.exists() and not cache.is_symlink(), "Refusing to overlay a Lake environment")
            for name, row in sorted(copies.items(), key=lambda item: item[0].endswith("kernel-replay-ok.json")):
                dest = member(args.repo, name[len("objects/"):])
                dest.parent.mkdir(parents=True, exist_ok=True)
                with dest.open("xb") as stream:
                    stream.write(read(member(args.artifact_root, name)))
                need(sha(read(dest)) == row["sha256"], "Copied file mismatch")
                result["copied_files"].append(name[len("objects/"):])
                save(args.output / "progress.json", result)
        for name, row in copies.items():
            dest = member(args.repo, name[len("objects/"):])
            if args.check_installed and name.endswith("kernel-replay-ok.json"):
                current = load(dest)
                need(all(current.get(m) == k for m, k in bootstrap["fresh_accepted_keys"].items()), "Old replay key changed")
            else:
                raw = read(dest)
                need(len(raw) == row["bytes"] and sha(raw) == row["sha256"], "Installed object identity changed")
        result.update(status="INSTALLED_IMPORT_IDENTITIES_UNCHANGED" if args.check_installed else "ACCEPTED_IMPORT_ARTIFACT_INSTALLED",
                      artifact_id=17795473441, run_id=51653028348, bootstrapped_inputs_sha256=BOOTSTRAP_SHA,
                      module_count=38, inventory_file_count=306, fresh_accepted_keys=bootstrap["fresh_accepted_keys"],
                      runtime_receipt_sha256=args.expected_runtime_receipt)
        save(args.output / "accepted-intake.json", result)
        save(args.output / "progress.json", result)
        print(json.dumps({k: v for k, v in result.items() if k not in ("copied_files", "fresh_accepted_keys")}), flush=True)
        return 0
    except BaseException as error:
        result["status"] = "IMPORT_INTAKE_FAILED"
        result["errors"].append({"type": type(error).__name__, "message": str(error)})
        save(args.output / "progress.json", result)
        print(type(error).__name__ + ": " + str(error), file=sys.stderr, flush=True)
        return 1

if __name__ == "__main__":
    raise SystemExit(main())

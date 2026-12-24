#!/usr/bin/env python3
"""Copy or postcheck the seven immutable 46679bd7 modules; data operations only."""
import argparse
from pathlib import Path
import sys
from reuse_imports import load, member, need, read, save, sha, TOOLCHAIN, LEAN_SHA, CHECKER_SHA

PACKET = "research/ci/serotine57_t5_canonical"
EVIDENCE = "_temp/serotine57-t5-gauge-verification/"
LEAN = "p196-algorithm/p196-algorithm/lean/"
COMMIT = "46679bd7dc43e0446bc28832cdd8ca9e7c8bcf1b"
REPORT_SHA = "226ee2d70de4640678938ee39d6e303f30c7e7cd04f74b171eef1745b1e928e3"
MODULES = ["P196.X07FiveReturnFullGauge." + n for n in ("Source", "Width", "Residue", "Main", "Ancestry", "Exit", "FastAbsorption")]

def main():
    parser = argparse.ArgumentParser(description=__doc__)
    for name in ("repo", "artifact-root", "manifest", "runtime-receipt", "output"):
        parser.add_argument("--" + name, type=Path, required=True)
    parser.add_argument("--expected-manifest", required=True)
    parser.add_argument("--expected-runtime-receipt", required=True)
    parser.add_argument("--check-installed", action="store_true")
    args = parser.parse_args()
    args.repo, args.artifact_root, args.output = args.repo.absolute(), args.artifact_root.absolute(), args.output.absolute()
    need(not args.output.exists() and not args.output.is_symlink()
         and not any(args.output.is_relative_to(p) for p in (args.repo, args.artifact_root)), "Fresh external output required")
    args.output.mkdir(parents=True)
    result = {"status": "BINDING", "native_invocations": [], "old_dependency_builds": 0,
              "old_dependency_replays": 0, "copied_files": [], "errors": []}
    save(args.output / "progress.json", result)
    try:
        control = load(args.manifest, args.expected_manifest)
        pins = {r["path"]: r for r in control["files"]}
        need(len(pins) == len(control["files"]), "Repeated control path")
        need(sha(read(Path(__file__))) == pins[PACKET + "/reuse_seven.py"]["sha256"], "Overlay helper changed")
        need(sha(read(Path(__file__).with_name("reuse_imports.py"))) == "079f2ac45d168db76f82938ea0860e5bb9bb3a253849873bf7797a7bc20fcc88", "Shared helpers changed")
        donor = load(args.repo / PACKET / "accepted-seven-donor.json", pins[PACKET + "/accepted-seven-donor.json"]["sha256"])
        need(donor["artifact_id"] == 17798464034 and donor["run_id"] == 51662496770
             and donor["source_commit"] == COMMIT and donor["canonical_report_sha256"] == REPORT_SHA, "Wrong seven-module donor")
        inventory = {r["path"]: r for r in donor["files"]}
        need(len(inventory) == len(donor["files"]) == 96 and sum(r["bytes"] for r in inventory.values()) < 8 * 1024**2, "Wrong artifact inventory")
        actual = set()
        for path in args.artifact_root.rglob("*"):
            need(not path.is_symlink(), "Artifact symlink")
            if path.is_file(): actual.add(path.relative_to(args.artifact_root).as_posix())
        need(actual == set(inventory), "Uninventoried artifact file")
        for name, pin in inventory.items():
            raw = read(member(args.artifact_root, name))
            need(len(raw) == pin["bytes"] and sha(raw) == pin["sha256"], "Artifact byte mismatch")
        report = load(args.artifact_root / EVIDENCE / "verification.json", REPORT_SHA)
        phases = report["phases"]
        need(report["status"] == "passed" and not report["errors"] and report["source_commit"] == COMMIT
             and report["toolchain"] == TOOLCHAIN and all(phases[p]["status"] == "passed" for p in ("rules", "build", "kernel_replay", "axioms")), "Unaccepted donor report")
        replay = phases["kernel_replay"]
        need(replay["module_count"] == 7 and replay["requested_replay_count"] == 1
             and replay["accepted_unchanged_count"] == 6 and replay["incomplete_count"] == 0
             and phases["axioms"]["endpoint_entries_checked"] == 43, "Incomplete donor checks")
        keys = replay["accepted_module_keys"]
        need(set(keys) == set(MODULES) and keys == donor["accepted_seven_keys"], "Wrong accepted key scope")
        need(set(report["endpoint_audits"]) == {"X07FiveReturnFullGauge", "X07FiveReturnFullGaugeExit", "X07FiveReturnFullGaugeFastAbsorption"}, "Wrong donor audit scope")
        for project, count in (("X07FiveReturnFullGauge", 30), ("X07FiveReturnFullGaugeExit", 6), ("X07FiveReturnFullGaugeFastAbsorption", 7)):
            audit = report["endpoint_audits"][project]
            need(len(audit["requested"]) == count and set(audit["requested"]) == set(audit["observed_axioms"])
                 and all(set(v) <= {"propext", "Quot.sound", "Classical.choice"} for v in audit["observed_axioms"].values()), "Donor axiom audit mismatch")
        runtime = load(args.runtime_receipt, args.expected_runtime_receipt)
        need(runtime["lean_binary"]["sha256"] == LEAN_SHA and runtime["checker_binary"]["sha256"] == CHECKER_SHA
             and sha(read(runtime["lean_binary"]["path"])) == LEAN_SHA and sha(read(runtime["checker_binary"]["path"])) == CHECKER_SHA, "Runtime identity mismatch")
        old = donor["old38_keys"]
        accepted = dict(old, **keys)
        need(len(old) == 38 and len(accepted) == 45
             and load(args.artifact_root / LEAN / ".lake/kernel-replay-ok.json") == accepted, "Donor ledger mismatch")
        ledger_path = args.repo / "lean/.lake/kernel-replay-ok.json"
        current = load(ledger_path)
        need(all(current.get(m) == k for m, k in (accepted if args.check_installed else old).items()), "Accepted keys changed")
        if not args.check_installed: need(current == old, "Overlay requires precisely the accepted old38 environment")
        copies = []
        need(read(args.repo / "lean/lean-toolchain").decode().strip() == TOOLCHAIN, "Current toolchain text changed")
        for module in MODULES:
            stem = module.replace(".", "/")
            src = read(args.artifact_root / LEAN / (stem + ".lean"))
            need(src == read(args.repo / "lean" / (stem + ".lean")) and sha(src) == donor["source_sha256"][module] == report["source_modules_sha256"][module], "Accepted source changed")
            lib, ir = ".lake/build/lib/lean/" + stem, ".lake/build/ir/" + stem
            need(sha(TOOLCHAIN.encode() + read(args.artifact_root / LEAN / (lib + ".olean")) + read(args.artifact_root / LEAN / (lib + ".trace"))) == keys[module], "Accepted object key mismatch")
            for rel in [lib + s for s in (".olean", ".trace", ".ilean", ".olean.hash", ".ilean.hash")] + [ir + s for s in (".c", ".c.hash")]:
                dest = args.repo / "lean" / rel
                raw = read(args.artifact_root / LEAN / rel)
                if args.check_installed: need(read(dest) == raw, "Accepted Lake file changed")
                else: need(not dest.exists() and not dest.is_symlink(), "Refusing an existing seven-module object")
                copies.append((dest, raw))
        need(len(copies) == 49, "Wrong Lake overlay size")
        if not args.check_installed:
            for dest, raw in copies:
                dest.parent.mkdir(parents=True, exist_ok=True)
                with dest.open("xb") as stream: stream.write(raw)
                need(read(dest) == raw, "Copied object changed")
                result["copied_files"].append(dest.relative_to(args.repo).as_posix())
            save(ledger_path, accepted)
        result.update(status="ACCEPTED_SEVEN_IDENTITIES_UNCHANGED" if args.check_installed else "ACCEPTED_SEVEN_INSTALLED",
                      artifact_id=17798464034, run_id=51662496770, canonical_report_sha256=REPORT_SHA,
                      module_count=7, preserved_old_module_count=45, accepted_seven_keys=keys)
        save(args.output / "accepted-intake.json", result)
        save(args.output / "progress.json", result)
        return 0
    except BaseException as error:
        result.update(status="SEVEN_OVERLAY_FAILED", errors=[{"type": type(error).__name__, "message": str(error)}])
        save(args.output / "progress.json", result)
        print(type(error).__name__ + ": " + str(error), file=sys.stderr)
        return 1

if __name__ == "__main__":
    raise SystemExit(main())

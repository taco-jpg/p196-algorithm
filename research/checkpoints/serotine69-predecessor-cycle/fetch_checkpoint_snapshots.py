#!/usr/bin/env python3
"""Recover exact historical Git objects required by the unchanged checkpoint audit."""
from pathlib import Path
import argparse, ast, hashlib, json, os, re, subprocess, time

ROOT = Path(__file__).resolve().parents[3]
AUDIT_SHA256 = "4a26a476be19051585573a5ed5d4885a848c278b3a65954b927af5b306fcee11"
EXPECTED = {
    "39e7ef50f24e0034472ea72c41fae81991c9eba7",
    "4d4dd7f7a6b7310187c28fd19a79ecd81b584b27",
    "6fc94219c960aa020db5b655f49dc0790e2b6b50",
    "8c5dc0244a1106a1f4a543fb109d75f07477cebf",
    "8f7276c5772cedfd5fdc7e7c0b9b9198bd08eaa7",
    "9ff57c54751da220f1d2b1bac9e7774ccca7d0e6",
    "ac6c154bdc8d5c9a4dafc08ffba9e34579f28476",
    "e879d8e8ca113534f8f0ad56649d1719d42c3b74",
    "ea713112f7766907e748751b1c599da42edd0c15",
    "f53d96cfc8711d27bf2c3088667bcd0af26a66ed",
}

def sha(data):
    return hashlib.sha256(data).hexdigest()

def git(root, *args):
    return subprocess.check_output(["git", "-C", str(root), *args])

def plan(root):
    raw = (root / "tools/audit_checkpoints.py").read_bytes()
    assert sha(raw) == AUDIT_SHA256, "audit differs from the reviewed source"
    names = {"HISTORICAL_TRANSPORT_BINDINGS", "HISTORICAL_CHECKPOINT_DOCUMENTS", "COMPACT21_RECOVERY_SOURCE"}
    values = {}
    for node in ast.parse(raw).body:
        if isinstance(node, ast.Assign):
            for target in node.targets:
                if isinstance(target, ast.Name) and target.id in names:
                    values[target.id] = ast.literal_eval(node.value)
    assert set(values) == names
    reasons = {}
    def add(commit, reason):
        assert isinstance(commit, str) and re.fullmatch(r"[0-9a-f]{40}", commit)
        reasons.setdefault(commit, []).append(reason)
    for path, binding in values["HISTORICAL_TRANSPORT_BINDINGS"].items():
        add(binding["output_commit"], "audit historical transport: " + path)
    for path, binding in values["HISTORICAL_CHECKPOINT_DOCUMENTS"].items():
        add(binding["source_commit"], "audit historical documentation: " + path)
    add(values["COMPACT21_RECOVERY_SOURCE"], "audit original compact21 negative sources")
    for path, key in (
        ("reports/research/W20ScalarT240/source_manifest.json", "verified_source_commit"),
        ("reports/research/W20PairedEndSupport/source_manifest.json", "source_commit"),
        ("reports/research/W20ScalarT240PhaseMass/source-review.json", "original_commit"),
    ):
        add(json.loads((root / path).read_text())[key], path + ":" + key)
    assert set(reasons) == EXPECTED, "snapshot plan differs from the reviewed ten pins"
    return [{"commit": commit, "reasons": sorted(reasons[commit])} for commit in sorted(reasons)]

def write(path, value):
    path.parent.mkdir(parents=True, exist_ok=True)
    temporary = path.with_suffix(path.suffix + ".tmp")
    temporary.write_text(json.dumps(value, indent=2) + "\n")
    temporary.replace(path)

def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--root", type=Path, default=ROOT)
    parser.add_argument("--plan-only", action="store_true")
    parser.add_argument("--report", type=Path)
    args = parser.parse_args()
    root = args.root.resolve()
    records = plan(root)
    report_path = args.report or Path(os.environ.get("RUNNER_TEMP", ".")) / "r69-completion-evidence/checkpoint-snapshot-recovery.json"
    before_head = git(root, "rev-parse", "HEAD").decode().strip()
    before_status = git(root, "status", "--porcelain", "--untracked-files=no")
    report = {"status": "planned" if args.plan_only else "running", "head": before_head,
              "audit_sha256": AUDIT_SHA256, "script_sha256": sha(Path(__file__).read_bytes()),
              "mode": "plan-only" if args.plan_only else "fetch-missing-exact-snapshots",
              "snapshot_count": len(records), "snapshots": records,
              "native_proof_invocations": 0, "historical_manifests_modified": False,
              "mathematical_acceptance_claimed": False}
    write(report_path, report)
    if args.plan_only:
        print(json.dumps({"status": "planned", "snapshot_count": len(records), "report": str(report_path)}))
        return
    try:
        for row in records:
            commit = row["commit"]
            probe = subprocess.run(["git", "-C", str(root), "cat-file", "-e", commit + "^{commit}"], capture_output=True)
            row["was_present"] = probe.returncode == 0
            if probe.returncode:
                command = ["git", "-C", str(root), "fetch", "--no-tags", "--depth=1", "origin", commit]
                row["command"] = command
                started = time.monotonic()
                log = report_path.parent / ("snapshot-fetch-" + commit + ".log")
                with log.open("wb") as stream:
                    result = subprocess.run(command, stdout=stream, stderr=subprocess.STDOUT, timeout=300)
                row.update(returncode=result.returncode, seconds=time.monotonic() - started,
                           log=log.name, log_sha256=sha(log.read_bytes()))
                write(report_path, report)
                assert result.returncode == 0, "historical snapshot fetch failed: " + commit
            assert git(root, "rev-parse", commit + "^{commit}").decode().strip() == commit
            row["status"] = "available"
            write(report_path, report)
        assert git(root, "rev-parse", "HEAD").decode().strip() == before_head
        assert git(root, "status", "--porcelain", "--untracked-files=no") == before_status
        report["status"] = "passed"
    except Exception as error:
        report.update(status="failed", error=str(error))
        raise
    finally:
        write(report_path, report)
    print(json.dumps({"status": "passed", "snapshot_count": len(records), "report": str(report_path)}))

if __name__ == "__main__":
    main()

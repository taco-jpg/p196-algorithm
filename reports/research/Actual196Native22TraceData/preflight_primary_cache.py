"""Read-only exact-key preflight for publication reconciliation.
The original verifier and its accepted ledger are not modified.
"""
import argparse
import hashlib
import json
from pathlib import Path

EXPECTED_REPORT_SHA256 = "7382234328dfc919ca8623b4dcbd1e81221bb4ae7e555794969fc614c59cfaef"
EXPECTED_SOURCE_COMMIT = "2ca4ecf9e7d2987d428b46809a715f64e5df1ef8"

def require(ok, message):
    if not ok:
        raise SystemExit(message)

def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("--receipt", type=Path, required=True)
    args = parser.parse_args()
    directory = Path("reports/research/Actual196Native22TraceData")
    raw = (directory / "verification.json").read_bytes()
    require(hashlib.sha256(raw).hexdigest() == EXPECTED_REPORT_SHA256,
            "Original fresh verification receipt changed")
    report = json.loads(raw)
    manifest = json.loads((directory / "publication_manifest.json").read_text())
    require(report["status"] == "passed" and not report["errors"], "Primary gate did not pass")
    require(report["source_commit"] == EXPECTED_SOURCE_COMMIT, "Wrong primary source")
    replay = report["phases"]["kernel_replay"]
    require(replay["requested_replay_count"] == 23 and replay["accepted_unchanged_count"] == 0
            and replay["incomplete_count"] == 0 and replay["status"] == "passed",
            "The exact original 23 fresh checks are required")
    require(report["phases"]["axioms"]["endpoint_entries_checked"] == 1
            and report["phases"]["axioms"]["status"] == "passed", "Wrong primary axiom audit")
    require(len(manifest["modules"]) == 23, "Wrong current source scope")
    ledger = json.loads(Path("lean/.lake/kernel-replay-ok.json").read_text())
    toolchain = Path("lean/lean-toolchain").read_text().strip()
    require(toolchain == report["toolchain"], "Pinned toolchain changed")
    rows = []
    for row in manifest["modules"]:
        module = row["module"]
        source = Path(row["path"]).read_bytes()
        require(hashlib.sha256(source).hexdigest() == row["source_sha256"]
                == report["source_modules_sha256"][module], "Source changed: " + module)
        base = Path("lean/.lake/build/lib/lean") / module.replace(".", "/")
        obj = Path(str(base) + ".olean")
        trace = Path(str(base) + ".trace")
        require(obj.is_file(), "Accepted object is absent: " + module)
        digest = hashlib.sha256(toolchain.encode())
        with obj.open("rb") as handle:
            for block in iter(lambda: handle.read(1 << 20), b""):
                digest.update(block)
        if trace.exists():
            digest.update(trace.read_bytes())
        key = digest.hexdigest()
        require(key == replay["accepted_module_keys"][module] == ledger.get(module),
                "Accepted object, ledger or exact primary key changed: " + module)
        rows.append({"module": module, "accepted_key": key})
    record = {
        "schema": "p196-native22-trace-primary-object-reuse-v1",
        "status": "PASS_EXACT_23_ACCEPTED_OBJECTS",
        "primary_run_id": 51601125356,
        "primary_report_sha256": EXPECTED_REPORT_SHA256,
        "modules": rows,
        "ledger_writes": 0,
        "lean_invocations": 0,
        "proof_acceptance": "Unchanged canonical verifier remains authoritative."
    }
    args.receipt.parent.mkdir(parents=True, exist_ok=True)
    args.receipt.write_text(json.dumps(record, indent=2) + "\n")
    print(json.dumps({"status": record["status"], "modules": len(rows)}))

if __name__ == "__main__":
    main()

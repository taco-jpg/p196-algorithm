"""Read-only receipt/hash verification of the one authorized hosted run.

No subprocesses, network calls, Lean execution, or active-tree writes.
Extract the downloaded ZIP safely before invoking this reader with its directory.
"""
import argparse
import hashlib
import json
from pathlib import Path
import re

RUN_ID = "51655551011"
HEAD = "b28ab8e931901269d86825478b851b2846f4c19f"
RUNNER = "d046aab369ca51d558a4d27505a0c0dff07c897abca1aedc9a881b580836dfab"
CONTRACT = "c07f7344a11e0754019a383884e19bcb1addb1a0e7ac2db4d6c722e3ec9af3b4"
ARCHIVE = "d2ea756b3c5023a6f50910a03ce64b040e772d966ae82713ddf90f576912a1f8"

def digest(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()

def read(path):
    return json.loads(path.read_text())

def require(condition, message):
    if not condition:
        raise ValueError(message)

def verify(root):
    candidates = list(root.rglob("attempt001/receipt.json"))
    require(len(candidates) == 1, "Expected one terminal attempt receipt")
    output = candidates[0].parent
    receipt = read(candidates[0])
    contract_path = output / "gate_contract.json"
    require(digest(contract_path) == CONTRACT, "Contract bytes mismatch")
    c = read(contract_path)
    require(digest(output / "gate_hosted_third.py.txt") == RUNNER, "Runner bytes mismatch")
    require(receipt["contract_sha256"] == CONTRACT, "Receipt contract pin mismatch")
    require(receipt["runner_sha256"] == RUNNER, "Receipt runner pin mismatch")
    require(receipt["input_archive_sha256"] == ARCHIVE, "Input archive pin mismatch")
    require(receipt["github"]["GITHUB_SHA"] == HEAD, "Source commit mismatch")
    require(receipt["github"]["GITHUB_RUN_ID"] == RUN_ID, "Run ID mismatch")
    require(receipt["github"]["GITHUB_RUN_ATTEMPT"] == "1", "Run attempt mismatch")
    require(receipt["source_sha256"] == c["source_sha256"], "Source receipt mismatch")
    source = output / "OriginalThird.source.lean.txt"
    if source.exists():
        require(digest(source) == c["source_sha256"], "Retained source mismatch")
        require(source.stat().st_size == c["source_bytes"], "Retained source size mismatch")
    stages = []
    for row in receipt["stages"]:
        require(read(output / (row["name"] + ".json")) == row, "Stage JSON mismatch: " + row["name"])
        if "log_sha256" in row:
            log = output / row["log"]
            require(digest(log) == row["log_sha256"], "Stage log hash mismatch: " + row["name"])
            require(log.stat().st_size == row["log_bytes"], "Stage log size mismatch: " + row["name"])
        stages.append({key: row.get(key) for key in ["name", "status", "returncode", "stop_reason", "wall_seconds", "log_sha256"]})
    result = {"run_id": RUN_ID, "source_commit": HEAD, "receipt_status": receipt["status"],
              "receipt_sha256": digest(candidates[0]), "source_sha256": c["source_sha256"],
              "stages": stages, "local_native_processes": 0, "ci_dispatches": 0, "ref_mutations": 0,
              "canonical_gate": False, "p196_decided": False}
    if receipt["status"] != "PASS_SCOPED":
        require(not receipt.get("retained_object", {}).get("accepted", False), "Failed object marked accepted")
        result.update(status="VERIFIED_FAILURE_EVIDENCE", failure_reason=receipt.get("failure_reason"),
                      failure_phase=receipt.get("phase"), verified_mathematical_result=False)
        return result
    require(source.exists(), "Successful target source missing")
    require(receipt["endpoints"] == c["endpoints"] and len(c["endpoints"]) == 25, "Endpoint pin mismatch")
    require(receipt["mode"] == "hosted_gate", "Non-hosted receipt")
    require(receipt["same_object_replay"] is True, "No same-object replay")
    require(all(s["status"] == "PASS" and s["returncode"] == 0 and s["stop_reason"] == "EXIT" for s in stages), "A successful receipt includes failed stages")
    require([s["name"] for s in stages if not s["name"].startswith("setup_")] == ["compile", "replay", "audit"], "Unexpected proof stages")
    obj = output / "OriginalThird.olean"
    obj_hash = digest(obj)
    require(obj_hash == receipt["object_sha256"] == receipt["retained_object"]["sha256"], "Target object hash mismatch")
    require(obj.stat().st_size == receipt["object_bytes"] == receipt["retained_object"]["bytes"], "Target object size mismatch")
    require(receipt["retained_object"]["accepted"] is True, "Successful object not accepted")
    expected_imports = [{"module": r["module"], "source_sha256": r["source_sha256"], "object_sha256": r["object_sha256"]} for r in c["accepted_imports"]]
    roots = []
    for name in ["imports-before.json", "imports-after-compile.json", "imports-after-replay.json", "imports-after-audit.json"]:
        check = read(output / name)
        require(check["status"] == "PASS_EXACT_INPUT_OBJECTS", "Import-check status mismatch")
        require(check["imports"] == expected_imports, "Accepted import pair mismatch: " + name)
        require(check["target_source_sha256"] == c["source_sha256"], "Import-check source mismatch")
        require(check["target_object_sha256"] == (None if name == "imports-before.json" else obj_hash), "Same-object checkpoint mismatch")
        require(check["regular_objects_only"] is True, "Nonregular object inventory")
        roots.append(check["sole_project_LEAN_PATH"])
    require(len(set(roots)) == 1 and roots[0] == receipt["proof_environment"]["LEAN_PATH"], "Multiple project roots")
    replay = (output / "replay.log").read_text()
    require(re.findall(r"^replaying (\S+)\s*$", replay, re.M) == [c["module"]], "Official replay inventory mismatch")
    replay_command = next(s for s in receipt["stages"] if s["name"] == "replay")["command"]
    require(replay_command[1:] == ["--verbose", c["module"]], "Official replay command mismatch")
    audit_source = output / "OriginalThird.imported-audit.lean.txt"
    expected_audit = "import " + c["module"] + "\n" + "\n".join("#print axioms " + n for n in c["endpoints"]) + "\n"
    require(audit_source.read_text() == expected_audit, "Imported audit source mismatch")
    require(digest(audit_source) == receipt["audit"]["source_sha256"], "Imported audit source hash mismatch")
    pattern = r"'([^'\n]+)'\s+(?:does not depend on any axioms|depends on axioms:\s*\[([^\]]*)\])"
    inventory = [{"theorem": m.group(1), "axioms": [a.strip() for a in (m.group(2) or "").split(",") if a.strip()]} for m in re.finditer(pattern, (output / "audit.log").read_text())]
    require([x["theorem"] for x in inventory] == c["endpoints"], "Actual 25 endpoint inventory mismatch")
    require(all(set(x["axioms"]) <= set(c["allowed_axioms"]) for x in inventory), "Unapproved axiom")
    require(inventory == receipt["audit"]["inventory"], "Audit receipt differs from actual log")
    require(receipt["toolchain"]["actual_lean_binary_sha256"] == c["toolchain"]["lean_binary_sha256"], "Actual Lean binary mismatch")
    checker = receipt["checker_setup"]
    require(checker["status"] == "PASS_TOOL_BUILD" and checker["actual_source_commit"] == c["checker"]["source_commit"], "Official checker setup mismatch")
    require(checker["source_file_pins"] == c["checker"]["source_file_pins"], "Checker source pins mismatch")
    require(checker["dependency_proofs_rebuilt"] == 0 and checker["binary_equality_to_old_build_assumed"] is False, "Checker provenance mode mismatch")
    result.update(status="PASS_INDEPENDENT_TERMINAL_ARTIFACT_VERIFICATION", object_sha256=obj_hash,
                  object_bytes=obj.stat().st_size, accepted_import_pairs=len(expected_imports),
                  same_object_replay=True, endpoint_count=len(inventory), audit_inventory=inventory,
                  checker_binary_sha256=checker["binary_sha256"], verified_mathematical_result=True)
    return result

if __name__ == "__main__":
    parser = argparse.ArgumentParser()
    parser.add_argument("artifact_directory", type=Path)
    args = parser.parse_args()
    print(json.dumps(verify(args.artifact_directory), indent=2))

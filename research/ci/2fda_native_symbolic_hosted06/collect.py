#!/usr/bin/env python3
"""Preserve actual hosted06 outcomes using the unchanged reviewed increment packager."""
from pathlib import Path
import hashlib
import json
import os
import subprocess
import sys
import traceback

ROOT = Path(__file__).resolve().parent
REPO = Path.cwd().resolve()
CONTROLS = Path("/dev/shm/p196_orbit_symbolic06")
PACKAGER = "c16abe6d429c02ef49c18bab1c36175bd93505fea9b3b0f827e1cdb04e2cc0e2"
NATIVE_PLAN = "91762ec85164da3527a534110b4c22cde341d83be83e4b75fe9784990690190c"
WIDTH7_HELPER = "f13aa6fe72597df94411708503ee4d451397fe2eefa26a4d873007d6311363c1"
NATIVE_CONTROLLER = "b889891110c2cb64d9a7805a84bbc1f77f7eecc10faa5718539c09f1dfee8b4f"
NATIVE_HELPER = "16398b66168200297034a35db4b0b483b109fa8a60d56e07fd4ab20d118f1707"
CAPTURED = {}

def read(path):
    path = Path(path).resolve()
    if path not in CAPTURED:
        CAPTURED[path] = path.read_bytes()
    return CAPTURED[path]

def digest(data):
    return hashlib.sha256(data).hexdigest()

def copy_exact(source, destination):
    data = read(source)
    destination.parent.mkdir(parents=True, exist_ok=True)
    assert not destination.exists()
    destination.write_bytes(data)

def main():
    assert __debug__ and len(sys.argv) == 2
    out = Path(sys.argv[1]).resolve()
    pins_raw = read(ROOT / "hosted_pins.json")
    assert digest(pins_raw) == os.environ["HOSTED_PINS_SHA256"]
    pins = json.loads(pins_raw)
    assert digest(read(__file__)) == pins["collector_sha256"]
    assert os.environ["GITHUB_REF_NAME"] == pins["branch"]
    destination = REPO / "reports/research/TwoFdaNativeSymbolicHosted06" / (
        os.environ["GITHUB_RUN_ID"] + "_" + os.environ["GITHUB_RUN_ATTEMPT"])
    assert not destination.exists()
    destination.mkdir(parents=True)
    gate = out / "gate"
    master_path = gate / "strict-object-verification.json"
    master = json.loads(read(master_path)) if master_path.is_file() else {
        "status": "gate_not_started", "targets": {}, "completed_targets": []}
    report = {"status": master["status"], "source_commit": os.environ["GITHUB_SHA"],
              "run_id": os.environ["GITHUB_RUN_ID"], "run_attempt": os.environ["GITHUB_RUN_ATTEMPT"],
              "expected_native_source_plan_sha256": NATIVE_PLAN, "completed_targets": master.get("completed_targets", []),
              "accepted_proofs_rebuilt": False, "query_invocations": 0, "p196_status": "UNDECIDED",
              "native_controls_unchanged": False, "increment_created": False}
    increment = out / "strict-increment-hosted06.json"
    try:
        if master.get("all_preflight_inputs_verified") is True and master["status"] in ("passed", "failed"):
            assert digest(read(CONTROLS / "build_increment.py")) == PACKAGER
            assert digest(read(CONTROLS / "native_plan.json")) == NATIVE_PLAN
            assert not increment.exists()
            command = [sys.executable, str(CONTROLS / "build_increment.py"),
                       str(CONTROLS), str(gate), str(increment)]
            with (out / "increment-packager.log").open("w") as log:
                result = subprocess.run(command, cwd=REPO, stdout=log, stderr=subprocess.STDOUT)
            report["packager_exit_code"] = result.returncode
            assert result.returncode == 0
            packet_raw = read(increment)
            packet = json.loads(packet_raw)
            assert packet["source_plan_sha256"] == NATIVE_PLAN
            assert packet["master_receipt_sha256"] == digest(read(master_path))
            assert packet["completed_targets"] == master["completed_targets"]
            assert [x["module"] for x in packet["verified_modules"]] == master["completed_targets"]
            assert packet["accepted_input_pairs"] == 219
            assert packet["existing_proof_rebuilds"] == packet["query_executions"] == 0
            report["increment_created"] = True
            report["increment_sha256"] = digest(packet_raw)
            plan = json.loads(read(CONTROLS / "native_plan.json"))
            for verified in packet["verified_modules"]:
                name = verified["module"]
                binding = plan["targets"][name]
                target = master["targets"][name]
                assert target["status"] == "passed" and target["stage"] == "complete"
                assert target["strict_object_and_replayed_object_identical"]
                source = read(gate / "payload" / binding["source"])
                obj = read(gate / "payload" / binding["object"])
                assert digest(source) == verified["source_sha256"] == binding["source_sha256"]
                assert digest(obj) == verified["object_sha256"] == target["object_sha256"]
                proof = destination / "new-proofs" / name.replace(".", "_")
                proof.mkdir(parents=True)
                (proof / "source.lean").write_bytes(source)
                (proof / "object.olean").write_bytes(obj)
                index = plan["target_order"].index(name)
                original_receipt = read(gate / ("target-" + str(index) + ".json"))
                assert digest(original_receipt) == verified["receipt_sha256"]
                (proof / "receipt.json").write_bytes(original_receipt)
    except BaseException as error:
        report["collection_error"] = repr(error)
        report["collection_traceback"] = traceback.format_exc()
    finally:
        if out.is_dir():
            for source in sorted(out.iterdir()):
                if source.is_file() and source.suffix in (".json", ".log"):
                    copy_exact(source, destination / source.name)
        if gate.is_dir():
            for source in sorted(gate.iterdir()):
                if source.is_file() and source.suffix in (".json", ".log"):
                    copy_exact(source, destination / "gate" / source.name)
        preflight = out / "preflight/accepted-pairs-preflight.json"
        if preflight.is_file():
            copy_exact(preflight, destination / "accepted-pairs-preflight.json")
        for name in ("bootstrap.py", "collect.py", "hosted_pins.json"):
            copy_exact(ROOT / name, destination / "hosted-controls" / name)
        frozen = {"native_gate.py": NATIVE_CONTROLLER,
                  "native_prefix_evidence.py": NATIVE_HELPER, "native_plan.json": NATIVE_PLAN,
                  "width7_supplement.py": WIDTH7_HELPER}
        report["native_controls_unchanged"] = all(
            (CONTROLS / name).is_file() and digest(read(CONTROLS / name)) == expected
            for name, expected in frozen.items())
        for name in frozen:
            source = CONTROLS / name
            if source.is_file():
                copy_exact(source, destination / "frozen-native-controls" / name)
        report["sha256"] = {p.relative_to(destination).as_posix(): digest(read(p))
                            for p in destination.rglob("*") if p.is_file()}
        (destination / "receipt_manifest.json").write_text(json.dumps(report, indent=2) + "\n")
    print(json.dumps({"report": str(destination), "status": report["status"],
                      "completed_targets": report["completed_targets"],
                      "increment_created": report["increment_created"],
                      "collection_error": report.get("collection_error")}), flush=True)

if __name__ == "__main__":
    main()

#!/usr/bin/env python3
"""Preserve actual isolated hosted18 outcomes using the unchanged increment packager."""
from pathlib import Path
import hashlib
import json
import os
import subprocess
import sys
import traceback

ROOT = Path(__file__).resolve().parent
REPO = Path.cwd().resolve()
CONTROLS = Path("/dev/shm/p196_hosted18_controls")
PACKAGER = "c16abe6d429c02ef49c18bab1c36175bd93505fea9b3b0f827e1cdb04e2cc0e2"
NATIVE_PLAN = "d4608bc3c1b0f33cdfcba64035a38051533272f14ac5aefc1fce21b4c0722d98"
WIDTH7_HELPER = "f13aa6fe72597df94411708503ee4d451397fe2eefa26a4d873007d6311363c1"
NATIVE_CONTROLLER = "397ce82dbcb1b226e996eefc91e4dad47dff04666a7d11d3ce471c010b08e9c0"
NATIVE_HELPER = "a510c46c13eb735945988a8156006be3706a24396c08bb92c45e39814d341501"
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
    destination = REPO / "reports/research/TwoFdaNativeSymbolicHosted18" / (
        os.environ["GITHUB_RUN_ID"] + "_" + os.environ["GITHUB_RUN_ATTEMPT"])
    assert not destination.exists()
    destination.mkdir(parents=True)
    gate = Path(pins["declared_gate_output_path"])
    assert gate == Path("/workspace/scratch/2fda1e9ac317/recovery_after_hosted10/hosted18_attempt01")
    master_path = gate / "strict-object-verification.json"
    master = json.loads(read(master_path)) if master_path.is_file() else {
        "status": "gate_not_started", "targets": {}, "completed_targets": []}
    report = {"status": master["status"], "source_commit": os.environ["GITHUB_SHA"],
              "run_id": os.environ["GITHUB_RUN_ID"], "run_attempt": os.environ["GITHUB_RUN_ATTEMPT"],
              "expected_native_source_plan_sha256": NATIVE_PLAN, "completed_targets": master.get("completed_targets", []),
              "accepted_proofs_rebuilt": False, "query_invocations": 0, "p196_status": "UNDECIDED",
              "native_controls_unchanged": False, "increment_created": False}
    increment = out / "strict-increment-hosted18.json"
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
            assert packet["accepted_input_pairs"] == 264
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
                  "width7_supplement.py": WIDTH7_HELPER,
                  "audit_completion_supplement.py": "78cd7679be6d7f0cd9170d7b5d99fa6a2fdf72c44f63f3c126b80b564523d532",
                  "historical_moving_supplement.py": "6a10041453936ef9da54d7f953732975a1ec643f87c3f716336d8f687557bf3f",
                  "hosted14_supplement.py": "10eef6aa32188d06f102e1275de18c44ae83ce3aab5748ebf3165b960d353384",
                  "hosted15_supplement.py": "4f55ef0e594284969ccdc4dde32bbe3d1eb7a276e989e15a1fc1e23e071fba9a",
                  "hosted16_supplement.py": "afbd2c890323ec50f829bc3d1a7e89a7edb73a7b702c67577bf4b016b8f206dd",
                  "hosted17_supplement.py": "ebaa34cfdf9b6e7391c247b233d25fcb2c8794f4c3b1342543cfa88b014aec90",
                  "prior_hosted17/native_plan.json": "7a421c260c9054e1a7aba92c55c9a6872b23e617a7300c8146f4e61da8bb1acd",
                  "prior_hosted16/native_plan.json": "2c48099edb7330e38192e5c6a5a6f238a4b6e35bb7dab347ed886c1adb6698c9",
                  "source_snapshots/HOSTED15_PLAN.json": "d8d62e6073a103f34a3d67e3fa9deb771b724f001d1526f249df9dfd39196a5e",
                  "source_snapshots/HOSTED14_PLAN.json": "1a65f0097d9c4536665576e6fcfc60572bd17fae8e5c1c4782d6b91803246ba2",
                  "source_snapshots/NATIVE13_ORIGINAL_PLAN.json": "e020bf3d28752a568d966e0d457bc9eefe008098402e69874f4b34db56e8bbeb"}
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

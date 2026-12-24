"""Read-only Packet12 proof/config preflight; never call prepare/instances."""
from pathlib import Path
import hashlib
import importlib.util
import json
import sys
sys.dont_write_bytecode = True
ROOT = Path("/tmp/p196_aaec_packet12_preparation/input01")
OUT = ROOT.parent / "native_preflight01.json"
assert not OUT.exists()
spec = importlib.util.spec_from_file_location("p196_packet12_preflight_producer", ROOT / "sources/append_packet12.py")
producer = importlib.util.module_from_spec(spec)
spec.loader.exec_module(producer)
helper = producer.load_inert_provider(ROOT / "sources/verify_parity_proof.py", "p196_packet12_preflight_helper")
normalizer = producer.load_inert_provider(ROOT / "sources/emit_zero_triple_clauses.py", "emit_zero_triple_clauses")
provider = producer.load_inert_provider(ROOT / "sources/emit_aligned_parity_clauses.py", "p196_packet12_preflight_provider")
config = producer.read_json(ROOT / "input_configuration.json")
freeze = producer.read_json(ROOT / "FREEZE_INPUTS.json")
for relative, record in freeze["files"].items():
    assert producer.digest(ROOT / relative) == record["sha256"]
family = "aligned_neighbour_parity"
accepted = helper.accepted_parity_proof(
    ROOT, family, config["proofs"][family], provider.LEAN_SOURCES[family],
    {"accepted_proof": producer.accepted_proof, "read_json": producer.read_json,
     "check_pin": producer.check_pin, "configured_path": producer.configured_path})
assert provider.normalize_clause is normalizer.normalize_clause
assert provider.validate_rows is normalizer.validate_rows
for relative, record in freeze["files"].items():
    assert producer.digest(ROOT / relative) == record["sha256"]
report = {
    "schema": "p196.packet12.read_only_native_input_preflight.v1", "status": "PASS",
    "config_sha256": producer.digest(ROOT / "input_configuration.json"),
    "input_freeze_sha256": producer.digest(ROOT / "FREEZE_INPUTS.json"),
    "producer_sha256": producer.digest(ROOT / "sources/append_packet12.py"),
    "proof_checker_sha256": producer.digest(ROOT / "sources/verify_parity_proof.py"),
    "all_frozen_files_unchanged": True, "frozen_files": len(freeze["files"]),
    "module": accepted["module"], "source_sha256": accepted["source_sha256"],
    "object_sha256": accepted["object_sha256"], "gate_report_sha256": accepted["gate_report_sha256"],
    "gate_manifest_sha256": accepted["gate_manifest_sha256"], "native_steps": accepted["native_steps"],
    "axioms": accepted["axioms"], "acceptance_chain": accepted["acceptance_chain"],
    "hosted_anchor": accepted["hosted_anchor"],
    "original_normalizer_identity": True, "provider_instances_called": False,
    "prepare_called": False, "model_generation_calls": 0, "Lean_builds": 0,
    "Lean_replays": 0, "native_solver_calls": 0,
}
OUT.write_text(json.dumps(report, indent=2, sort_keys=True) + "\n")
print(json.dumps({"status": "PASS", "path": str(OUT), "sha256": producer.digest(OUT),
                  "frozen_files": len(freeze["files"]), "model_generation_calls": 0,
                  "native_solver_calls": 0}))

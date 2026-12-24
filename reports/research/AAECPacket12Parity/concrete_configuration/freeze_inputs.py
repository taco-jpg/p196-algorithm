"""Freeze reviewed Packet12 sources and exact parent11/native-proof inputs.
This materializes files and metadata only. No provider instances, Lean calls,
model generation, solver queries or residual/journal imports are performed.
"""
from pathlib import Path
import hashlib
import json
import shutil

BASE = Path("/tmp/p196_aaec_packet12_preparation")
ROOT = BASE / "input01"
PARENT = Path("/tmp/p196_aaec_packet11_preparation/model01")
ANCHOR_ROOT = Path("/tmp/p196_aaec_packet11_preparation/input01")


def digest(path):
    return hashlib.sha256(Path(path).read_bytes()).hexdigest()


def copy_exact(source, relative, expected=None):
    source = Path(source)
    actual = digest(source)
    if expected is not None:
        assert actual == expected, (str(source), actual, expected)
    target = ROOT / relative
    target.parent.mkdir(parents=True, exist_ok=True)
    assert not target.exists(), ("preserve existing frozen file", str(target))
    shutil.copyfile(source, target)
    assert digest(target) == actual
    return relative


def main():
    assert not ROOT.exists(), "use a fresh input directory"
    ROOT.mkdir()
    fixed = {
        "inputs/packet11/model.cnf.gz": (PARENT / "model.cnf.gz", "55dd0351636c2494b3690cc6190928ceac45e8b19ef5c862b59af4daf06e5360"),
        "inputs/packet11/freeze_model.json": (PARENT / "freeze_model.json", "cba4809e7f0b8002675a00099e075d74f75a437d3d842023094b40384ff8bb78"),
        "inputs/packet11/variables.json": (PARENT / "variables.json", "7e52bcbfdebdd16becbac05fa1022532efea90b96b882dbd698c5e495ce5f74e"),
        "inputs/circuit_builder_snapshot.py": (PARENT / "original_circuit_source.py", "35281a3c1048e00b08a4b9362423b02dbd6c2d5d9144f450bf92746423f55cd5"),
        "sources/emit_zero_triple_clauses.py": (PARENT / "normalizer_snapshot.py", "40558653d59fdc17bfea69e2259b3eb83b0b09d0634be251d67a6e545423d392"),
        "sources/emit_aligned_parity_clauses.py": (BASE / "emit_aligned_parity_clauses.py", "af87bfa92107627ce5a864bd5da0cb73a8b88cdd0b4ff8f6e6972a8bca069470"),
        "sources/verify_parity_proof.py": (BASE / "verify_parity_proof.py", "c7a671b0fff588bce723b7c241bb5b87296f783377cc9bd01b5957ff4369be69"),
        "sources/append_packet12.py": (BASE / "append_packet12.py", "adcd04a512627a8ab6280191eb9112eb1c4e87bbfaa7f750cdb794835b485b40"),
        "evidence/parent11_actual_audit.json": (Path("/tmp/p196_aaec_repo_audit_packet11/model_review01/actual_review01.json"), "88e68d94086e84f582455a4876969e40e0d6e93af1c69b7359c05dad53f26474"),
        "evidence/provider_source_review.json": (Path("/tmp/p196_aaec_repo_audit_packet12/source_review.json"), "a36dff5ea1846f1ef2df1a66ce0d596b1c8c4bad16765dac142867c2bf92c0fc"),
        "evidence/provider_source_validation.json": (Path("/tmp/p196_aaec_repo_audit_packet12/source_validation.json"), "decc339126106cce4cd583896977216b6ed6cc80d721aa25e57ece1edb678110"),
        "evidence/clock_binding.json": (BASE / "CLOCK_BINDING.json", "117fbbfcf4911d5285c7d3fca1b433d57d0d9af0435ee3d08368259360649091"),
        "evidence/native_proof_binding.json": (BASE / "NATIVE_PROOF_BINDING.json", "eb20cf5a44becb319c8e329986ff6a2f26bc21efdbd2f482dd890b3ee45259ea"),
    }
    for relative, (source, expected) in fixed.items():
        copy_exact(source, relative, expected)
    for name in ("producer_delta.patch", "producer_derivation.json", "proof_checker_delta.patch", "proof_checker_derivation.json"):
        copy_exact(BASE / name, "evidence/" + name)
    copy_exact(Path(__file__), "evidence/freeze_inputs.py")
    binding = json.loads((BASE / "NATIVE_PROOF_BINDING.json").read_text())
    chain = {}
    chain_pins = {}
    keymap = {"source": "source", "object": "object", "gate_manifest": "contract",
              "gate_report": "receipt", "runner": "runner", "compile_log": "compile_log",
              "replay_log": "kernel_replay_log"}
    for stage in ("physical", "encoding"):
        item = binding[stage]
        leaf = item["module"].split(".")[-1]
        names = {"source": leaf + ".lean", "object": leaf + ".olean",
                 "gate_manifest": "DEPENDENCIES.json", "gate_report": "receipt.json",
                 "runner": "runner.py", "compile_log": "compile.log", "replay_log": "kernel_replay.log"}
        chain[stage] = {}
        chain_pins[stage] = {"module": item["module"], "hashes": {}}
        for kind, original_key in keymap.items():
            original = item["paths"][original_key]
            relative = "proofs/" + stage + "/" + names[kind]
            copy_exact(original["path"], relative, original["sha256"])
            chain[stage][kind] = relative
            chain_pins[stage]["hashes"][kind] = original["sha256"]
    anchor_config = json.loads((ANCHOR_ROOT / "input_configuration.json").read_text())
    anchor = anchor_config["proofs"]["leading_zero_triple_boundary"]["hosted_anchor"]
    for source in sorted((ANCHOR_ROOT / "proofs/anchor60a").iterdir()):
        if source.is_file():
            copy_exact(source, "proofs/anchor60a/" + source.name)
    proof = {
        "gate_kind": "native_exact_aligned_parity_chain",
        "source_commit": None,
        "source_git_blob": "e7ff78c64f150376ff035fe910d79e089ef8e1c1",
        "source_commit_role": "native_receipt_binds_execution; Git_blob_locates_identical_source; no_publication_commit_claim",
        "run_id": "native:RightAlignedParityEncoding:attempt02",
        "native_chain": chain,
        "hosted_anchor": anchor,
    }
    for kind in ("source", "object", "gate_manifest", "gate_report"):
        proof[kind] = chain["encoding"][kind]
        proof[kind + "_sha256"] = chain_pins["encoding"]["hashes"][kind]
    config = {
        "schema": "p196.packet12.append.input.v1",
        "generation_enabled": True,
        "note": "Exact parent11 and accepted native parity chain are bound. Independent exact configuration review is mandatory before generation. Native receipt/source hashes bind execution; the source Git blob is a locator, and no publication commit or Actions execution is invented. This file performs no work.",
        "paths": {
            "parent_model": "inputs/packet11/model.cnf.gz",
            "parent_freeze": "inputs/packet11/freeze_model.json",
            "map": "inputs/packet11/variables.json",
            "original_circuit_source": "inputs/circuit_builder_snapshot.py",
            "normalizer": "sources/emit_zero_triple_clauses.py",
            "provider": "sources/emit_aligned_parity_clauses.py",
            "proof_checker": "sources/verify_parity_proof.py",
            "clock_binding": "evidence/clock_binding.json",
            "parent_actual_audit": "evidence/parent11_actual_audit.json",
            "provider_source_review": "evidence/provider_source_review.json",
        },
        "proofs": {"aligned_neighbour_parity": proof},
    }
    config_path = ROOT / "input_configuration.json"
    config_path.write_text(json.dumps(config, indent=2, sort_keys=True) + "\n")
    (ROOT / "native_chain_pins.json").write_text(json.dumps(chain_pins, indent=2, sort_keys=True) + "\n")
    freeze = {
        "schema": "p196.packet12.frozen_inputs.v1",
        "status": "FROZEN_INPUTS_AWAITING_INDEPENDENT_CONFIG_REVIEW",
        "config_sha256": digest(config_path),
        "producer_sha256": digest(ROOT / "sources/append_packet12.py"),
        "provider_sha256": digest(ROOT / "sources/emit_aligned_parity_clauses.py"),
        "proof_checker_sha256": digest(ROOT / "sources/verify_parity_proof.py"),
        "parent_model_sha256": digest(ROOT / "inputs/packet11/model.cnf.gz"),
        "parent_freeze_sha256": digest(ROOT / "inputs/packet11/freeze_model.json"),
        "parent_actual_audit_sha256": digest(ROOT / "evidence/parent11_actual_audit.json"),
        "expected_raw_instances": 42750,
        "output_directory": str(BASE / "model01"),
        "files": {str(p.relative_to(ROOT)): {"bytes": p.stat().st_size, "sha256": digest(p)}
                  for p in sorted(ROOT.rglob("*")) if p.is_file()},
        "model_generation_calls": 0, "native_solver_queries": 0,
        "Lean_compiler_calls": 0, "Lean_checker_calls": 0,
    }
    (ROOT / "FREEZE_INPUTS.json").write_text(json.dumps(freeze, indent=2, sort_keys=True) + "\n")
    print(json.dumps({"root": str(ROOT), "files": len(freeze["files"]),
                      "config_sha256": freeze["config_sha256"],
                      "freeze_sha256": digest(ROOT / "FREEZE_INPUTS.json"),
                      "producer_sha256": freeze["producer_sha256"],
                      "proof_checker_sha256": freeze["proof_checker_sha256"],
                      "model_generation_calls": 0, "native_solver_queries": 0}))


if __name__ == "__main__":
    main()

"""Freeze reviewed Packet13 sources and exact parent12/native-proof inputs.
This materializes files and metadata only. No provider instances, Lean calls,
model generation, solver queries or residual/journal imports are performed.
"""
from pathlib import Path
import hashlib
import json
import shutil

BASE = Path("/tmp/p196_aaec_packet13_preparation")
ROOT = BASE / "input01"
PARENT = Path("/tmp/p196_aaec_packet12_preparation/model01")
ANCHOR_ROOT = Path("/tmp/p196_aaec_packet12_preparation/input01")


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
        "inputs/packet12/model.cnf.gz": (PARENT / "model.cnf.gz", "e7bf8a5f5ec587dcd1b42d8d25e2e32f776a4bfff68f0ab4f0b8c115c6db9eed"),
        "inputs/packet12/freeze_model.json": (PARENT / "freeze_model.json", "3595a400ca2ab3037f7b78e8ded1b73c2368b021a82b4166967109f1f1d147e1"),
        "inputs/packet12/variables.json": (PARENT / "variables.json", "7e52bcbfdebdd16becbac05fa1022532efea90b96b882dbd698c5e495ce5f74e"),
        "inputs/circuit_builder_snapshot.py": (PARENT / "original_circuit_source.py", "35281a3c1048e00b08a4b9362423b02dbd6c2d5d9144f450bf92746423f55cd5"),
        "sources/emit_zero_triple_clauses.py": (PARENT / "normalizer_snapshot.py", "40558653d59fdc17bfea69e2259b3eb83b0b09d0634be251d67a6e545423d392"),
        "sources/emit_shifted_parity_clauses.py": (BASE / "emit_shifted_parity_clauses.py", "d58e64e10a1329917e98159fb57e69235b954d62f63e3b66e73f95172e9694c2"),
        "sources/verify_shifted_parity_proof.py": (BASE / "verify_shifted_parity_proof.py", "f4c42168b1e5a4e99a27bcf8af866b857e11055db2e076a50040e0a680720348"),
        "sources/append_packet13.py": (BASE / "append_packet13.py", "83d57842ef6326c7e19a02dfee2bcfdf00e577e4da8e4df5ed7383f5cba31da1"),
        "evidence/parent12_actual_audit.json": (Path("/tmp/p196_aaec_repo_audit_packet12/model_review01/actual_review01.json"), "680555b7d97274327212e656fa217a7e58ee99f99480b966227e3d3f54824925"),
        "evidence/provider_source_review.json": (Path("/tmp/p196_aaec_repo_audit_packet13/source_review.json"), "3052787092b9f08fe528b8867be7ba33e15c468dee07007e7c88c677eb1dbdb5"),
        "evidence/provider_source_validation.json": (Path("/tmp/p196_aaec_repo_audit_packet13/source_validation.json"), "541a19906e9d610c974f1a75fa078e9fe6b17b8131802b23b6ba3db4eb86d8a4"),
        "evidence/clock_binding.json": (BASE / "CLOCK_BINDING.json", "48740c3ac8443141249123ff9de13630d167fdcf2b023869f6e1c387337b4905"),
        "evidence/native_proof_binding.json": (BASE / "NATIVE_PROOF_BINDING.json", "2f72a3eb66529a0aacbdd4de2ff64fad6043f779b6b16fed947c70d2c1795dbb"),
        "evidence/prior_aligned_proof_binding.json": (Path("/tmp/p196_aaec_packet12_preparation/NATIVE_PROOF_BINDING.json"), "eb20cf5a44becb319c8e329986ff6a2f26bc21efdbd2f482dd890b3ee45259ea"),
        "evidence/shifted_physical_semantic_review.json": (Path("/tmp/p196_aaec_repo_audit_high_non_nine/semantic_review.json"), "d3e0f70851d1d98d5ed5d9f9eb5c06ead0c3a8209b276ba8c21610b4860d53df"),
        "evidence/shifted_encoding_semantic_review.json": (Path("/tmp/p196_aaec_repo_audit_shifted_parity/semantic_review.json"), "2ecc91145b12fa59de4e3bc8284161f1c58e32a476490b714d01fa2e5e1cd906"),
    }
    for relative, (source, expected) in fixed.items():
        copy_exact(source, relative, expected)
    for name in ("producer_delta.patch", "producer_derivation.json", "proof_checker_delta.patch", "proof_checker_derivation.json"):
        copy_exact(BASE / name, "evidence/" + name)
    copy_exact(Path(__file__), "evidence/freeze_inputs.py")
    binding = json.loads((BASE / "NATIVE_PROOF_BINDING.json").read_text())
    aligned_binding = json.loads((ROOT / "evidence/prior_aligned_proof_binding.json").read_text())
    chain = {}
    chain_pins = {}
    keymap = {"source": "source", "object": "object", "gate_manifest": "contract",
              "gate_report": "receipt", "runner": "runner", "compile_log": "compile_log",
              "replay_log": "kernel_replay_log"}
    for stage in ("physical", "encoding", "shifted_physical", "shifted_encoding"):
        item = aligned_binding[stage] if stage in ("physical", "encoding") else binding[stage]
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
    anchor = anchor_config["proofs"]["aligned_neighbour_parity"]["hosted_anchor"]
    for source in sorted((ANCHOR_ROOT / "proofs/anchor60a").iterdir()):
        if source.is_file():
            copy_exact(source, "proofs/anchor60a/" + source.name)
    proof = {
        "gate_kind": "native_exact_shifted_parity_chain",
        "source_commit": "8f1693ab246af318dc3cf22a11bdd8234595a9de",
        "source_git_blob": "1014ad1539ac54d56fddc2d518b1642a50a4d808",
        "source_commit_role": "publication_of_identical_source_after_native_verification; no_Actions_execution_claim",
        "run_id": "native:RightShiftedParityEncoding:attempt01",
        "native_chain": chain,
        "hosted_anchor": anchor,
    }
    for kind in ("source", "object", "gate_manifest", "gate_report"):
        proof[kind] = chain["shifted_encoding"][kind]
        proof[kind + "_sha256"] = chain_pins["shifted_encoding"]["hashes"][kind]
    config = {
        "schema": "p196.packet13.append.input.v1",
        "generation_enabled": True,
        "note": "Exact audited parent12 and the four-stage accepted native shifted-parity chain are bound. Independent exact configuration review is mandatory before generation. Native receipt/source hashes bind execution; the source commit and Git blob locate identical later-published bytes, not an Actions execution. This file performs no work.",
        "paths": {
            "parent_model": "inputs/packet12/model.cnf.gz",
            "parent_freeze": "inputs/packet12/freeze_model.json",
            "map": "inputs/packet12/variables.json",
            "original_circuit_source": "inputs/circuit_builder_snapshot.py",
            "normalizer": "sources/emit_zero_triple_clauses.py",
            "provider": "sources/emit_shifted_parity_clauses.py",
            "proof_checker": "sources/verify_shifted_parity_proof.py",
            "clock_binding": "evidence/clock_binding.json",
            "parent_actual_audit": "evidence/parent12_actual_audit.json",
            "provider_source_review": "evidence/provider_source_review.json",
        },
        "proofs": {"shifted_pair_parity": proof},
    }
    config_path = ROOT / "input_configuration.json"
    config_path.write_text(json.dumps(config, indent=2, sort_keys=True) + "\n")
    (ROOT / "native_chain_pins.json").write_text(json.dumps(chain_pins, indent=2, sort_keys=True) + "\n")
    freeze = {
        "schema": "p196.packet13.frozen_inputs.v1",
        "status": "FROZEN_INPUTS_AWAITING_INDEPENDENT_CONFIG_REVIEW",
        "config_sha256": digest(config_path),
        "producer_sha256": digest(ROOT / "sources/append_packet13.py"),
        "provider_sha256": digest(ROOT / "sources/emit_shifted_parity_clauses.py"),
        "proof_checker_sha256": digest(ROOT / "sources/verify_shifted_parity_proof.py"),
        "parent_model_sha256": digest(ROOT / "inputs/packet12/model.cnf.gz"),
        "parent_freeze_sha256": digest(ROOT / "inputs/packet12/freeze_model.json"),
        "parent_actual_audit_sha256": digest(ROOT / "evidence/parent12_actual_audit.json"),
        "expected_raw_instances": 147744,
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


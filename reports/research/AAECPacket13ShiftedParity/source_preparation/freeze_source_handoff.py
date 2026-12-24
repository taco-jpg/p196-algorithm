"""Freeze source-only Packet13 parity inputs; never emit clauses or query."""
from pathlib import Path
import ast
import hashlib
import json

ROOT = Path("/tmp/p196_aaec_packet13_preparation")
ENCODING = Path("/tmp/p196_aaec_shifted_parity_encoding_gate")
PHYSICAL = Path("/tmp/p196_aaec_shifted_non_nine_gate")
PARENT = Path("/tmp/p196_aaec_packet12_preparation/model01")
NORMALIZER = PARENT / "normalizer_snapshot.py"
MAP = PARENT / "variables.json"
PINNED = {
    "provider": "d58e64e10a1329917e98159fb57e69235b954d62f63e3b66e73f95172e9694c2",
    "normalizer": "40558653d59fdc17bfea69e2259b3eb83b0b09d0634be251d67a6e545423d392",
    "map": "7e52bcbfdebdd16becbac05fa1022532efea90b96b882dbd698c5e495ce5f74e",
    "encoding_source": "ad2934fc25d0dbb3d83dc734d482fdaf390165cb4ee243abde52d0b4718bc98b",
    "encoding_object": "f3d2ad03b0eb4487d994abe21d49168dfacaf6af8b6810fb97d7f169569a4ab0",
    "encoding_receipt": "d79611195fdd1123c886f6b6803f7feb03614a913eb81476a29906f2b2d15948",
    "encoding_contract": "1211bf574f781062ad9107a249fb3a54b8b44922e27dcba8e2241f60ee06df84",
    "encoding_runner": "47139a423068fe2c050c638719933c3601eff3e5a3b87a6d9694ba5c735554ac",
    "physical_source": "358e4143aa9d0f0d8f7f461d39b6ca886b6db778a2e069bf1c8b44175ace7080",
    "physical_object": "be2c9cd1477ce3171ef16cfc1cc072d688115276a83846ccaf9c77b910bf93e6",
    "physical_receipt": "74e36d9bb7cde8e13c3905d8915773b6da1a682c8653d727e4dc91ac78e6dbb1",
    "physical_contract": "f151c3d5e765b15ab2e0eb0450ccd55f8c17cd400f32a792ccc6e099d3254d6a",
    "physical_runner": "45c4c2cd97a0657630a4b4544d03eba11677aee9d5595e8c125329ba448d3a4f"
}
ALLOWED = {"propext", "Classical.choice", "Quot.sound"}
COMPILER = "92c3d35b5bfaa5e0fea413a775d504cf46cd95e1345df61c2274f76779e7e023"
CHECKER = "4265f596843b1f2e9cce8bcd0a3d2015f1f6dbe4ef578b40fc6489317e2eabf9"
LIMITS = {"address_space_bytes": 8589934592, "cpu_seconds_per_command": 1200,
          "wall_seconds_per_command": 1200, "threads": 1}


def pin(path, expected=None):
    path = Path(path)
    data = path.read_bytes()
    sha = hashlib.sha256(data).hexdigest()
    if expected is not None:
        assert sha == expected, (str(path), sha, expected)
    return {"path": str(path), "sha256": sha, "bytes": len(data)}


def write(name, data):
    path = ROOT / name
    assert not path.exists(), ("preserve existing snapshot", str(path))
    path.write_text(json.dumps(data, indent=2, sort_keys=True) + "\n")
    return pin(path)


def proof(kind, base, leaf, runner_name):
    paths = {
        "source": base / "overlay/P196/UniformCapGluing" / (leaf + ".lean"),
        "object": base / "overlay/P196/UniformCapGluing" / (leaf + ".olean"),
        "receipt": base / "overlay/verification" / leaf / "attempt01/receipt.json",
        "contract": base / "DEPENDENCIES.json",
        "runner": base / runner_name,
    }
    pins = {name: pin(path, PINNED[kind + "_" + name])
            for name, path in paths.items()}
    r = json.loads(paths["receipt"].read_text())
    c = json.loads(paths["contract"].read_text())
    target, = c["targets"]
    assert r["passed"] is True and r["active_step"] is None
    assert r["module"] == target["module"] == "P196.UniformCapGluing." + leaf
    assert r["source_sha256"] == target["source_sha256"] == pins["source"]["sha256"]
    assert r["object_sha256"] == pins["object"]["sha256"]
    assert r["contract_sha256"] == pins["contract"]["sha256"]
    assert r["runner_sha256"] == pins["runner"]["sha256"]
    assert r["compiler_sha256"] == COMPILER and r["checker_sha256"] == CHECKER
    assert r["limits"] == LIMITS and r["dependency_rebuilds"] == 0
    assert r["full_repository_gate"] is False
    for key in ("source_unchanged", "dependencies_unchanged", "contract_unchanged",
                "object_unchanged_during_replay"):
        assert r[key] is True
    assert [s["name"] for s in r["steps"]] == ["compile", "kernel_replay"]
    assert all(s["exit"] == s["native_returncode"] == 0 for s in r["steps"])
    assert "-j1" in r["steps"][0]["command"]
    assert "-DwarningAsError=true" in r["steps"][0]["command"]
    assert set(r["axioms"]) == set(target["endpoints"])
    assert all(set(a) <= ALLOWED for a in r["axioms"].values())
    selected = {d["module"]: d for d in c["dependencies"]}
    assert set(selected) == set(target["dependency_modules"])
    assert len(selected) == (106 if kind == "encoding" else 100)
    for d in selected.values():
        pin(d["source"], d["source_sha256"])
        pin(d["object"], d["object_sha256"])
    receipt_selected = {d["module"]: d for d in r["dependencies"]}
    assert set(receipt_selected) == set(selected)
    for module, d in selected.items():
        assert receipt_selected[module]["source_sha256"] == d["source_sha256"]
        assert receipt_selected[module]["object_sha256"] == d["object_sha256"]
    for name in ("compile", "kernel_replay"):
        log = paths["receipt"].parent / (name + ".log")
        pins[name + "_log"] = pin(log)
    return {"module": r["module"], "paths": pins, "native_steps": r["steps"],
            "axioms": r["axioms"], "expected_endpoints": target["endpoints"],
            "dependencies": c["dependencies"], "dependency_rebuilds": 0,
            "limits": LIMITS, "compile_and_replay_repeated": False}


def main():
    provider = pin(ROOT / "emit_shifted_parity_clauses.py", PINNED["provider"])
    normalizer = pin(NORMALIZER, PINNED["normalizer"])
    mapping = pin(MAP, PINNED["map"])
    parent_model = pin(PARENT / "model.cnf.gz", "e7bf8a5f5ec587dcd1b42d8d25e2e32f776a4bfff68f0ab4f0b8c115c6db9eed")
    parent_freeze = pin(PARENT / "freeze_model.json", "3595a400ca2ab3037f7b78e8ded1b73c2368b021a82b4166967109f1f1d147e1")
    parent_audit = pin("/tmp/p196_aaec_repo_audit_packet12/model_review01/actual_review01.json", "680555b7d97274327212e656fa217a7e58ee99f99480b966227e3d3f54824925")
    assert json.loads(Path(parent_audit["path"]).read_text())["status"] == "PASS"
    tree = ast.parse(Path(provider["path"]).read_text())
    assert all(isinstance(n, (ast.ImportFrom, ast.Assign, ast.FunctionDef)) or
               isinstance(n, ast.Expr) and isinstance(n.value, ast.Constant) and
               isinstance(n.value.value, str) for n in tree.body)
    literals = {n.targets[0].id: n.value for n in tree.body
                if isinstance(n, ast.Assign) and len(n.targets) == 1
                and isinstance(n.targets[0], ast.Name)}
    moving = ast.literal_eval(literals["MOVING_RESIDUES"])
    assert moving == (7, 15, 22, 30, 37, 45, 53, 60, 68, 75)
    physical = proof("physical", PHYSICAL, "RightShiftedNonNine", "runner.py")
    encoding = proof("encoding", ENCODING, "RightShiftedParityEncoding", "runner.py")
    reviews = [
        pin("/tmp/p196_aaec_repo_audit_high_non_nine/semantic_review.json",
            "d3e0f70851d1d98d5ed5d9f9eb5c06ead0c3a8209b276ba8c21610b4860d53df"),
        pin("/tmp/p196_aaec_repo_audit_shifted_parity/semantic_review.json",
            "2ecc91145b12fa59de4e3bc8284161f1c58e32a476490b714d01fa2e5e1cd906"),
    ]
    assert all(json.loads(Path(x["path"]).read_text())["status"] == "PASS" for x in reviews)
    deps = {d["module"]: d for d in encoding["dependencies"]}
    data = deps["P196.UniformCapPrefixGraph.Data"]
    orbit = deps["P196.UniformCapPrefixGraph.Orbit"]
    rank = deps["P196.UniformCapPrefixGraph.Rank"]
    nxt = deps["P196.UniformCapGluing.RightInteriorCoherenceApplication"]
    data_text = Path(data["source"]).read_text()
    assert "def high (t : Fin 228) : Bool := decide (t.val%2=0)" in data_text
    assert ("def moving (t : Fin 228) : Bool := "
            "[7,15,22,30,37,45,53,60,68,75].contains (t.val%76)") in data_text
    assert ("theorem original_prefix_geometry : ∀ t : Fin 228,\n"
            "    (tableFrame (t.val%76)).highLeft0.length=(if Six.high t then 1 else 0) ∧\n"
            "    (tableFrame (t.val%76)).targetLeft.length=(if Six.moving t then 1 else 0)") in Path(orbit["source"]).read_text()
    assert "def nextPhase (t : Fin 228) : Fin 228 := cycNext 228 (by decide) t" in Path(nxt["source"]).read_text()
    assert "⟨(t.val+1)%N,Nat.mod_lt _ hN⟩" in Path(rank["source"]).read_text()
    phases = [{"phase": t, "high": t % 2 == 0, "moving": t % 76 in moving,
               "target_phase": (t + 1) % 228,
               "target_column_offset": 0 if t % 76 in moving else 1}
              for t in range(228)]
    high = [p for p in phases if p["high"]]
    assert len(high) == 114 and sum(p["moving"] for p in high) == 12
    assert high[-1] == {"phase": 226, "high": True, "moving": False,
                        "target_phase": 227, "target_column_offset": 1}
    assert phases[-1]["target_phase"] == 0 and not phases[-1]["high"]
    clock_pin = write("CLOCK_BINDING.json", {
        "schema": "p196.packet13.original_high_clock_binding.v1",
        "source_proof": "N76UniformCapPrefixGraph.original_prefix_geometry",
        "selected_clock_dependencies": [data, orbit, rank, nxt],
        "derivation": "Exact selected Six.high/Six.moving/nextPhase/cycNext definitions; accepted original_prefix_geometry binds both frame lengths.",
        "all_original_phases": phases, "eligible_phases": [p["phase"] for p in high],
        "eligible_count": 114, "moving_eligible_count": 12, "stationary_eligible_count": 102,
        "free_source_j": [0, 15], "source_columns": ["j", "j+1"],
        "target_column": "j if moving else j+1", "coefficient_bound": [0, 18],
        "cube_pairs_per_position": 81, "raw_clause_count": 114 * 16 * 81,
        "full_Right228_premise_retains_original227_to0": True,
        "last_eligible_source_target": [226, 227], "auxiliary_row228_used": False,
        "actual_literal_clause_instances_emitted": 0, "new_Lean_gate_run": False,
    })
    prior_chain = pin("/tmp/p196_aaec_packet12_preparation/NATIVE_PROOF_BINDING.json",
                     "eb20cf5a44becb319c8e329986ff6a2f26bc21efdbd2f482dd890b3ee45259ea")
    native_pin = write("NATIVE_PROOF_BINDING.json", {
        "schema": "p196.packet13.accepted_native_proofs.v1",
        "shifted_physical": physical, "shifted_encoding": encoding,
        "prior_aligned_parity_chain": prior_chain,
        "native_source_publication_commit": "8f1693ab246af318dc3cf22a11bdd8234595a9de",
        "checker_commit": "e11f65c651edd58d68ba260015d2bfde5102cd7f",
        "compiler_sha256": COMPILER, "checker_sha256": CHECKER,
        "allowed_axioms": sorted(ALLOWED), "semantic_reviews": reviews,
        "all_existing_dependency_pairs_rehashed": True, "proofs_repeated": False,
    })
    freeze = write("SOURCE_FREEZE.json", {
        "schema": "p196.packet13.source_preparation.v1",
        "provider": provider, "normalizer": normalizer, "original_map": mapping,
        "clock_binding": clock_pin, "native_proof_binding": native_pin,
        "snapshot_script": pin(Path(__file__)),
        "expected_raw_clause_count": 147744, "fresh_variables": 0,
        "parent_packet": 12, "parent_model": parent_model,
        "parent_freeze": parent_freeze, "parent_actual_audit": parent_audit,
        "source_review": None, "executable_config_review": None,
        "generation_permitted": False, "model_generated": False, "query_started": False,
        "scope": "actual Right228 width17, arbitrary rotation, all original high phases; adjacent source free columns j/j+1; exact moving/stationary target alignment",
        "new_native_object_library": {
            "id": "libfile_3bdf241240bc8191bfc9b7f2f6c06442", "version": 0,
            "archive_sha256": "b8b231c5fd843a7a95f100b54029ca2adc5e875f16607c01a2f319bbf3f7954c"},
        "parent_model_library": {
            "id": "libfile_1c1c65cc88948191a3a3bd11d473b574", "version": 0,
            "archive_sha256": "0a28488a38e372d64c48b75491c9d4bf3ed1033a5ea911e02e896f01e64dfb8c"},
    })
    print(json.dumps({"freeze": freeze, "clock": clock_pin, "native": native_pin,
                      "raw_count": 147744, "model_generated": False, "query_started": False}))


if __name__ == "__main__":
    main()

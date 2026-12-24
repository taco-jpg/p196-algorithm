"""Freeze source-only Packet12 parity inputs; never emit clauses or query."""
from pathlib import Path
import ast
import hashlib
import json
import os

ROOT = Path("/tmp/p196_aaec_packet12_preparation")
ENCODING = Path("/tmp/p196_aligned_parity_encoding_gate_aaec22e94ece")
PHYSICAL = Path("/tmp/p196_aligned_parity_gate_aaec22e94ece")
NORMALIZER = Path("/tmp/p196_aaec_packet09_preparation/input01/sources/emit_zero_triple_clauses.py")
MAP = Path("/tmp/p196_aaec_packet08_zero_triple/model02/variables.json")
PINNED = {
    "provider": "af87bfa92107627ce5a864bd5da0cb73a8b88cdd0b4ff8f6e6972a8bca069470",
    "normalizer": "40558653d59fdc17bfea69e2259b3eb83b0b09d0634be251d67a6e545423d392",
    "map": "7e52bcbfdebdd16becbac05fa1022532efea90b96b882dbd698c5e495ce5f74e",
    "encoding_source": "b65874d7cce864af7a58da9a66ac473c3bb197f65cd56d2ade1373e4f8e36874",
    "encoding_object": "c6f755bfa250c984a57f6d17a48a6b74a0d38013cea0a0aaf22095cdf9658f78",
    "encoding_receipt": "13d76b17688c7ffc1617caba439d9c2280f11ec71d9bbb55ba1b031afbfd2cc1",
    "encoding_contract": "b76fa587ab13ecc304802d3258cf29dcb52198f1d44db5d03ebe962d765ed806",
    "encoding_runner": "358521a4944d1e6195bdd82c8a91e101c980c19ed9b97b3931a4b990f8324fa4",
    "physical_source": "3e5c3dcc391040b5b60ed8ea8269307264fc66d2c7254fc066dd013b934c66a3",
    "physical_object": "e9e598c6bad5ed7683b5069f72c80ab5f343877f0b5a81e9521e014919562332",
    "physical_receipt": "fa831d26cc54357bebadff5fdb3ea2e64ae954ef6f447802a087fa30df23a583",
    "physical_contract": "3515d52766a8e445a1dc2976c9141371edfd0a93dd13b34ee90f8d079bcc0f1f",
    "physical_runner": "e5ae0c3bf8d5d1e1f9877001bc9f4fd55e55c9520410e40a3be74f581f7e3371",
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
        "receipt": base / "overlay/verification" / leaf / "attempt02/receipt.json",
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
    assert len(selected) == (104 if kind == "encoding" else 98)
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
    provider = pin(ROOT / "emit_aligned_parity_clauses.py", PINNED["provider"])
    normalizer = pin(NORMALIZER, PINNED["normalizer"])
    mapping = pin(MAP, PINNED["map"])
    tree = ast.parse(Path(provider["path"]).read_text())
    assert all(isinstance(n, (ast.ImportFrom, ast.Assign, ast.FunctionDef)) or
               isinstance(n, ast.Expr) and isinstance(n.value, ast.Constant) and
               isinstance(n.value.value, str) for n in tree.body)
    literals = {n.targets[0].id: n.value for n in tree.body
                if isinstance(n, ast.Assign) and len(n.targets) == 1
                and isinstance(n.targets[0], ast.Name)}
    moving = ast.literal_eval(literals["MOVING_RESIDUES"])
    assert moving == (7, 15, 22, 30, 37, 45, 53, 60, 68, 75)
    encoding = proof("encoding", ENCODING, "RightAlignedParityEncoding", "verify_encoding.py")
    physical = proof("physical", PHYSICAL, "RightAlignedParity", "verify_parity.py")
    deps = {d["module"]: d for d in encoding["dependencies"]}
    data = deps["P196.UniformCapPrefixGraph.Data"]
    orbit = deps["P196.UniformCapPrefixGraph.Orbit"]
    rank = deps["P196.UniformCapPrefixGraph.Rank"]
    nxt = deps["P196.UniformCapGluing.RightInteriorCoherenceApplication"]
    data_text = Path(data["source"]).read_text()
    assert "def high (t : Fin 228) : Bool := decide (t.val%2=0)" in data_text
    assert ("def moving (t : Fin 228) : Bool := "
            "[7,15,22,30,37,45,53,60,68,75].contains (t.val%76)") in data_text
    orbit_text = Path(orbit["source"]).read_text()
    assert ("theorem original_prefix_geometry : ∀ t : Fin 228,\n"
            "    (tableFrame (t.val%76)).highLeft0.length=(if Six.high t then 1 else 0) ∧\n"
            "    (tableFrame (t.val%76)).targetLeft.length=(if Six.moving t then 1 else 0)") in orbit_text
    assert "def nextPhase (t : Fin 228) : Fin 228 := cycNext 228 (by decide) t" in Path(nxt["source"]).read_text()
    rank_text = Path(rank["source"]).read_text()
    assert "def cycNext (N : Nat) (hN : 0<N) (t : Fin N) : Fin N :=" in rank_text
    assert "⟨(t.val+1)%N,Nat.mod_lt _ hN⟩" in rank_text
    phases = [{"phase": t, "high": t % 2 == 0, "moving": t % 76 in moving,
               "target_phase": (t + 1) % 228,
               "target_column_offset": 0 if t % 76 in moving else 1}
              for t in range(228)]
    low = [p for p in phases if not p["high"]]
    assert len(low) == 114
    assert sum(p["moving"] for p in low) == 18
    assert low[-1] == {"phase": 227, "high": False, "moving": True,
                       "target_phase": 0, "target_column_offset": 0}
    clock = {
        "schema": "p196.packet12.original_low_clock_binding.v1",
        "source_proof": "N76UniformCapPrefixGraph.original_prefix_geometry",
        "selected_clock_dependencies": [data, orbit, rank, nxt],
        "derivation": "Exact selected Six.high/Six.moving/nextPhase/cycNext definitions; the accepted original_prefix_geometry theorem binds highLeft0 and targetLeft lengths.",
        "all_original_phases": phases, "eligible_phases": [p["phase"] for p in low],
        "eligible_count": 114, "moving_eligible_count": 18,
        "stationary_eligible_count": 96, "free_source_j": [0, 14],
        "source_columns": ["j", "j+2"],
        "target_column": "j if moving else j+1",
        "coefficient_bound": [0, 18], "cube_pairs_per_position": 25,
        "raw_clause_count": 114 * 15 * 25,
        "actual_literal_clause_instances_emitted": 0,
        "auxiliary_row228_used": False, "new_Lean_gate_run": False,
    }
    clock_pin = write("CLOCK_BINDING.json", clock)
    native_pin = write("NATIVE_PROOF_BINDING.json", {
        "schema": "p196.packet12.accepted_native_proofs.v1",
        "encoding": encoding, "physical": physical,
        "checker_commit": "e11f65c651edd58d68ba260015d2bfde5102cd7f",
        "compiler_sha256": COMPILER, "checker_sha256": CHECKER,
        "allowed_axioms": sorted(ALLOWED),
        "future_generation_requires_exact_sources_objects_receipts_contracts_runners_logs": True,
        "all_existing_dependency_pairs_rehashed": True,
        "proofs_repeated": False,
    })
    script = pin(Path(__file__))
    freeze = write("SOURCE_FREEZE.json", {
        "schema": "p196.packet12.source_preparation.v1",
        "provider": provider, "normalizer": normalizer, "original_map": mapping,
        "clock_binding": clock_pin, "native_proof_binding": native_pin,
        "snapshot_script": script,
        "expected_raw_clause_count": 42750, "fresh_variables": 0,
        "parent_packet": 11, "parent_model": None, "parent_freeze": None,
        "source_review": None, "executable_config_review": None,
        "generation_permitted": False, "model_generated": False, "query_started": False,
        "scope": "actual Right228 width17, arbitrary rotation, all original low phases; source free neighbours j and j+2; exact moving/stationary target alignment",
        "native_parent_libraries": [
            {"id": "libfile_fe21080489d48191a2c6255a4421e162", "version": 0,
             "archive_sha256": "c76b3b46b8e023c8a41a4cf54bc25384c01cf6ae7c6896d16c865d55de2e1bfe"},
            {"id": "libfile_0f96099f2a7c8191ad71882f8b5b0d97", "version": 0,
             "archive_sha256": "460e7635eb3063f020a96395bf6b9271c37bd75ff2ab74a7bfa072d9a3508577"},
        ],
    })
    print(json.dumps({"freeze": freeze, "clock": clock_pin, "native": native_pin,
                      "raw_count": 42750, "model_generated": False, "query_started": False}))


if __name__ == "__main__":
    main()

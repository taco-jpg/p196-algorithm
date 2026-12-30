#!/usr/bin/env python3
"""Bind four unchanged labelled21 manifests without promoting failed history."""
import argparse
import hashlib
import json
import subprocess
from pathlib import Path

ROOT = Path(__file__).resolve().parents[3]
ORIGINAL_COMMIT = "120654292790a5aa424a0a1052594cfe6ac83430"
BASE = "reports/research/Actual196TwentyOneQueryAssignments/"
GROUP = "Actual196TwentyOneQueryAssignments"
VALIDATOR = "research/checkpoints/4363-t240-fifth/verify-labelled21-manifest-bindings.py"
REGISTRY = "lean/registry.d/Actual196TwentyOneQueryAssignments.json"
RECEIPT = BASE + "verification.json"
FAILURE = BASE + "source_history/attempt_0001_failure.json"
ARCHIVE = BASE + "source_history/QueryAssignments_a538_oom.lean.txt"
MANIFEST_PINS = json.loads("{\"reports/research/Actual196TwentyOneQueryAssignments/publication_manifest.json\":{\"sha256\":\"454feed8fa74074f46fed49996e0727b58b6c5c058fdee4a5dd2137c1fc39386\",\"bytes\":3068,\"git_blob\":\"4dc52a98064c65dd2b98d1e3995431b8ec3ae93f\"},\"reports/research/Actual196TwentyOneQueryAssignments/source_manifest.json\":{\"sha256\":\"08631f43b39586d3375ce46514430427a3652257865c17c9d33708bf0293e1ec\",\"bytes\":2576,\"git_blob\":\"9489daa78a48f7596c75325c460e5c215578f98b\"},\"reports/research/Actual196TwentyOneQueryAssignments/source_history/attempt_0001_publication_manifest.json\":{\"sha256\":\"e4cafe77ab074b0d1a7a84bad112deceb82f6056ae1be3a29376e7f17f5ecf02\",\"bytes\":2611,\"git_blob\":\"914328fd83bc4270cd7d4631c793b8ce6e6df3aa\"},\"reports/research/Actual196TwentyOneQueryAssignments/source_history/attempt_0001_source_manifest.json\":{\"sha256\":\"66086cc0cebf37faf0bf91e277bebe100a32c97df3013d418ea2dd75a2133b0b\",\"bytes\":2119,\"git_blob\":\"c973969d95314e39c93e29a3fc463068f330b0b0\"}}")
FILE_PINS = json.loads("{\"lean/P196/FoldedDFAMonitor/TwentyOneStateLowerBound/QueryDistinctness.lean\":{\"sha256\":\"bb7a09ad4974b1d93728fad249277dffad50ce3bc2936d8f2bce2f30079b607d\",\"bytes\":3113,\"git_blob\":\"086f1000250e23236868d2bbeb613b3c56b1d9a1\"},\"lean/P196/FoldedDFAMonitor/TwentyOneStateLowerBound/QueryAssignments.lean\":{\"sha256\":\"45f7dc21757d11eaad9fc24ea879bf5daaf98fc4e19dcfcefd08c6366861f333\",\"bytes\":7989,\"git_blob\":\"1bd3da51dfca252780614c73498dc7256e872f95\"},\"lean/P196/FoldedDFAMonitor/TwentyOneStateLowerBound/Comparisons.lean\":{\"sha256\":\"f6e7de099ebc1846c4b35161553706d8d8cf85bcebc3cb1790fc4d023600b23f\",\"bytes\":2812,\"git_blob\":\"b03c79c9b9bc14ac3d725e6c674292442e6b781e\"},\"lean/P196/FoldedDFAMonitor/NativeSamples/Negative016.lean\":{\"sha256\":\"31b9bb9819a9ffb9986f222db3bc2e3ff4af589ad9bb8bf29bcae9d5856c05ef\",\"bytes\":9493,\"git_blob\":\"3030d30cf795e935ce0341c8c8eb23902ede1e94\"},\"lean/P196/FoldedDFAMonitor/TwentyOneStateLowerBound/UniversalConstraint.lean\":{\"sha256\":\"2f90307bf9e76866bff5255392551af0d669966f113bebf54a456abf052b13db\",\"bytes\":2237,\"git_blob\":\"3bf9b4bc2bfc636c0055c6b194c1542afa011577\"},\"lean/registry.d/Actual196TwentyOneQueryAssignments.json\":{\"sha256\":\"94e973ea40453ae42135cdbeebf0f0e6fe12f7741b920daa82cd59b52943689d\",\"bytes\":2596,\"git_blob\":\"db08e8d03f033a049e5e13d198784146f359ce3b\"},\"reports/research/Actual196TwentyOneQueryAssignments/verification.json\":{\"bytes\":789297,\"sha256\":\"aaa25be064f040ec5c86c43590b2fec99849e8cc0566bbab519e36670eb2caac\",\"git_blob\":\"ecc0e6bb89a80bf7c88eedec246ceb1549b6f379\"},\"reports/research/Actual196TwentyOneQueryAssignments/source_history/QueryAssignments_a538_oom.lean.txt\":{\"sha256\":\"a538afd5cc88fb073af285bb6043f23ec178af803580a7a48bc48ed6740dac80\",\"bytes\":7876,\"git_blob\":\"4ada7509235f83da873b51f45a525f58e32de5c9\"},\"reports/research/Actual196TwentyOneQueryAssignments/source_history/attempt_0001_failure.json\":{\"sha256\":\"fd2cea138b42eb4563c580472f53f3e5eea75163c5fdff8c831b347f6be6bc59\",\"bytes\":428,\"git_blob\":\"5633ba20cf4b2d560fb8b21e260f1b737bace95b\"}}")

def sha(raw):
    return hashlib.sha256(raw).hexdigest()

def blob(raw):
    return hashlib.sha1(b"blob " + str(len(raw)).encode() + b"\0" + raw).hexdigest()

def identity(raw, pin):
    assert len(raw) == pin["bytes"]
    assert sha(raw) == pin["sha256"] and blob(raw) == pin["git_blob"]

def main():
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("--output", type=Path)
    args = ap.parse_args()
    originals = {}
    for path, pin in MANIFEST_PINS.items():
        raw = subprocess.check_output(["git", "show", ORIGINAL_COMMIT + ":" + path], cwd=ROOT)
        identity(raw, pin)
        originals[path] = json.loads(raw)
    actual = {}
    for path, pin in FILE_PINS.items():
        raw = (ROOT / path).read_bytes()
        identity(raw, pin)
        actual[path] = raw
    receipt = json.loads(actual[RECEIPT])
    failure = json.loads(actual[FAILURE])
    registry = json.loads(actual[REGISTRY])[GROUP]
    assert receipt["status"] == "passed" and receipt["errors"] == []
    assert receipt["source_commit"] == "a23f5ff58fbda569e4dc5c62351070636348fee9"
    assert failure["full_gate"] == "FAIL" and failure["main_published"] is False
    assert failure["run_id"] == 51574000917 and failure["diagnostic"] == "INTERNAL PANIC: out of memory"
    assert failure["failure_module"] == "P196.FoldedDFAMonitor.TwentyOneStateLowerBound.QueryAssignments"
    pub = originals[BASE + "publication_manifest.json"]
    deps = pub["canonical_dependencies"]
    dep_names = {x["module"] for x in deps}
    assert len(deps) == len(dep_names) == 3
    assert pub["source_count"] == 2 and pub["audited_endpoint_count"] == 8
    assert pub["registry_path"] == REGISTRY and pub["registry_sha256"] == FILE_PINS[REGISTRY]["sha256"]
    for dep in deps:
        path = "lean/" + dep["module"].replace(".", "/") + ".lean"
        assert FILE_PINS[path]["sha256"] == dep["source_sha256"]
        assert FILE_PINS[path]["git_blob"] == dep["git_blob"]
        assert receipt["source_modules_sha256"][dep["module"]] == dep["source_sha256"]
    results = []
    for path, old in originals.items():
        current_raw = (ROOT / path).read_bytes()
        current = json.loads(current_raw)
        assert set(current) == set(old) | {"files", "integrity_binding"}
        assert {k: v for k, v in current.items() if k not in {"files", "integrity_binding"}} == old
        assert current["status"] == old["status"] == "PENDING_CANONICAL_GATE"
        historical = "/source_history/" in path
        binding = current["integrity_binding"]
        assert binding["schema"] == "p196-labelled21-manifest-integrity-binding-v1"
        assert binding["original_commit"] == ORIGINAL_COMMIT
        assert binding["original_manifest_git_blob"] == MANIFEST_PINS[path]["git_blob"]
        assert binding["original_manifest_sha256"] == MANIFEST_PINS[path]["sha256"]
        assert binding["validator"] == VALIDATOR
        evidence = FAILURE if historical else RECEIPT
        expected_class = "HISTORICAL_FAILED_ATTEMPT_BYTES_ONLY" if historical else "CURRENT_CANONICAL_ACCEPTED_BYTES"
        expected_status = "FAILED_ORIGINAL_ATTEMPT_NOT_ACCEPTANCE" if historical else "PASSED_CANONICAL_RECEIPT"
        assert binding["source_classification"] == expected_class
        assert binding["evidence_status"] == expected_status
        assert binding["evidence_path"] == evidence
        assert binding["evidence_git_blob"] == FILE_PINS[evidence]["git_blob"]
        assert binding["evidence_sha256"] == FILE_PINS[evidence]["sha256"]
        modules = old["modules"]
        names = [x["module"] for x in modules]
        assert len(names) == len(set(names)) == 2
        assert set(names) == set(registry["modules"])
        assert set(names) == set(receipt["phases"]["kernel_replay"]["accepted_module_keys"])
        if "canonical_dependencies" in old:
            assert old["canonical_dependencies"] == deps
            assert old["registry_path"] == REGISTRY and old["registry_sha256"] == FILE_PINS[REGISTRY]["sha256"]
        if "direct_dependency_source_pin" in old:
            assert old["direct_dependency_source_pin"] == {x["module"]: x["source_sha256"] for x in deps}
        source_paths = {}
        imports = set()
        for mod in modules:
            name = mod["module"]
            canonical = "lean/" + name.replace(".", "/") + ".lean"
            assert mod["path"] == canonical
            actual_path = ARCHIVE if historical and name.endswith(".QueryAssignments") else canonical
            source_paths[name] = actual_path
            assert FILE_PINS[actual_path]["sha256"] == mod["source_sha256"]
            assert FILE_PINS[actual_path]["git_blob"] == mod["git_blob"]
            if not historical:
                assert receipt["source_modules_sha256"][name] == mod["source_sha256"]
            elif name.endswith(".QueryAssignments"):
                assert mod["source_sha256"] != receipt["source_modules_sha256"][name]
                assert actual_path == ARCHIVE
            imports.update(word for line in actual[actual_path].decode().splitlines()
                           if line.startswith("import ") for word in line.removeprefix("import ").split())
        assert binding["module_source_paths"] == source_paths
        assert imports - set(names) == dep_names
        endpoints = [e for mod in modules for e in mod["endpoints"]]
        endpoint_modules = {e: mod["module"] for mod in modules for e in mod["endpoints"]}
        assert len(endpoints) == len(set(endpoints)) == 8
        assert endpoint_modules == registry["endpoint_modules"]
        observed = receipt["endpoint_audits"][GROUP]["observed_axioms"]
        assert set(endpoints) == set(registry["endpoints"]) == set(observed)
        assert receipt["phases"]["axioms"]["endpoint_entries_checked"] == 8
        assert all(set(v) <= {"propext", "Classical.choice", "Quot.sound"} for v in observed.values())
        mapped_paths = list(source_paths.values()) + ["lean/" + x["module"].replace(".", "/") + ".lean" for x in deps]
        mapped_paths += [REGISTRY, evidence]
        expected_files = {p: {"sha256": FILE_PINS[p]["sha256"], "bytes": FILE_PINS[p]["bytes"]} for p in mapped_paths}
        assert len(expected_files) == 7 and current["files"] == expected_files
        assert (RECEIPT in current["files"]) is (not historical)
        assert (FAILURE in current["files"]) is historical
        results.append({"path": path, "current_manifest_sha256": sha(current_raw),
                        "file_count": 7, "source_classification": expected_class,
                        "all_original_fields_preserved": True})
    result = {"status": "PASS_FOUR_LABELLED21_MANIFEST_IDENTITY_BINDINGS",
              "original_commit": ORIGINAL_COMMIT, "manifests": results,
              "current_sources": 2, "historical_sources": 2, "direct_dependencies": 3,
              "current_endpoint_count": 8, "unique_file_identities": len(FILE_PINS),
              "canonical_receipt_sha256": FILE_PINS[RECEIPT]["sha256"],
              "historical_failure_sha256": FILE_PINS[FAILURE]["sha256"],
              "historical_acceptance": "FAILED_ATTEMPT_NOT_PROMOTED",
              "new_Lean_compiler_calls": 0, "new_kernel_replays": 0, "solver_calls": 0,
              "scope": "Metadata identities only. Current acceptance reuses its original passed receipt; failed historical source bytes stay separately classified."}
    if args.output:
        args.output.parent.mkdir(parents=True, exist_ok=True)
        args.output.write_text(json.dumps(result, indent=2) + "\n")
    print(json.dumps(result, sort_keys=True))

if __name__ == "__main__":
    main()

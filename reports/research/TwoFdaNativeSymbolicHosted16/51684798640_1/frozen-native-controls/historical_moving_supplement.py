"""Read-only restoration of the exact historically verified Moving pair.

This is historical compile plus official replay reuse, not a new strict result.
The old unnecessarySimpa warning and absence of warningAsError/imported-audit
stages remain explicit. This helper invokes no proof or query.
"""
from pathlib import Path, PurePosixPath
import base64
import hashlib
import re
import zlib

PACKET_SHA = "2bfcac7e8783418592bcb07911991f27dc0e7922e0b8a0c18ab7ffcc0be4f609"
LIBRARY_SHA = "8e3be589f1b11d3056f0b3f3f4b0a1a324367fa7fc3494e0c1fe8a9732926b43"
REVIEW_SHA = "f9b5c010ddd40f8b03d201a0d68eac4ac34808a17d6971d8e4e655ca0feda2bf"
MODULE = "P196.NeutralNineCap.Moving"
SOURCE_SHA = "30d91e2418a11d5e777c9d2ae411460bb3bc7d57c6e7b4bd107b3fc2386444f8"
OBJECT_SHA = "35ae61c116ee525b0452c395a2da6dbfc22c37d09f6898559fddbcb9105d75d4"
RECEIPT_SHA = "a9fa80f3896ad00f6cff5cebaf05179e0e6dc006cd07ada505977e62fbe2a58a"
COMPILE_LOG_SHA = "2c3d056a096b5edf168541e14a05df61f28c6bcaa4af3f1f403281ac58ce9e20"
REPLAY_LOG_SHA = "e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855"
CHARGE = "P196.NeutralNineCap.Charge"
CHARGE_SOURCE_SHA = "65ec31ea48a795e3077a06a9d3ae1aa4bd0299f9eee6581d661f24db70ff6bb6"
CHARGE_OBJECT_SHA = "2b0e018c8d0c57b030f5c2647ed711699ecc194b66209634682663850eaa8631"
ENDPOINTS = [
 "NeutralNineCap.accepted_nonnine_carry_flip_le",
 "NeutralNineCap.accepted_moving_nonnine_carry_flip",
 "NeutralNineCap.returning_neutral_even_high_exit",
 "NeutralNineCap.returning_neutral_even_inlet_flip",
 "NeutralNineCap.original_even_carry_flip_phase_count"
]


def digest(data):
    return hashlib.sha256(data).hexdigest()


def load_supplement(plan, util, parse):
    pin = plan["historical_moving_supplement"]
    raw = Path(pin["path"]).read_bytes()
    assert digest(raw) == pin["sha256"] == PACKET_SHA and len(raw) == 236504
    packet = parse(raw)
    assert packet["schema"] == "p196-historical-moving-restoration-v1"
    assert packet["status"] == "EXACT_HISTORICAL_PAIR_RECOVERED_INDEPENDENT_BINDING_PENDING"
    assert packet["library_version"] == 17 and packet["library_sha256"] == LIBRARY_SHA
    assert packet["new_math_modules"] == packet["new_audited_endpoint_count"] == 0
    assert packet["restored_old_pairs"] == 1
    for key in ("compiler_invocations", "checker_invocations", "imported_audits", "query_invocations"):
        assert packet[key] == 0
    legacy = packet["legacy_verification"]
    assert legacy == {"compile_exit": 0, "official_replay_exit": 0,
                      "printed_axiom_endpoints": 5,
                      "unnecessary_simpa_warning_preserved": True,
                      "warningAsError_used": False,
                      "separate_imported_audit_recorded": False}
    expected_files = {
      "sources/P196/NeutralNineCap/Moving.lean": SOURCE_SHA,
      "lib/P196/NeutralNineCap/Moving.olean": OBJECT_SHA,
      "verification/attempt02.json": RECEIPT_SHA,
      "verification/attempt02.compile.log": COMPILE_LOG_SHA,
      "verification/attempt02.kernel_replay.log": REPLAY_LOG_SHA
    }
    assert set(packet["files"]) == set(expected_files)
    files = {}
    for name, entry in packet["files"].items():
        rel = PurePosixPath(name)
        assert name and not rel.is_absolute() and ".." not in rel.parts
        assert rel.as_posix() == name and "\\" not in name
        assert entry["encoding"] == "zlib-base64"
        body = zlib.decompress(base64.b64decode(entry["body"], validate=True))
        assert len(body) == entry["bytes"]
        assert digest(body) == entry["sha256"] == expected_files[name]
        files[name] = body
    review_rel = PurePosixPath(pin["review_control_path"])
    assert not review_rel.is_absolute() and ".." not in review_rel.parts
    review_raw = (Path(__file__).resolve().parent / review_rel).read_bytes()
    assert digest(review_raw) == pin["independent_review_sha256"] == REVIEW_SHA
    review = parse(review_raw)
    assert review["status"] == "HISTORICAL_VERIFIED_PAIR_RESTORATION_REVIEW_PASS"
    assert review["packet"]["sha256"] == PACKET_SHA
    assert review["classification"] == "EXACT_HISTORICAL_ALREADY_VERIFIED_PAIR_RESTORATION_ONLY"
    assert all(value is True for value in review["checks"].values())
    audit = review["data_audit"]
    assert audit["closure_count"] == audit["equal_object_pairs"] == 95
    assert audit["equal_source_pairs"] == 94 and audit["new_strict_result"] is False
    assert audit["library17"]["sha256"] == LIBRARY_SHA
    closure = audit["closure"]
    seen, todo = set(), [CHARGE]
    while todo:
        name = todo.pop()
        if name in seen:
            continue
        seen.add(name)
        todo.extend(d for d in plan["modules"][name]["imports"] if d.startswith("P196."))
    assert seen == set(closure) and len(seen) == 95
    different_sources = []
    for name, historical in closure.items():
        current = plan["modules"][name]
        assert historical["object_equal"] is True
        assert current["object_sha256"] == historical["object_sha256"]
        assert current["source_sha256"] == historical["current_source_sha256"]
        assert current["imports"] == historical["imports"]
        if historical["source_equal"]:
            assert historical["archived_source_sha256"] == current["source_sha256"]
        else:
            different_sources.append(name)
    assert different_sources == ["P196.NeutralNineCap.Dynamics"]
    assert len(audit["source_deltas"]) == 1
    change = audit["source_deltas"][0]
    assert change["module"] == different_sources[0] and change["count"] == 1
    dynamics = plan["modules"][change["module"]]
    current_source = (Path(plan["accepted_input_reuse_root"]) / dynamics["source"]).read_bytes()
    assert digest(current_source) == dynamics["source_sha256"] == change["current_source_sha256"]
    assert dynamics["object_sha256"] == change["unchanged_object_sha256"]
    after, before = change["after"].encode(), change["before"].encode()
    assert current_source.count(after) == 1
    assert digest(current_source.replace(after, before, 1)) == change["archived_source_sha256"]
    pair = packet["pair"]
    binding = plan["modules"][MODULE]
    assert MODULE not in plan["targets"] and MODULE not in plan["new_math_targets"]
    assert pair["module"] == MODULE
    assert pair["role"] == "HISTORICAL_ALREADY_VERIFIED_PAIR_RESTORATION_ONLY"
    assert pair["source"] == binding["source"] == "sources/P196/NeutralNineCap/Moving.lean"
    assert pair["object"] == binding["object"] == "lib/P196/NeutralNineCap/Moving.olean"
    assert pair["source_sha256"] == binding["source_sha256"] == SOURCE_SHA
    assert pair["object_sha256"] == binding["object_sha256"] == OBJECT_SHA
    assert pair["imports"] == binding["imports"] == [CHARGE]
    assert pair["endpoints"] == binding["endpoints"] == ENDPOINTS
    assert binding["new_compilation"] is False
    source, obj = files[pair["source"]], files[pair["object"]]
    assert len(source) == 10857 and len(obj) == 494160
    assert re.findall(r"^\s*import\s+([A-Za-z0-9_.]+)\s*$", source.decode(), re.M) == [CHARGE]
    prior_dependency = packet["dependency_binding"]
    current_dependency = plan["modules"][CHARGE]
    for key in ("source", "object", "source_sha256", "object_sha256", "imports"):
        assert prior_dependency[key] == current_dependency[key]
    assert current_dependency["source_sha256"] == CHARGE_SOURCE_SHA
    assert current_dependency["object_sha256"] == CHARGE_OBJECT_SHA
    assert all(name in plan["modules"] for name in current_dependency["imports"])

    receipt_raw = files["verification/attempt02.json"]
    receipt = parse(receipt_raw)
    assert receipt["passed"] is True and receipt["module"] == MODULE
    assert receipt["source_sha256"] == SOURCE_SHA and receipt["olean_sha256"] == OBJECT_SHA
    assert receipt["limits"] == {"cpu_seconds": 1200, "wall_seconds": 1200,
                                 "address_bytes": 8589934592, "lean_threads": 1}
    assert len(receipt["steps"]) == 2
    build, replay = receipt["steps"]
    assert build["action"] == "compile" and replay["action"] == "kernel_replay"
    assert build["exit"] == replay["exit"] == 0
    assert build["args"] == [
      "/tmp/p196_runtime_2fda/bin/lean", "-j1",
      "--root=/workspace/scratch/2fda1e9ac317/construction", "-o",
      "/workspace/scratch/2fda1e9ac317/dependencies/P196/NeutralNineCap/Moving.olean",
      "/workspace/scratch/2fda1e9ac317/construction/P196/NeutralNineCap/Moving.lean"]
    assert replay["args"] == [
      "/workspace/scratch/3bf3583add39/p196_runtime/installed/bin/lean4checker", MODULE]
    assert "-DwarningAsError=true" not in build["args"]
    log = files["verification/attempt02.compile.log"].decode()
    assert "warning: try 'simp' instead of 'simpa'" in log
    assert files["verification/attempt02.kernel_replay.log"] == b""
    assert util.audit_axioms(log, ENDPOINTS) == receipt["axioms"] == pair["axioms"]
    summary = {"module": MODULE, "source_sha256": SOURCE_SHA,
               "object_sha256": OBJECT_SHA, "receipt_sha256": RECEIPT_SHA,
               "verification_kind": "HISTORICAL_COMPILE_AND_OFFICIAL_REPLAY",
               "warningAsError_used": False, "separate_imported_audit_recorded": False}
    assert plan["historical_moving_accepted_prefix"] == [summary]
    return {MODULE: {"source": source, "object": obj}}, [summary], {
      "packet": raw, "receipt": receipt_raw, "review": review_raw,
      "compile_log": files["verification/attempt02.compile.log"],
      "replay_log": files["verification/attempt02.kernel_replay.log"],
      "increment_sha256": digest(raw)}

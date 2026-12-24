"""Restore one separately completed native11 pair from immutable evidence.
Reuse the original compile and official replay with one fresh imported audit.
The interrupted master and ten accepted chain layers remain unchanged.
This helper invokes no compiler, checker, audit, normalizer, or query.
"""
from pathlib import Path, PurePosixPath
import base64
import hashlib
import json
import re
import zlib

PACKET_SHA = "345abb6d0cbe214b7776ba7117e47bf3986b93eb18487ced70326faee34ce2c8"
PARTIAL_SHA = "244ba2490adb15b33ed9cc1e84923ff065f05711ac4fac0de874085718637e79"
OLD_PLAN_SHA = "f94287a78a9d100a1c9997c8b72149a5a34e6cf47b73ef2eaa36d9ca2995710c"
MASTER_SHA = "43a593634bdb0711fb279a47e1d12f276e813a850f30be01cf46213fdff9f938"
TARGET_SHA = "67587da3e1dd5d59e65072b0c26c61f92dc22f4bf32d5b29c33cb7bb40b73e7a"
COMPLETION_SHA = "d49388a60b83b05bc891701f07940b996786281eca6e58e8e962d91dc1bcc9e1"
COMPLETION_CONTROLLER_SHA = "c203a02d4189b40d211ab9ac27b0ba130da38948753f9ae675c392f5709763cf"
COMPLETION_PLAN_SHA = "cd08a241418e2a51fd12d6188ef819f48a80fcb33b01ccb866e73d90ab8b98ce"
CONTROLS_REVIEW_SHA = "630b1bd816161cec31850ff573ecee443486ea744dbe854db8332fc4179a860e"
FINAL_REVIEW_SHA = "5affeed3ac602297fe28b6832ce0fbb38f1b14cb0de59c0a30b17b850ff086ef"
CS = "92c3d35b5bfaa5e0fea413a775d504cf46cd95e1345df61c2274f76779e7e023"
KS = "4265f596843b1f2e9cce8bcd0a3d2015f1f6dbe4ef578b40fc6489317e2eabf9"
US = "3207a1388235d7cb4f44a6e573226b261992a640b61e5eb9d2bf7cadae0940a9"
MODULE = "P196.NeutralNineCap.EightBulkFiveFourteenArithmetic"
SOURCE_SHA = "7c71230d22badaa5c891c393e21383930fdcd8a4059e996057cf8bbece0d6029"
OBJECT_SHA = "2769528a4a574ed96fe5db1b07200515b875d16f30d102a825ef76cb2bc5211a"
ENDPOINTS = ["NeutralNineCap.EightBulkFiveFourteenArithmetic.route_options"]


def digest(data):
    return hashlib.sha256(data).hexdigest()


def load_supplement(plan, util, parse):
    pin = plan["audit_completion_supplement"]
    raw = Path(pin["path"]).read_bytes()
    assert digest(raw) == pin["sha256"] == PACKET_SHA
    packet = parse(raw)
    assert packet["schema"] == "p196.native11.audit_completion.supplement.v1"
    assert packet["status"] == "PASSED_ONE_SEPARATELY_COMPLETED_PAIR"
    assert packet["accepted_input_pairs"] == 237 and packet["resulting_accepted_pairs"] == 238
    assert packet["completed_pair_count"] == 1
    assert packet["original_native11_completed_targets"] == []
    assert packet["original_audit_status"] == "INVOKED_RETURNED_OUTCOME_LOST_ENOSPC"
    assert packet["main_chain_layers_unchanged"] == 10
    assert packet["old_main_chain_new_pairs_unchanged"] == 34
    assert packet["old_width7_supplement_pairs_unchanged"] == 3
    files = {}
    assert len(packet["files"]) == 30
    for name, entry in packet["files"].items():
        rel = PurePosixPath(name)
        assert name and not rel.is_absolute() and ".." not in rel.parts
        assert "\\" not in name and rel.as_posix() == name
        assert entry["encoding"] == "zlib-base64"
        data = zlib.decompress(base64.b64decode(entry["body"], validate=True))
        assert len(data) == entry["bytes"] and digest(data) == entry["sha256"]
        files[name] = data

    def read(name, wanted=None):
        data = files[name]
        if wanted is not None:
            assert digest(data) == wanted
        return data

    partial = packet["original_partial_capture"]
    assert partial["sha256"] == PARTIAL_SHA and partial["bytes"] == 1528567
    assert len(partial["member_paths"]) == len(set(partial["member_paths"])) == 21
    original = dict(partial["envelope"])
    original["files"] = {name: packet["files"][name] for name in partial["member_paths"]}
    original_raw = (json.dumps(original, ensure_ascii=False, indent=2) + "\n").encode()
    assert len(original_raw) == partial["bytes"] and digest(original_raw) == PARTIAL_SHA
    assert original["status"] == "INCOMPLETE_GATE_ENOSPC_NO_NEW_ACCEPTED_MODULE"
    assert original["verified_modules"] == original["completed_targets"] == []
    assert original["partial_target"]["imported_endpoint_audit_verified"] is False
    assert "original_attempt/audit-imported-endpoints-0.json" not in files
    for name in ("audit-imported-endpoints-0.json.tmp", "audit-imported-endpoints-0.log",
                 "target-0.json.tmp", "strict-object-verification.json.tmp"):
        assert read("original_attempt/" + name) == b""

    old_raw = read("original_attempt/native_plan.json", OLD_PLAN_SHA)
    assert read("controls/native_plan.json") == old_raw
    master_raw = read("original_attempt/strict-object-verification.json", MASTER_SHA)
    target_raw = read("original_attempt/target-0.json", TARGET_SHA)
    completion_raw = read("completion/completion-receipt.json", COMPLETION_SHA)
    old, master, target, completion = map(parse, (old_raw, master_raw, target_raw, completion_raw))
    assert old["target_order"][0] == MODULE and len(old["target_order"]) == 41
    assert master["source_plan_sha256"] == OLD_PLAN_SHA
    assert master["status"] == "pending_symbolic_strict_gate_running"
    assert master["completed_targets"] == []
    assert set(master["targets"]) == {MODULE} and master["targets"][MODULE] == target
    assert master["exact_existing_pair_count"] == len(old["modules"]) == 237
    assert master["native_restored_prefix_count"] == 34 and master["width7_restored_pair_count"] == 3
    assert master["all_preflight_inputs_verified"] is True
    assert master["existing_modules_recompiled"] is False
    assert master["existing_modules_replayed"] is False
    assert master["census_or_solver_invocations"] == 0
    assert old["native_prefix_chain"] == plan["native_prefix_chain"][:10]
    assert old["native_accepted_prefix"] == plan["native_accepted_prefix"][:34]
    assert old["width7_accepted_prefix"] == plan["width7_accepted_prefix"]
    for key, wanted in (("compiler_sha256", CS), ("checker_sha256", KS), ("utility_sha256", US)):
        assert old[key] == master[key] == plan[key] == wanted
    assert old["checker_commit"] == master["checker_commit"] == plan["checker_commit"]
    assert read("controls/utility.py", US)
    assert digest(read("controls/native_gate.py")) == old["controller_sha256"]
    assert digest(read("controls/native_prefix_evidence.py")) == old["native_prefix_helper_sha256"]
    assert set(packet["input_bindings"]) == set(original["input_pairs"]) == set(old["modules"])
    for name, binding in old["modules"].items():
        current = plan["modules"][name]
        assert packet["input_bindings"][name] == binding
        for key in ("source", "object", "source_sha256", "object_sha256", "imports"):
            assert current[key] == binding[key]
        captured = original["input_pairs"][name]
        for key in ("source_sha256", "object_sha256", "imports"):
            assert captured[key] == binding[key]

    binding = plan["modules"][MODULE]
    prior = old["targets"][MODULE]
    assert MODULE not in old["modules"] and MODULE not in plan["targets"]
    assert target["module"] == MODULE
    assert target["status"] == "strict_build_and_replay_pass_audit_pending"
    assert target["stage"] == "imported_endpoint_audit"
    assert target["completed_predecessors"] == [] and target["predecessor_objects"] == {}
    assert "endpoint_audit" not in target
    assert target["source_sha256"] == binding["source_sha256"] == SOURCE_SHA
    assert target["object_sha256"] == binding["object_sha256"] == OBJECT_SHA
    assert target["endpoints"] == binding["endpoints"] == ENDPOINTS
    assert target["object_unchanged_after_replay"] is True
    for key in ("source", "object", "source_sha256", "imports", "endpoints"):
        assert binding[key] == prior[key]
    source = read("original_attempt/payload/" + binding["source"], SOURCE_SHA)
    obj = read("original_attempt/payload/" + binding["object"], OBJECT_SHA)
    assert len(source) == 6222 and len(obj) == 2613656
    assert re.findall(r"^\s*import\s+([A-Za-z0-9_.]+)\s*$", source.decode(), re.M) == binding["imports"]
    assert all(name in old["modules"] for name in binding["imports"] if name.startswith("P196."))
    assert target["source"].endswith("/" + binding["source"])
    assert target["object"].endswith("/" + binding["object"])

    build = parse(read("original_attempt/strict-build-0.json",
                       "f1f0b7bc38c2b0955cd5c9d21249b50369ff73c9b8a62e24dd7339918d6b918b"))
    replay = parse(read("original_attempt/official-same-object-replay-0.json",
                        "58bb5b058dc176a9222e5dc778da984e9b8b24f4524c19d3ebc59ef024ef386e"))
    audit = parse(read("completion/fresh-imported-audit.json",
                       "d8996fb3c7f8175bcd3c642eb3ebb017e7803135b311f47b0c6f890ffd5df143"))
    assert target["build"] == build and target["replay"] == replay
    assert master["actions"] == [build, replay]
    assert completion["original_compile"] == build and completion["original_replay"] == replay
    assert completion["fresh_endpoint_audit"] == audit
    assert build["command"] == [old["compiler_path"], "-j1", "-DwarningAsError=true",
                                "-o", target["object"], target["source"]]
    assert replay["command"] == [old["checker_path"], MODULE]
    completion_plan_raw = read("completion_controls/native11_audit_completion_plan.json",
                               COMPLETION_PLAN_SHA)
    completion_plan = parse(completion_plan_raw)
    controller_raw = read("completion_controls/complete_native11_audit.py",
                          COMPLETION_CONTROLLER_SHA)
    assert completion_plan["controller_sha256"] == COMPLETION_CONTROLLER_SHA
    assert completion_plan["module"] == MODULE
    assert completion_plan["source_sha256"] == SOURCE_SHA
    assert completion_plan["object_sha256"] == OBJECT_SHA
    assert completion_plan["endpoints"] == ENDPOINTS
    assert completion_plan["new_source_compilations"] == completion_plan["new_official_replays"] == 0
    assert completion_plan["new_imported_audits"] == 1
    assert completion_plan["utility_sha256"] == US
    assert audit["command"] == [old["compiler_path"], "-j1", "-DwarningAsError=true",
                                completion_plan["output"] + "/AuditSameObject.lean"]
    expected_lean_path = completion_plan["original_gate"] + "/payload/lib"
    for action, filename in ((build, "original_attempt/strict-build-0.log"),
                             (replay, "original_attempt/official-same-object-replay-0.log"),
                             (audit, "completion/fresh-imported-audit.log")):
        assert action["status"] == "passed" and action["exit_code"] == 0
        assert action["wall_timeout"] is False
        assert action["cpu_limit_seconds"] == 1200 and action["wall_limit_seconds"] == 1210
        assert action["address_space_limit_bytes"] == 8 * 1024**3
        assert action["LEAN_NUM_THREADS"] == "1" and len(action["cpu_affinity"]) == 1
        assert action["LEAN_PATH"] == expected_lean_path
        assert action["cwd"] == completion_plan["original_gate"] + "/payload/sources"
        log = read(filename)
        assert digest(log) == action["log_sha256"]
        if action is not replay:
            assert util.audit_axioms(log.decode(), ENDPOINTS) == target["build_axioms"] == completion["axioms"]

    assert completion["schema"] == "p196-native11-audit-only-completion-v1"
    assert completion["status"] == "passed"
    assert completion["plan_sha256"] == COMPLETION_PLAN_SHA
    assert completion["controller_sha256"] == COMPLETION_CONTROLLER_SHA
    assert completion["original_audit_status"] == "INVOKED_RETURNED_OUTCOME_LOST_ENOSPC"
    assert completion["source_compilations"] == completion["official_replays"] == completion["query_invocations"] == 0
    assert completion["imported_audits"] == 1 and completion["original_evidence_modified"] is False
    assert completion["module"] == MODULE and completion["endpoints"] == ENDPOINTS
    assert completion["source_sha256"] == SOURCE_SHA and completion["object_sha256"] == OBJECT_SHA
    assert completion["original_target_receipt_sha256"] == TARGET_SHA
    assert completion["original_master_sha256"] == MASTER_SHA
    assert completion["accepted_input_pairs"] == 237 and completion["exact_object_inventory"] == 238
    assert completion["all_original_inputs_unchanged"] is True
    assert completion["original_compiled_replayed_and_audited_object_identical"] is True
    audit_source = ("import " + MODULE + "\n" +
                    "".join("#print axioms " + e + "\n" for e in ENDPOINTS)).encode()
    assert read("completion/AuditSameObject.lean") == read("original_attempt/AuditTarget0.lean") == audit_source
    assert digest(audit_source) == completion["audit_source_sha256"] == target["audit_source_sha256"]
    reviewed = parse(read("reviews/audit_only_controls_independent_review.json", CONTROLS_REVIEW_SHA))
    assert reviewed["passed"] is True and reviewed["execution_performed"] is False
    assert reviewed["exact_reviewed_source"].encode() == controller_raw
    assert reviewed["exact_reviewed_plan"].encode() == completion_plan_raw
    final_review = parse(read("reviews/audit_completion_independent_binding.json", FINAL_REVIEW_SHA))
    assert final_review["status"] == "ORIGINAL_COMPILE_REPLAY_AND_FRESH_IMPORTED_AUDIT_COMPLETE_VERIFICATION_PASS"
    assert len(packet["verified_modules"]) == 1
    assert packet["verified_modules"][0]["source_sha256"] == SOURCE_SHA
    assert packet["verified_modules"][0]["object_sha256"] == OBJECT_SHA
    summary = {"module": MODULE, "source_sha256": SOURCE_SHA, "object_sha256": OBJECT_SHA,
               "receipt_sha256": COMPLETION_SHA,
               "verification_kind": "ORIGINAL_COMPILE_REPLAY_PLUS_FRESH_IMPORTED_AUDIT"}
    assert plan["audit_completion_accepted_prefix"] == [summary]
    return {MODULE: {"source": source, "object": obj}}, [summary], {
        "packet": raw, "original_master": master_raw, "original_plan": old_raw,
        "completion": completion_raw, "increment_sha256": digest(raw)}

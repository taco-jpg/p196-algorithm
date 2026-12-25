"""Data-only restoration of one exact accepted hosted16 pair.
No proof stage, controller, or query is invoked. Earlier histories remain separate.
"""
from pathlib import Path, PurePosixPath
import base64
import hashlib
import re
import zlib

CS = '92c3d35b5bfaa5e0fea413a775d504cf46cd95e1345df61c2274f76779e7e023'
KS = '4265f596843b1f2e9cce8bcd0a3d2015f1f6dbe4ef578b40fc6489317e2eabf9'
US = '3207a1388235d7cb4f44a6e573226b261992a640b61e5eb9d2bf7cadae0940a9'
RS = '60929e776bf4c9fdeee5d9b717090407bd20091d002f7a7fa754af668d9b21e9'
PACKET_SHA = '769af431096ced4ae4ec2ea1b5b55348b5edb9e383b9e998e091726bcb063ac5'
PLAN_SHA = '2c48099edb7330e38192e5c6a5a6f238a4b6e35bb7dab347ed886c1adb6698c9'
CONTROLLER_SHA = '585edbe140f0eb0116bc4bf541223526e4cbf00398b510f83ce9b7ab1f5d723b'
MASTER_SHA = 'bcfea4deb92c5ec678f2b3eae332a38015c4fd7dcdca9f7800acb61df9462217'
FAILED_MODULE = 'P196.NeutralNineCap.EightBulkFifteenTail'
FAILED_SOURCE_SHA = 'ab8feaa731d88e8c8ca70738c91f6b8437580e755f8b5d0c638cb13daaf28da9'
FAILED_LOG_SHA = 'e00866d5c2009d6c6f73823eea7de3fba82306265fd44e7fd493e656d583ebd5'
PRIMARY_REVIEW_SHA = 'ea67a2407a06621faf4a19766fc5c84f39faed4b2e10b2ab8f3aff86ae18768c'
SECONDARY_REVIEW_SHA = '612b7ad8de35ade7edac917680c2e863cb73df51702d524bf7dc6a9a7dadd040'
EXPECTED = [
  {
    "module": "P196.NeutralNineCap.EightBulkFifteenPredecessors",
    "source_sha256": "051f30ff135c339f5018feafa9e42235d8b40f38205d89bc47509027dbbd0970",
    "object_sha256": "879852abebdd0f372a45ebd90cc27a123969a7058443d56ac7715d2adc527c48",
    "receipt_sha256": "7cc234d042610158baed92c3ef2738dced65933abc8c13cebed2a1d510c20c39"
  }
]
FOUNDATION_FIELDS = [
  "utility_sha256",
  "restorer_sha256",
  "inherited_plan_sha256",
  "compiler_path",
  "checker_path",
  "compiler_sha256",
  "checker_sha256",
  "checker_commit",
  "base_pins_sha256",
  "base_zip_sha256",
  "limits",
  "artifact",
  "base_modules",
  "accepted_prefix",
  "restoration_targets",
  "native_prefix_helper_sha256",
  "inherited_modules",
  "native_accepted_prefix",
  "native_prefix_chain",
  "width7_accepted_prefix",
  "width7_supplement",
  "width7_supplement_helper_sha256",
  "audit_completion_accepted_prefix",
  "audit_completion_supplement",
  "audit_completion_supplement_helper_sha256",
  "interrupted_predecessor_plan_sha256",
  "accepted_input_reuse_root",
  "input_materialization_mode",
  "min_free_output_bytes",
  "historical_moving_accepted_prefix",
  "historical_moving_supplement",
  "historical_moving_supplement_helper_sha256",
  "historical_moving_input_reuse_root",
  "original_native13_incomplete",
  "prior_hosted13",
  "hosted14_accepted_prefix",
  "hosted14_input_reuse_root",
  "hosted14_supplement_helper_sha256",
  "hosted14_supplement",
  "prior_hosted14",
  "hosted15_accepted_prefix",
  "hosted15_input_reuse_root",
  "hosted15_supplement_helper_sha256",
  "hosted15_supplement",
  "prior_hosted15"
]


def digest(data):
    return hashlib.sha256(data).hexdigest()


def safe_name(name):
    p = PurePosixPath(name)
    assert name and not p.is_absolute() and ".." not in p.parts
    assert "\\" not in name and p.as_posix() == name
    return p


def load_supplement(plan, util, parse):
    pin = plan["hosted16_supplement"]
    raw = Path(pin["path"]).read_bytes()
    assert len(raw) == pin["bytes"] == 31706132
    assert digest(raw) == pin["sha256"] == PACKET_SHA
    assert pin["plan_sha256"] == PLAN_SHA and pin["controller_sha256"] == CONTROLLER_SHA
    assert pin["master_sha256"] == MASTER_SHA
    packet = parse(raw)
    assert packet["schema"] == "p196.native.symbolic.strict_increment.v1"
    assert packet["batch_status"] == "failed" and packet["accepted_input_pairs"] == 257
    assert packet["existing_proof_rebuilds"] == packet["query_executions"] == 0
    names = [x["module"] for x in EXPECTED]
    assert packet["completed_targets"] == names
    assert packet["source_plan_sha256"] == PLAN_SHA and packet["master_receipt_sha256"] == MASTER_SHA
    assert packet["packager_sha256"] == "c16abe6d429c02ef49c18bab1c36175bd93505fea9b3b0f827e1cdb04e2cc0e2"
    assert len(packet["files"]) == 348
    files = {}
    for name, entry in packet["files"].items():
        safe_name(name)
        assert entry["encoding"] == "zlib-base64"
        data = zlib.decompress(base64.b64decode(entry["body"], validate=True))
        assert len(data) == entry["bytes"] and digest(data) == entry["sha256"]
        files[name] = data
    def read(name):
        return files[name]
    old_raw = read("output/native_plan.json")
    assert digest(old_raw) == PLAN_SHA and read("controls/native_plan.json") == old_raw
    old = parse(old_raw)
    assert digest(read("controls/native_gate.py")) == old["controller_sha256"] == CONTROLLER_SHA
    assert digest(read("controls/utility.py")) == old["utility_sha256"] == US
    assert digest(read("controls/restore84.py")) == old["restorer_sha256"] == RS
    for key in FOUNDATION_FIELDS:
        assert old[key] == plan[key], key
    assert len(old["modules"]) == 257 and len(plan["modules"]) == 258
    assert list(old["modules"]) == list(plan["modules"])[:257]
    assert all(b == plan["modules"][n] for n, b in old["modules"].items())
    assert list(plan["modules"])[257:] == names
    assert set(names).isdisjoint(plan["targets"]) and set(names).isdisjoint(plan["new_math_targets"])
    manifest = parse(read("output/artifact_files.json"))
    assert len(manifest) == 604
    for name, data in files.items():
        if name.startswith("output/") and name != "output/artifact_files.json":
            assert manifest[name[7:]] == digest(data)
    for b in old["modules"].values():
        for kind in ("source", "object"):
            assert manifest["payload/" + b[kind]] == b[kind + "_sha256"]
    expected_objects = {"payload/" + b["object"] for b in old["modules"].values()}
    expected_objects.update("payload/" + old["targets"][n]["object"] for n in names)
    assert {n for n in manifest if n.startswith("payload/lib/") and n.endswith(".olean")} == expected_objects
    assert len(expected_objects) == 258
    master_raw = read("output/strict-object-verification.json")
    assert digest(master_raw) == MASTER_SHA
    master = parse(master_raw)
    assert master["status"] == "failed"
    assert master["source_plan_sha256"] == PLAN_SHA and master["controller_sha256"] == CONTROLLER_SHA
    assert master["compiler_sha256"] == CS and master["checker_sha256"] == KS
    assert master["utility_sha256"] == US and master["restorer_sha256"] == RS
    assert master["exact_existing_pair_count"] == 257 and master["restored_prefix_count"] == 84
    assert master["native_restored_prefix_count"] == 43
    assert master["native_prefix_validation"] == old["native_accepted_prefix"]
    assert master["native_prefix_increment_sha256s"] == [x["sha256"] for x in old["native_prefix_chain"]]
    assert digest(read("controls/native_prefix_evidence.py")) == old["native_prefix_helper_sha256"] == master["native_prefix_helper_sha256"]
    for prefix, count, validation, helper, evidence in (
        ("width7", 3, "width7_prefix_validation", "width7_supplement.py", "width7-supplement-packet.json"),
        ("audit_completion", 1, "audit_completion_validation", "audit_completion_supplement.py", "audit-completion-packet.json"),
        ("historical_moving", 1, "historical_moving_validation", "historical_moving_supplement.py", "historical-moving-packet.json"),
        ("hosted14", 3, "hosted14_validation", "hosted14_supplement.py", "hosted14-supplement-packet.json"),
        ("hosted15", 6, "hosted15_validation", "hosted15_supplement.py", "hosted15-supplement-packet.json")
    ):
        assert master[prefix + "_restored_pair_count"] == count
        assert master[validation] == old[prefix + "_accepted_prefix"]
        assert master[prefix + "_supplement_sha256"] == old[prefix + "_supplement"]["sha256"]
        assert master[prefix + "_supplement_helper_sha256"] == old[prefix + "_supplement_helper_sha256"]
        assert digest(read("controls/" + helper)) == old[prefix + "_supplement_helper_sha256"]
        assert digest(read("output/evidence/" + evidence)) == old[prefix + "_supplement"]["sha256"]
    assert master["all_preflight_inputs_verified"] is True
    assert master["existing_modules_recompiled"] is master["existing_modules_replayed"] is False
    assert master["census_or_solver_invocations"] == 0
    for key in ("compiler_sha256", "checker_sha256", "checker_commit", "base_pins_sha256", "base_zip_sha256"):
        assert master[key] == old[key] == plan[key]
    assert master["target_order"] == old["target_order"]
    assert master["completed_targets"] == old["target_order"][:1] == names
    assert old["target_order"][1] == FAILED_MODULE
    assert master["blocked_targets"] == packet["blocked_targets"] == old["target_order"][2:]
    assert len(master["blocked_targets"]) == 26
    pairs, summaries, verified, previous, actions = {}, [], [], {}, []
    for i, expected in enumerate(EXPECTED):
        name = expected["module"]
        target_raw = read("output/target-" + str(i) + ".json")
        assert digest(target_raw) == expected["receipt_sha256"]
        t = parse(target_raw)
        assert t == master["targets"][name]
        b, current = old["targets"][name], plan["modules"][name]
        assert t["status"] == "passed" and t["stage"] == "complete"
        assert t["module"] == name and t["endpoints"] == b["endpoints"]
        assert t["completed_predecessors"] == names[:i] and t["predecessor_objects"] == previous
        for flag in ("source_unchanged", "object_unchanged", "object_unchanged_after_replay",
                     "strict_object_and_replayed_object_identical"):
            assert t[flag] is True
        assert current == dict(b, object_sha256=expected["object_sha256"])
        assert t["source_sha256"] == expected["source_sha256"] == b["source_sha256"]
        assert t["object_sha256"] == expected["object_sha256"]
        source, obj = read("output/payload/" + b["source"]), read("output/payload/" + b["object"])
        assert digest(source) == expected["source_sha256"] and digest(obj) == expected["object_sha256"]
        assert re.findall(r"^\s*import\s+([A-Za-z0-9_.]+)\s*$", source.decode(), re.M) == current["imports"]
        assert all(n in old["modules"] or n in previous for n in current["imports"] if n.startswith("P196."))
        assert t["source"].endswith("/" + b["source"]) and t["object"].endswith("/" + b["object"])
        assert t["build"]["command"] == [old["compiler_path"], "-j1", "-DwarningAsError=true", "-o", t["object"], t["source"]]
        assert t["replay"]["command"] == [old["checker_path"], name]
        ac = t["endpoint_audit"]["command"]
        assert ac[:3] == [old["compiler_path"], "-j1", "-DwarningAsError=true"]
        assert len(ac) == 4 and PurePosixPath(ac[3]).name == "AuditTarget" + str(i) + ".lean"
        for key, prefix in (("build", "strict-build-"), ("replay", "official-same-object-replay-"),
                            ("endpoint_audit", "audit-imported-endpoints-")):
            stem = prefix + str(i)
            a = t[key]
            assert a["name"] == stem and a["status"] == "passed" and a["exit_code"] == 0
            assert a["wall_timeout"] is False
            assert a["cpu_limit_seconds"] == 1200 and a["wall_limit_seconds"] == 1210
            assert a["address_space_limit_bytes"] == 8 * 1024**3
            assert a["LEAN_NUM_THREADS"] == "1" and len(a["cpu_affinity"]) == 1
            assert parse(read("output/" + stem + ".json")) == a
            log = read("output/" + stem + ".log")
            assert digest(log) == a["log_sha256"]
            if key != "replay":
                assert util.audit_axioms(log.decode(), b["endpoints"]) == t["axioms"] == t["build_axioms"]
            actions.append(a)
        audit = ("import " + name + "\n" + "".join("#print axioms " + e + "\n" for e in b["endpoints"])).encode()
        assert read("output/AuditTarget" + str(i) + ".lean") == audit and digest(audit) == t["audit_source_sha256"]
        pairs[name] = {"source": source, "object": obj}
        summaries.append(dict(expected))
        verified.append(dict(expected, endpoints=b["endpoints"], axioms=t["axioms"], classification="new_mathematical_result"))
        previous[name] = expected["object_sha256"]
    assert sum(len(x["endpoints"]) for x in verified) == 2
    assert plan["hosted16_accepted_prefix"] == summaries and packet["verified_modules"] == verified
    failed = parse(read("output/target-1.json"))
    assert failed == master["targets"][FAILED_MODULE] == packet["nonpassed_targets"][FAILED_MODULE]
    assert set(master["targets"]) == set(names + [FAILED_MODULE])
    assert failed["status"] == "failed" and failed["stage"] == "strict_compile"
    assert failed["source_sha256"] == old["targets"][FAILED_MODULE]["source_sha256"] == FAILED_SOURCE_SHA
    assert failed["completed_predecessors"] == names and failed["predecessor_objects"] == previous
    assert failed["build"]["status"] == "failed" and failed["build"]["exit_code"] == 1
    assert failed["build"]["wall_timeout"] is False
    assert parse(read("output/strict-build-1.json")) == failed["build"]
    assert digest(read("output/strict-build-1.log")) == failed["build"]["log_sha256"] == FAILED_LOG_SHA
    assert "payload/" + old["targets"][FAILED_MODULE]["object"] not in manifest
    assert master["actions"] == actions + [failed["build"]]
    reviews = {}
    for label, wanted in (("primary", PRIMARY_REVIEW_SHA), ("secondary", SECONDARY_REVIEW_SHA)):
        rp = pin[label + "_review"]
        data = (Path(__file__).resolve().parent / safe_name(rp["control_path"])).read_bytes()
        assert digest(data) == rp["sha256"] == wanted
        reviews[label] = data
    primary, secondary = parse(reviews["primary"]), parse(reviews["secondary"])
    assert primary["status"] == "PRIMARY_EXACT_PREFIX_BINDING_PASS"
    assert primary["increment"]["sha256"] == PACKET_SHA and primary["resulting_own_pairs"] == 258
    assert primary["accepted_new_modules"] == 1 and primary["accepted_new_endpoints"] == 2
    assert secondary["status"] == "ACTUAL_COMPLETED_PREFIX_VERIFIED_BATCH_FAILED"
    assert secondary["increment"]["sha256"] == PACKET_SHA
    assert secondary["actual_complete_targets"] == 1 and secondary["resulting_pairs_for_this_chain"] == 258
    assert secondary["actual_printed_endpoints"] == 2 and secondary["strict_stage_passes"] == 3
    return pairs, summaries, {"packet": raw, "plan": old_raw, "master": master_raw,
                             "primary_review": reviews["primary"], "secondary_review": reviews["secondary"],
                             "increment_sha256": digest(raw)}



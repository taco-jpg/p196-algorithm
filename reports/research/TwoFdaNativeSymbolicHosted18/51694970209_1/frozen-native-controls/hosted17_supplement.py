"""Data-only restoration of six exact accepted hosted17 pairs.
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
PACKET_SHA = 'fa2d81e3cd082c5291e3139d67f73b10e7fd9d602546ec9f7f203cf3e0b8d4b6'
PLAN_SHA = '7a421c260c9054e1a7aba92c55c9a6872b23e617a7300c8146f4e61da8bb1acd'
CONTROLLER_SHA = 'f79ae7cde4dcb675a47041e2ca0105e85308c31fbeb97ddd916e1a8db8e0b1a1'
MASTER_SHA = '1ca7274b0efca532d14f719fe048956c673a4fe63e4a8fcced0d993126a3964b'
FAILED_MODULE = 'P196.NeutralNineCap.EightBulkSeventeenElevenBridge'
FAILED_SOURCE_SHA = 'a60bd35b99eb04e2020a92aa10ffdc48d571cd03288b4500a46e339a1a557268'
FAILED_LOG_SHA = '3ad4098c32756de1bebeda24186a0bd1fea54d988824c9b46c9f1b821819e798'
PRIMARY_REVIEW_SHA = '838db90b369ce433c41e0f2b2b32dfafc8a7df707ef72015f2c78cf02cc74ff1'
SECONDARY_REVIEW_SHA = '11adb766f81177c7ec6dba1b4e5e21478b729ba033db9fefd623ef37090d8850'
EXPECTED = [
  {
    "module": "P196.NeutralNineCap.EightBulkFifteenTail",
    "source_sha256": "299f95a5f1f60d070f170a251c18fd70d3abfe2106db87ad1e1623a09a9dfff7",
    "object_sha256": "5fe9d4eb99ce128e446229362737d3eb898e28760bf6658ed1591cc9af0fcea4",
    "receipt_sha256": "2960ae7f280ef335952f4be4df646a48f6f1bdbfc34e03fdcb2bf4a6bea845ca"
  },
  {
    "module": "P196.NeutralNineCap.EightBulkThirteenPredecessors",
    "source_sha256": "e85d0238e99dd8c8be41b17f9d04036161f24a487a0580dabc8585ade005ce3b",
    "object_sha256": "76fd424a3a776d07d167fc1e23f240551a086686c808efcf05b3270e3e77a47d",
    "receipt_sha256": "f8d2ea5224b1e601ae9893f5f119531caa44780a62b442bc362d6b033e482d52"
  },
  {
    "module": "P196.NeutralNineCap.EightBulkThirteenTail",
    "source_sha256": "ac9a7572b20e17c2292155f613804bdfeb08e898feb65a6790466ea7937305fd",
    "object_sha256": "8c5bc3a40d8bd35e6d5963494364058fa1e7fb9219e7ff2943f7608cdb22e116",
    "receipt_sha256": "6fd926abda274340e2d7aca59c3bf54c6997e825c3381cfbfecb1754218512c9"
  },
  {
    "module": "P196.NeutralNineCap.EightBulkThirteenMatchedTail",
    "source_sha256": "18bb4ebbe66ce3c3fc217e951948feb7c224881f843d29fb44da572464c392c8",
    "object_sha256": "0cdcfd44bdc5f6f638b3ed64fee722ebcc7d6a2046d8ae59ee400dd3c8246c34",
    "receipt_sha256": "e1f8228de19e9e3862b6a3384f714533fe0d6808f4c32da2920422cea986d1f0"
  },
  {
    "module": "P196.NeutralNineCap.EightBulkSeventeenPredecessors",
    "source_sha256": "f6a6af3a237ad3a68a511208c589d11df1a863f05460629e7746e2f8ca6be6aa",
    "object_sha256": "1351cb140dece84bcf4c6c5a4d41acfff8b7d340aab6e112e411b4d3736b9019",
    "receipt_sha256": "5212d901e9a573139afb1a532cf26bec0e6ed88700ab47469f789be3bee8b5d8"
  },
  {
    "module": "P196.NeutralNineCap.EightBulkSeventeenBranches",
    "source_sha256": "3f57bd022c456ec6374756b2166fa15295c1ae2c4ca476cb1ee1d26c48dc6cf3",
    "object_sha256": "165ff5dd99e89875af2839d5060aacf5900d8c4f55db3a5d7104d591aca5b245",
    "receipt_sha256": "5b3f34955fa240795dad38385630bfebd13230cfa42c7db857a2f8989813a0e6"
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
  "prior_hosted15",
  "hosted16_accepted_prefix",
  "hosted16_input_reuse_root",
  "hosted16_supplement_helper_sha256",
  "hosted16_supplement",
  "prior_hosted16"
]


def digest(data):
    return hashlib.sha256(data).hexdigest()


def safe_name(name):
    p = PurePosixPath(name)
    assert name and not p.is_absolute() and ".." not in p.parts
    assert "\\" not in name and p.as_posix() == name
    return p


def load_supplement(plan, util, parse):
    pin = plan["hosted17_supplement"]
    raw = Path(pin["path"]).read_bytes()
    assert len(raw) == pin["bytes"] == 66236060
    assert digest(raw) == pin["sha256"] == PACKET_SHA
    assert pin["plan_sha256"] == PLAN_SHA and pin["controller_sha256"] == CONTROLLER_SHA
    assert pin["master_sha256"] == MASTER_SHA
    packet = parse(raw)
    assert packet["schema"] == "p196.native.symbolic.strict_increment.v1"
    assert packet["batch_status"] == "failed" and packet["accepted_input_pairs"] == 258
    assert packet["existing_proof_rebuilds"] == packet["query_executions"] == 0
    names = [x["module"] for x in EXPECTED]
    assert packet["completed_targets"] == names
    assert packet["source_plan_sha256"] == PLAN_SHA and packet["master_receipt_sha256"] == MASTER_SHA
    assert packet["packager_sha256"] == "c16abe6d429c02ef49c18bab1c36175bd93505fea9b3b0f827e1cdb04e2cc0e2"
    assert len(packet["files"]) == 411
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
    assert len(old["modules"]) == 258 and len(plan["modules"]) == 264
    assert list(old["modules"]) == list(plan["modules"])[:258]
    assert all(b == plan["modules"][n] for n, b in old["modules"].items())
    assert list(plan["modules"])[258:] == names
    assert set(names).isdisjoint(plan["targets"]) and set(names).isdisjoint(plan["new_math_targets"])
    manifest = parse(read("output/artifact_files.json"))
    assert len(manifest) == 655
    for name, data in files.items():
        if name.startswith("output/") and name != "output/artifact_files.json":
            assert manifest[name[7:]] == digest(data)
    for b in old["modules"].values():
        for kind in ("source", "object"):
            assert manifest["payload/" + b[kind]] == b[kind + "_sha256"]
    expected_objects = {"payload/" + b["object"] for b in old["modules"].values()}
    expected_objects.update("payload/" + old["targets"][n]["object"] for n in names)
    assert {n for n in manifest if n.startswith("payload/lib/") and n.endswith(".olean")} == expected_objects
    assert len(expected_objects) == 264
    master_raw = read("output/strict-object-verification.json")
    assert digest(master_raw) == MASTER_SHA
    master = parse(master_raw)
    assert master["status"] == "failed"
    assert master["source_plan_sha256"] == PLAN_SHA and master["controller_sha256"] == CONTROLLER_SHA
    assert master["compiler_sha256"] == CS and master["checker_sha256"] == KS
    assert master["utility_sha256"] == US and master["restorer_sha256"] == RS
    assert master["exact_existing_pair_count"] == 258 and master["restored_prefix_count"] == 84
    assert master["native_restored_prefix_count"] == 43
    assert master["native_prefix_validation"] == old["native_accepted_prefix"]
    assert master["native_prefix_increment_sha256s"] == [x["sha256"] for x in old["native_prefix_chain"]]
    assert digest(read("controls/native_prefix_evidence.py")) == old["native_prefix_helper_sha256"] == master["native_prefix_helper_sha256"]
    for prefix, count, validation, helper, evidence in (
        ("width7", 3, "width7_prefix_validation", "width7_supplement.py", "width7-supplement-packet.json"),
        ("audit_completion", 1, "audit_completion_validation", "audit_completion_supplement.py", "audit-completion-packet.json"),
        ("historical_moving", 1, "historical_moving_validation", "historical_moving_supplement.py", "historical-moving-packet.json"),
        ("hosted14", 3, "hosted14_validation", "hosted14_supplement.py", "hosted14-supplement-packet.json"),
        ("hosted15", 6, "hosted15_validation", "hosted15_supplement.py", "hosted15-supplement-packet.json"),
        ("hosted16", 1, "hosted16_validation", "hosted16_supplement.py", "hosted16-supplement-packet.json")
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
    assert master["completed_targets"] == old["target_order"][:6] == names
    assert old["target_order"][6] == FAILED_MODULE
    assert master["blocked_targets"] == packet["blocked_targets"] == old["target_order"][7:]
    assert len(master["blocked_targets"]) == 20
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
    assert sum(len(x["endpoints"]) for x in verified) == 15
    assert plan["hosted17_accepted_prefix"] == summaries and packet["verified_modules"] == verified
    failed = parse(read("output/target-6.json"))
    assert failed == master["targets"][FAILED_MODULE] == packet["nonpassed_targets"][FAILED_MODULE]
    assert set(master["targets"]) == set(names + [FAILED_MODULE])
    assert failed["status"] == "failed" and failed["stage"] == "strict_compile"
    assert failed["source_sha256"] == old["targets"][FAILED_MODULE]["source_sha256"] == FAILED_SOURCE_SHA
    assert failed["completed_predecessors"] == names and failed["predecessor_objects"] == previous
    assert failed["build"]["status"] == "failed" and failed["build"]["exit_code"] == 1
    assert failed["build"]["wall_timeout"] is False
    assert parse(read("output/strict-build-6.json")) == failed["build"]
    assert digest(read("output/strict-build-6.log")) == failed["build"]["log_sha256"] == FAILED_LOG_SHA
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
    assert primary["increment"]["sha256"] == PACKET_SHA and primary["resulting_own_pairs"] == 264
    assert primary["accepted_new_modules"] == 6 and primary["accepted_new_endpoints"] == 15
    assert secondary["status"] == "ACTUAL_COMPLETED_PREFIX_VERIFIED_BATCH_FAILED"
    assert secondary["increment"]["sha256"] == PACKET_SHA
    assert secondary["actual_complete_targets"] == 6 and secondary["resulting_pairs_for_this_chain"] == 264
    assert secondary["actual_printed_endpoints"] == 15 and secondary["strict_stage_passes"] == 18
    return pairs, summaries, {"packet": raw, "plan": old_raw, "master": master_raw,
                             "primary_review": reviews["primary"], "secondary_review": reviews["secondary"],
                             "increment_sha256": digest(raw)}



"""Data-only restoration of six exact accepted hosted15 pairs.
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
PACKET_SHA = '5ad0848d04afaea9a432d306e293326de854a514fc00952971a89f98be5842a1'
PLAN_SHA = 'd8d62e6073a103f34a3d67e3fa9deb771b724f001d1526f249df9dfd39196a5e'
CONTROLLER_SHA = '82cedeab107da19d5806339990700df093950a1d03d02b56c0c10c20686ff1a2'
MASTER_SHA = '6fff851d55b6e6fceef6bcf65c5fc184a1d29d88abf51bdf6383cded04001ff6'
FAILED_MODULE = 'P196.NeutralNineCap.EightBulkFifteenPredecessors'
FAILED_SOURCE_SHA = '8b2418095cb866b9117f53cd96497ed1092859888077ea10db3aea0ddd69fabc'
FAILED_LOG_SHA = '23e72a8541d5bad2b52cb3cd8d74cdc79062b084d61a76b586a2340edeca43d6'
PRIMARY_REVIEW_SHA = '90b617eb8190f311e341c1150e1a16f235dd6223f774ff227cb7a0b9b1ea059b'
SECONDARY_REVIEW_SHA = 'c456c2ef8146fadd1b80ed1f3aa40fa4fb74097256a76153f6c718eb9ca17e48'
EXPECTED = [
  {
    "module": "P196.NeutralNineCap.EightBulkElevenTail",
    "source_sha256": "10e38948cfaa3663161e93ea8d96d41623562df511e44f5689bd2ab180fc2cc7",
    "object_sha256": "efbf9874d56c864c4b859246a1f37487174fe6ecf77196970a5bcfb948b1e2e1",
    "receipt_sha256": "8f8a2c4458333cdbfe62db4b845dd8412414841f7c600590e8b50712fba15f6d"
  },
  {
    "module": "P196.NeutralNineCap.EightBulkTenTail",
    "source_sha256": "be57002b168919b3529c7b3c9f265756d3814d804f9ab507a7d318af7485884d",
    "object_sha256": "37931a3f7365417c827380919e8343e8428c698417c827fc4d323790cbcbdd49",
    "receipt_sha256": "0abacfa69239c0fffccb933818313084d21b682f123092246723308356f46a2d"
  },
  {
    "module": "P196.NeutralNineCap.EightBulkDoubleElevenCorridor",
    "source_sha256": "6110d402db991695a8ca9ade08af103bbee3d7bb2c7d0b29c1f0ad6fd20a9100",
    "object_sha256": "7d00b9f684285d596c09cfa9ef519f9e269717593dedee5ddba791aa5e2f9369",
    "receipt_sha256": "cdfc42f56b4a3c85a943db30ed59fedc0c78354f288fb4055001a290ab6ebc49"
  },
  {
    "module": "P196.NeutralNineCap.EightBulkTwelvePredecessors",
    "source_sha256": "0437920cae4eaccc1fc5fe04c0fc40ac6258c0ddb9170bc2f8167573db63b787",
    "object_sha256": "5596fa89982ea7b5d5068c23c0bb4f3c1b044398e96b106d67e65baf61811c05",
    "receipt_sha256": "ce80bc7e129c0efcdef1af1cf8fd5e9baf66fd22f9e955ea60df41b7e97e4292"
  },
  {
    "module": "P196.NeutralNineCap.EightBulkEightSevenTail",
    "source_sha256": "41f8ebbde445b07683aa9c8cfbe2b229022adaca47ac8c5b72bfb440a4f1ea79",
    "object_sha256": "6985025c29d3e5405ca2799e6c0342cbb626de0ffe6c5d424aaf367234cb52aa",
    "receipt_sha256": "fbeda875b65b4883ccecf2cf97ded60d7a8df3aafce7916bd01d09baab8f6dbb"
  },
  {
    "module": "P196.NeutralNineCap.EightBulkFiveTail",
    "source_sha256": "a46375b074e99c24e382bac1d8f81d17250fe791878da898ae4d8d3aafc6abd0",
    "object_sha256": "17b96dacf645890239df0af6d0f91dd7bfe3306bc85d5a5ae6516036a2ccd0e1",
    "receipt_sha256": "c462e4e8520d289269babc5ff112730fb48fbef7b227dbc6f94c4b2d2fbd4a47"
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
  "prior_hosted14"
]


def digest(data):
    return hashlib.sha256(data).hexdigest()


def safe_name(name):
    p = PurePosixPath(name)
    assert name and not p.is_absolute() and ".." not in p.parts
    assert "\\" not in name and p.as_posix() == name
    return p


def load_supplement(plan, util, parse):
    pin = plan["hosted15_supplement"]
    raw = Path(pin["path"]).read_bytes()
    assert len(raw) == pin["bytes"] == 15984063
    assert digest(raw) == pin["sha256"] == PACKET_SHA
    assert pin["plan_sha256"] == PLAN_SHA and pin["controller_sha256"] == CONTROLLER_SHA
    assert pin["master_sha256"] == MASTER_SHA
    packet = parse(raw)
    assert packet["schema"] == "p196.native.symbolic.strict_increment.v1"
    assert packet["batch_status"] == "failed" and packet["accepted_input_pairs"] == 251
    assert packet["existing_proof_rebuilds"] == packet["query_executions"] == 0
    names = [x["module"] for x in EXPECTED]
    assert packet["completed_targets"] == names
    assert packet["source_plan_sha256"] == PLAN_SHA and packet["master_receipt_sha256"] == MASTER_SHA
    assert packet["packager_sha256"] == "c16abe6d429c02ef49c18bab1c36175bd93505fea9b3b0f827e1cdb04e2cc0e2"
    assert len(packet["files"]) == 370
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
    assert len(old["modules"]) == 251 and len(plan["modules"]) == 257
    assert list(old["modules"]) == list(plan["modules"])[:251]
    assert all(b == plan["modules"][n] for n, b in old["modules"].items())
    assert list(plan["modules"])[251:] == names
    assert set(names).isdisjoint(plan["targets"]) and set(names).isdisjoint(plan["new_math_targets"])
    manifest = parse(read("output/artifact_files.json"))
    assert len(manifest) == 638
    for name, data in files.items():
        if name.startswith("output/") and name != "output/artifact_files.json":
            assert manifest[name[7:]] == digest(data)
    for b in old["modules"].values():
        for kind in ("source", "object"):
            assert manifest["payload/" + b[kind]] == b[kind + "_sha256"]
    expected_objects = {"payload/" + b["object"] for b in old["modules"].values()}
    expected_objects.update("payload/" + old["targets"][n]["object"] for n in names)
    assert {n for n in manifest if n.startswith("payload/lib/") and n.endswith(".olean")} == expected_objects
    assert len(expected_objects) == 257
    master_raw = read("output/strict-object-verification.json")
    assert digest(master_raw) == MASTER_SHA
    master = parse(master_raw)
    assert master["status"] == "failed"
    assert master["source_plan_sha256"] == PLAN_SHA and master["controller_sha256"] == CONTROLLER_SHA
    assert master["compiler_sha256"] == CS and master["checker_sha256"] == KS
    assert master["utility_sha256"] == US and master["restorer_sha256"] == RS
    assert master["exact_existing_pair_count"] == 251 and master["restored_prefix_count"] == 84
    assert master["native_restored_prefix_count"] == 43
    assert master["native_prefix_validation"] == old["native_accepted_prefix"]
    assert master["native_prefix_increment_sha256s"] == [x["sha256"] for x in old["native_prefix_chain"]]
    assert digest(read("controls/native_prefix_evidence.py")) == old["native_prefix_helper_sha256"] == master["native_prefix_helper_sha256"]
    for prefix, count, validation, helper, evidence in (
        ("width7", 3, "width7_prefix_validation", "width7_supplement.py", "width7-supplement-packet.json"),
        ("audit_completion", 1, "audit_completion_validation", "audit_completion_supplement.py", "audit-completion-packet.json"),
        ("historical_moving", 1, "historical_moving_validation", "historical_moving_supplement.py", "historical-moving-packet.json"),
        ("hosted14", 3, "hosted14_validation", "hosted14_supplement.py", "hosted14-supplement-packet.json")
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
    assert len(master["blocked_targets"]) == 27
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
    assert sum(len(x["endpoints"]) for x in verified) == 10
    assert plan["hosted15_accepted_prefix"] == summaries and packet["verified_modules"] == verified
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
    assert primary["increment"]["sha256"] == PACKET_SHA and primary["resulting_own_pairs"] == 257
    assert primary["accepted_new_modules"] == 6 and primary["accepted_new_endpoints"] == 10
    assert secondary["status"] == "ACTUAL_COMPLETED_PREFIX_VERIFIED_BATCH_FAILED"
    assert secondary["increment"]["sha256"] == PACKET_SHA
    assert secondary["actual_complete_targets"] == 6 and secondary["resulting_pairs_for_this_chain"] == 257
    assert secondary["actual_printed_endpoints"] == 10 and secondary["strict_stage_passes"] == 18
    return pairs, summaries, {"packet": raw, "plan": old_raw, "master": master_raw,
                             "primary_review": reviews["primary"], "secondary_review": reviews["secondary"],
                             "increment_sha256": digest(raw)}



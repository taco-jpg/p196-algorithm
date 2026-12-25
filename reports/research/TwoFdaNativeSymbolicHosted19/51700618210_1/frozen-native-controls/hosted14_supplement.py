"""Data-only restoration of three exact accepted hosted14 pairs.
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
PACKET_SHA = '9482909a6d0df9129d49e813ddef7d956606bfbb1eea58998048da7633c76217'
PLAN_SHA = '1a65f0097d9c4536665576e6fcfc60572bd17fae8e5c1c4782d6b91803246ba2'
CONTROLLER_SHA = '94d733374a3394c382596509a8de56868a059c9109c144ca6c15bba6c67a3dba'
MASTER_SHA = 'f150a161dee53554252f61f02ed8577737f3725dbd710475eb623c11b566e299'
FAILED_MODULE = 'P196.NeutralNineCap.EightBulkElevenTail'
FAILED_SOURCE_SHA = '906221c0aadb780ff4286c9a8ffc2d711b812836903bbde65450a4e50085f0d3'
FAILED_LOG_SHA = '0215e964baf5dad2809c20ba7150015aa6386c6470595cba2886c5046abc23e5'
PRIMARY_REVIEW_SHA = 'e8f99c172d389b0979b9a36ca09ead9a241e77e62ea7896dd9f79b9e2a8122cb'
SECONDARY_REVIEW_SHA = '8cd3259202097309d407ef1132cc47b5b2f065bbb4efc6106e912f4134bea1e6'
EXPECTED = [
  {
    "module": "P196.NeutralNineCap.EightBulkFirstCropFiveMiddle",
    "source_sha256": "d3c6e95f4c6ad53b32e49ca4dac024726ee26881d3223b4f8df45ea18e75979f",
    "object_sha256": "b200f18515b27b8b84187a683fe67c681922fd96fc5a6c03c512fbffe0658b4f",
    "receipt_sha256": "922df586cfd9783d880531c7f67f8add71312f9caa776eeba660fc61709e4f4e"
  },
  {
    "module": "P196.NeutralNineCap.EightBulkFirstCropFivePredecessors",
    "source_sha256": "f6979374398011abd27e349639a1e4d8a87f424141cacc9635235f7530b0890d",
    "object_sha256": "95a03044a6d1d677e1697fb47c997b0650120bde6191eb4f26204b0cc529c1a3",
    "receipt_sha256": "aec88b73629369d3d1ec7e798f99b3c494e5c03b82820949eb7ef1b1a18fc620"
  },
  {
    "module": "P196.NeutralNineCap.EightBulkSixteenTail",
    "source_sha256": "d42a9f13fafc5983e67f081e778c3f5cd289404d706f1d566a2197476c6a0b1b",
    "object_sha256": "77f097ee59956ffffe8774562d8e3e22b61a4734fc7a6ba56974a0cb66307fab",
    "receipt_sha256": "bd415303868f8460217193653a203ed51a113362b21aee3fa43a4cae8e5e48a1"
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
  "prior_hosted13"
]


def digest(data):
    return hashlib.sha256(data).hexdigest()


def safe_name(name):
    p = PurePosixPath(name)
    assert name and not p.is_absolute() and ".." not in p.parts
    assert "\\" not in name and p.as_posix() == name
    return p


def load_supplement(plan, util, parse):
    pin = plan["hosted14_supplement"]
    raw = Path(pin["path"]).read_bytes()
    assert len(raw) == pin["bytes"] == 7379837
    assert digest(raw) == pin["sha256"] == PACKET_SHA
    assert pin["plan_sha256"] == PLAN_SHA and pin["controller_sha256"] == CONTROLLER_SHA
    assert pin["master_sha256"] == MASTER_SHA
    packet = parse(raw)
    assert packet["schema"] == "p196.native.symbolic.strict_increment.v1"
    assert packet["batch_status"] == "failed" and packet["accepted_input_pairs"] == 248
    assert packet["existing_proof_rebuilds"] == packet["query_executions"] == 0
    names = [x["module"] for x in EXPECTED]
    assert packet["completed_targets"] == names
    assert packet["source_plan_sha256"] == PLAN_SHA and packet["master_receipt_sha256"] == MASTER_SHA
    assert packet["packager_sha256"] == "c16abe6d429c02ef49c18bab1c36175bd93505fea9b3b0f827e1cdb04e2cc0e2"
    assert len(packet["files"]) == 321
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
    assert len(old["modules"]) == 248 and len(plan["modules"]) == 251
    assert list(old["modules"]) == list(plan["modules"])[:248]
    assert all(b == plan["modules"][n] for n, b in old["modules"].items())
    assert list(plan["modules"])[248:] == names
    assert set(names).isdisjoint(plan["targets"]) and set(names).isdisjoint(plan["new_math_targets"])
    manifest = parse(read("output/artifact_files.json"))
    assert len(manifest) == 603
    for name, data in files.items():
        if name.startswith("output/") and name != "output/artifact_files.json":
            assert manifest[name[7:]] == digest(data)
    for b in old["modules"].values():
        for kind in ("source", "object"):
            assert manifest["payload/" + b[kind]] == b[kind + "_sha256"]
    expected_objects = {"payload/" + b["object"] for b in old["modules"].values()}
    expected_objects.update("payload/" + old["targets"][n]["object"] for n in names)
    assert {n for n in manifest if n.startswith("payload/lib/") and n.endswith(".olean")} == expected_objects
    assert len(expected_objects) == 251
    master_raw = read("output/strict-object-verification.json")
    assert digest(master_raw) == MASTER_SHA
    master = parse(master_raw)
    assert master["status"] == "failed"
    assert master["source_plan_sha256"] == PLAN_SHA and master["controller_sha256"] == CONTROLLER_SHA
    assert master["compiler_sha256"] == CS and master["checker_sha256"] == KS
    assert master["utility_sha256"] == US and master["restorer_sha256"] == RS
    assert master["exact_existing_pair_count"] == 248 and master["restored_prefix_count"] == 84
    assert master["native_restored_prefix_count"] == 43
    assert master["native_prefix_validation"] == old["native_accepted_prefix"]
    assert master["native_prefix_increment_sha256s"] == [x["sha256"] for x in old["native_prefix_chain"]]
    assert digest(read("controls/native_prefix_evidence.py")) == old["native_prefix_helper_sha256"] == master["native_prefix_helper_sha256"]
    for prefix, count, validation, helper, evidence in (
        ("width7", 3, "width7_prefix_validation", "width7_supplement.py", "width7-supplement-packet.json"),
        ("audit_completion", 1, "audit_completion_validation", "audit_completion_supplement.py", "audit-completion-packet.json"),
        ("historical_moving", 1, "historical_moving_validation", "historical_moving_supplement.py", "historical-moving-packet.json")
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
    assert master["completed_targets"] == old["target_order"][:3] == names
    assert old["target_order"][3] == FAILED_MODULE
    assert master["blocked_targets"] == packet["blocked_targets"] == old["target_order"][4:]
    assert len(master["blocked_targets"]) == 33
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
    assert sum(len(x["endpoints"]) for x in verified) == 8
    assert plan["hosted14_accepted_prefix"] == summaries and packet["verified_modules"] == verified
    failed = parse(read("output/target-3.json"))
    assert failed == master["targets"][FAILED_MODULE] == packet["nonpassed_targets"][FAILED_MODULE]
    assert set(master["targets"]) == set(names + [FAILED_MODULE])
    assert failed["status"] == "failed" and failed["stage"] == "strict_compile"
    assert failed["source_sha256"] == old["targets"][FAILED_MODULE]["source_sha256"] == FAILED_SOURCE_SHA
    assert failed["completed_predecessors"] == names and failed["predecessor_objects"] == previous
    assert failed["build"]["status"] == "failed" and failed["build"]["exit_code"] == 1
    assert failed["build"]["wall_timeout"] is False
    assert parse(read("output/strict-build-3.json")) == failed["build"]
    assert digest(read("output/strict-build-3.log")) == failed["build"]["log_sha256"] == FAILED_LOG_SHA
    assert "payload/" + old["targets"][FAILED_MODULE]["object"] not in manifest
    assert master["actions"] == actions + [failed["build"]]
    reviews = {}
    for label, wanted in (("primary", PRIMARY_REVIEW_SHA), ("secondary", SECONDARY_REVIEW_SHA)):
        rp = pin[label + "_review"]
        data = (Path(__file__).resolve().parent / safe_name(rp["control_path"])).read_bytes()
        assert digest(data) == rp["sha256"] == wanted
        reviews[label] = data
    primary, secondary = parse(reviews["primary"]), parse(reviews["secondary"])
    assert primary["status"] == "PRIMARY_RECEIPT_OBJECT_CONTROL_BINDING_PASS"
    assert primary["increment"]["sha256"] == PACKET_SHA and primary["accepted_result"]["own_resulting_pairs"] == 251
    assert secondary["status"] == "INDEPENDENT_TERMINAL_BINDING_PASS"
    assert secondary["increment"]["sha256"] == PACKET_SHA
    assert secondary["accepted_increment"]["new_input_pairs"] == 3 and secondary["accepted_increment"]["batch_foundation_after"] == 251
    return pairs, summaries, {"packet": raw, "plan": old_raw, "master": master_raw,
                             "primary_review": reviews["primary"], "secondary_review": reviews["secondary"],
                             "increment_sha256": digest(raw)}



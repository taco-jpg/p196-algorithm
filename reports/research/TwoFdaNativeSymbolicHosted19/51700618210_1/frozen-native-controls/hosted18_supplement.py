"""Data-only restoration of six exact accepted hosted18 pairs from a compact subset.
The 75 original records are rehashed here; absent full424 bytes are bound by the
independent full terminal reviews, not represented as rehashed by this helper.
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
PACKET_SHA = '1eba5537b933a295a514280de11f170db603af4b10d729c95805f8eb97e326fa'
FULL_INCREMENT_SHA = '9e67d810fd6af379e92c66175ed312394a35c959c5b997183aab741364a8ff1c'
PLAN_SHA = 'd4608bc3c1b0f33cdfcba64035a38051533272f14ac5aefc1fce21b4c0722d98'
CONTROLLER_SHA = '397ce82dbcb1b226e996eefc91e4dad47dff04666a7d11d3ce471c010b08e9c0'
MASTER_SHA = '675aeb1642bc113c16ce5b93e463d939aee255432bb190b51c119ed99810481b'
FAILED_MODULE = 'P196.NeutralNineCap.EightBulkSeventeenRefinedPredecessors'
FAILED_SOURCE_SHA = '2f0b3372cd5353b483c250f20cb177b56f745a3dee5b0d0107aa0b74efe78f27'
FAILED_LOG_SHA = 'b01a002f07304505595a3ace2d0c8d7abdf49661a0f2f5e33cc0fcf69474f29a'
PRIMARY_REVIEW_SHA = '792e09693be50b604826199c3ca38cb70bf6d0ac8089822e654659803cd4cac7'
SECONDARY_REVIEW_SHA = '924eeb19fa9973231b483a747c907fdd5842186addc7a9883e725a4a039e0306'
EXPECTED = [
  {
    "module": "P196.NeutralNineCap.EightBulkSeventeenElevenBridge",
    "source_sha256": "55f7e02aa48ee745c4c71f8852f59d4edd1c14d0d722576d9f369c3da244fa38",
    "object_sha256": "a4c1803647e82d2b2512450d76f0657a0b71aa68845b66955b1d78fab69bbc7d",
    "receipt_sha256": "4888efa421802ef288822862521dcb49a30174b503560caadc64419f09314c68"
  },
  {
    "module": "P196.NeutralNineCap.EightBulkSeventeenMatchedTail",
    "source_sha256": "8ba1f2d6d2f22bb738419f0c0c4848615652c4cca7ce7848b9728afbe48a9af7",
    "object_sha256": "929831f6f8ace67ae2fdee1aee7af20e2b54a261d830f9e762e8505457ddd381",
    "receipt_sha256": "567f600599b35dad7d10c6804a9e824bb8746994beecbf9f28ce0bdc1ebde9c3"
  },
  {
    "module": "P196.NeutralNineCap.EightBulkMatchedPredecessorCharge",
    "source_sha256": "ad8e6b57086837adb469f065af1038c35134843df2e773d629209fdc3a9fa3da",
    "object_sha256": "938792bd47ec90cfe6f2bfd1b8a370ea90e587d04cd40f03e8a52205e20f96fc",
    "receipt_sha256": "700ccdb5debb9b7cf8559d086de8bc9e21f9dee328c12c8489934f7ff218a8cc"
  },
  {
    "module": "P196.NeutralNineCap.EightBulkMatchedSevenTail",
    "source_sha256": "2a454bf1dc03cf4d0cc73a29b20d8de93e57298941bb09e64c9793ed311c59ca",
    "object_sha256": "46026317cf9d130b89e286a19490563d49ea606fe14cfe1ab367e0c75b25704e",
    "receipt_sha256": "c5d3fec4f2b2e39559126a52c071055feb4b07d55db9d86bf12cd107c761e325"
  },
  {
    "module": "P196.NeutralNineCap.EightBulkRootSeventeen",
    "source_sha256": "e7f256a48164668fa558edccc1f7de983f4292ada631b94f5ef192a94dce1e5d",
    "object_sha256": "d86ef631847331018af6bd9adb4671fd94b62e8e1e726d1d29f8d01212f2b82e",
    "receipt_sha256": "627d2997c2439f8c0134341e2f82835b66522625bec3db86c1b2e1e664c56226"
  },
  {
    "module": "P196.NeutralNineCap.EightBulkSeventeenElevenOptions",
    "source_sha256": "90abc44717f03516c9b659a681ec393ee6150b2abb087f067d321e6ca85e45da",
    "object_sha256": "8d7453feada8cc1da658c5a6e4f102bd676ffebd0f0974d86848c42bdd2ca4c6",
    "receipt_sha256": "99c125cadd29345e0bc26eb9d51c3d3c44602e9f3a563a13b4c2db950a6996f8"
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
  "prior_hosted16",
  "hosted17_accepted_prefix",
  "hosted17_input_reuse_root",
  "hosted17_supplement_helper_sha256",
  "hosted17_supplement",
  "prior_hosted17"
]


def digest(data):
    return hashlib.sha256(data).hexdigest()


def safe_name(name):
    p = PurePosixPath(name)
    assert name and not p.is_absolute() and ".." not in p.parts
    assert "\\" not in name and p.as_posix() == name
    return p


def load_supplement(plan, util, parse):
    pin = plan["hosted18_supplement"]
    raw = Path(pin["path"]).read_bytes()
    assert len(raw) == pin["bytes"] == 969105
    assert digest(raw) == pin["sha256"] == PACKET_SHA
    assert pin["plan_sha256"] == PLAN_SHA and pin["controller_sha256"] == CONTROLLER_SHA
    assert pin["master_sha256"] == MASTER_SHA
    packet = parse(raw)
    assert packet["schema"] == "p196.hosted18.terminal-completed-prefix-portable-subset.v1"
    assert packet["status"] == "EXACT_COMPLETE_PREFIX_EVIDENCE_SUBSET"
    assert packet["selected_records_only"] is True and packet["full_increment_replacement"] is False
    assert packet["batch_status"] == "failed" and packet["accepted_input_pairs"] == 264
    assert packet["full_increment_sha256"] == pin["full_increment_sha256"] == FULL_INCREMENT_SHA
    assert packet["full_increment_bytes"] == pin["full_increment_bytes"] == 131653816
    assert packet["resulting_own_pairs"] == 270 and packet["new_endpoints"] == 13
    assert packet["proof_or_query_execution"] is False
    assert packet["source_commit"] == "8fb0cfb5312ecea2128ecd54d71bb390dd1c848d"
    assert packet["run_id"] == "51694970209" and packet["run_attempt"] == "1"
    assert packet["recovered_report_commit"] == "1f9e9952749b149b896653e2d0d5f0b1066cdb51"
    names = [x["module"] for x in EXPECTED]
    assert packet["completed_targets"] == names
    assert packet["plan_sha256"] == PLAN_SHA and packet["master_sha256"] == MASTER_SHA
    assert packet["controller_sha256"] == CONTROLLER_SHA
    assert packet["source_controls_packet_blob"] == "104b2a04b4728a3b9f724a5b2c222246af3253f2"
    assert packet["source_controls_packet_sha256"] == "603cc8c0c565e869e7795fa321c2e23af31b156321630c6d9b003bf983763f21"
    assert len(packet["files"]) == 75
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
    assert old["restorer_sha256"] == RS
    for key in FOUNDATION_FIELDS:
        assert old[key] == plan[key], key
    assert len(old["modules"]) == 264 and len(plan["modules"]) == 270
    assert list(old["modules"]) == list(plan["modules"])[:264]
    assert all(b == plan["modules"][n] for n, b in old["modules"].items())
    assert list(plan["modules"])[264:] == names
    assert set(names).isdisjoint(plan["targets"]) and set(names).isdisjoint(plan["new_math_targets"])
    manifest = parse(read("output/artifact_files.json"))
    assert len(manifest) == 666
    for name, data in files.items():
        if name.startswith("output/") and name != "output/artifact_files.json":
            assert manifest[name[7:]] == digest(data)
    for b in old["modules"].values():
        for kind in ("source", "object"):
            assert manifest["payload/" + b[kind]] == b[kind + "_sha256"]
    expected_objects = {"payload/" + b["object"] for b in old["modules"].values()}
    expected_objects.update("payload/" + old["targets"][n]["object"] for n in names)
    assert {n for n in manifest if n.startswith("payload/lib/") and n.endswith(".olean")} == expected_objects
    assert len(expected_objects) == 270
    master_raw = read("output/strict-object-verification.json")
    assert digest(master_raw) == MASTER_SHA
    master = parse(master_raw)
    assert master["status"] == "failed"
    assert master["source_plan_sha256"] == PLAN_SHA and master["controller_sha256"] == CONTROLLER_SHA
    assert master["compiler_sha256"] == CS and master["checker_sha256"] == KS
    assert master["utility_sha256"] == US and master["restorer_sha256"] == RS
    assert master["exact_existing_pair_count"] == 264 and master["restored_prefix_count"] == 84
    assert master["native_restored_prefix_count"] == 43
    assert master["native_prefix_validation"] == old["native_accepted_prefix"]
    assert master["native_prefix_increment_sha256s"] == [x["sha256"] for x in old["native_prefix_chain"]]
    assert old["native_prefix_helper_sha256"] == plan["native_prefix_helper_sha256"] == master["native_prefix_helper_sha256"]
    for prefix, count, validation, helper, evidence in (
        ("width7", 3, "width7_prefix_validation", "width7_supplement.py", "width7-supplement-packet.json"),
        ("audit_completion", 1, "audit_completion_validation", "audit_completion_supplement.py", "audit-completion-packet.json"),
        ("historical_moving", 1, "historical_moving_validation", "historical_moving_supplement.py", "historical-moving-packet.json"),
        ("hosted14", 3, "hosted14_validation", "hosted14_supplement.py", "hosted14-supplement-packet.json"),
        ("hosted15", 6, "hosted15_validation", "hosted15_supplement.py", "hosted15-supplement-packet.json"),
        ("hosted16", 1, "hosted16_validation", "hosted16_supplement.py", "hosted16-supplement-packet.json"),
        ("hosted17", 6, "hosted17_validation", "hosted17_supplement.py", "hosted17-supplement-packet.json")
    ):
        assert master[prefix + "_restored_pair_count"] == count
        assert master[validation] == old[prefix + "_accepted_prefix"]
        assert master[prefix + "_supplement_sha256"] == old[prefix + "_supplement"]["sha256"]
        assert master[prefix + "_supplement_helper_sha256"] == old[prefix + "_supplement_helper_sha256"]
        assert plan[prefix + "_supplement_helper_sha256"] == old[prefix + "_supplement_helper_sha256"]
        assert plan[prefix + "_supplement"]["sha256"] == old[prefix + "_supplement"]["sha256"]
    assert master["all_preflight_inputs_verified"] is True
    assert master["existing_modules_recompiled"] is master["existing_modules_replayed"] is False
    assert master["census_or_solver_invocations"] == 0
    for key in ("compiler_sha256", "checker_sha256", "checker_commit", "base_pins_sha256", "base_zip_sha256"):
        assert master[key] == old[key] == plan[key]
    assert master["target_order"] == old["target_order"]
    assert master["completed_targets"] == old["target_order"][:6] == names
    assert old["target_order"][6] == FAILED_MODULE
    assert master["blocked_targets"] == old["target_order"][7:]
    assert len(master["blocked_targets"]) == 14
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
    assert sum(len(x["endpoints"]) for x in verified) == 13
    assert plan["hosted18_accepted_prefix"] == summaries and packet["verified_modules"] == verified
    failed = parse(read("output/target-6.json"))
    assert failed == master["targets"][FAILED_MODULE]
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
    assert primary["increment"]["sha256"] == FULL_INCREMENT_SHA and primary["resulting_own_pairs"] == 270
    assert primary["accepted_new_modules"] == 6 and primary["accepted_new_endpoints"] == 13
    assert primary["portable_subset"]["sha256"] == PACKET_SHA and primary["portable_subset"]["records"] == 75
    assert primary["controls"]["files"] == 285 and len(primary["member_hashes"]) == 424
    assert primary["verified_modules"] == verified and len(primary["input_pairs"]) == 264
    assert primary["checks"]["all285_controls_byte_match_frozen_local_controls_and_packet"] is True
    assert primary["checks"]["all_old_chain_completion_historicalMoving_and_four_hosted_supplement_layers_preserved"] is True
    assert secondary["status"] == "ACTUAL_COMPLETED_PREFIX_VERIFIED_BATCH_FAILED"
    assert secondary["increment"]["sha256"] == FULL_INCREMENT_SHA
    assert secondary["increment"]["members"] == len(secondary["packet_members"]) == 424
    assert len(secondary["manifest_bindings"]) == 666 and len(secondary["inputs"]) == 264
    assert secondary["actual_complete_targets"] == 6 and secondary["resulting_pairs_for_this_chain"] == 270
    assert secondary["actual_printed_endpoints"] == 13 and secondary["strict_stage_passes"] == 18
    for review in (primary, secondary):
        assert review["master_sha256"] == MASTER_SHA
        assert review["blocked_targets"] == old["target_order"][7:]
    return pairs, summaries, {"packet": raw, "plan": old_raw, "master": master_raw,
                             "primary_review": reviews["primary"], "secondary_review": reviews["secondary"],
                             "increment_sha256": digest(raw), "full_increment_sha256": FULL_INCREMENT_SHA}



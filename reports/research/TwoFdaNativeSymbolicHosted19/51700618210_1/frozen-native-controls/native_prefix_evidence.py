"""Validate forty-three accepted targets from eleven immutable native or hosted increments.

No receipt is synthesized and no proof is rebuilt. The complete terminal
increment is source-bound to the exact previously reviewed native controller.
"""
from pathlib import Path, PurePosixPath
import base64
import hashlib
import json
import re
import zlib

EXPECTED_CHAIN = [
    {
        "sha256": "776ae4e18c495b0b8beb7e5ed3ede30a864d5b220c93ac4b8816b8c2f1a840d9",
        "plan_sha256": "0a4d391b6b140563f15dcfaef2fd4ae28102bcdf97b3d660ed2deb6b07b93744",
        "controller_sha256": "354d403f9fce321bb70a4196f6d532b8e11487e9ac229e9ef586fe6d979c3654",
        "accepted_input_pairs": 200,
        "completed_count": 10,
        "failed_module": "P196.NeutralNineCap.EightBulkDoubleNineTail",
        "failed_build_exit_code": 1
    },
    {
        "sha256": "73a24aa8da3feb9e1906249bdde2d398e4fdbf95900b8eac919e95e491b14727",
        "plan_sha256": "bae2fb961f9ecdb48a28a6b0a589f4936dc16943f66f7f41f1627d17af1f7c35",
        "controller_sha256": "90202bf6c562041e21076ddf6afda6cc72288b0e10b734539959e92725db4b79",
        "accepted_input_pairs": 210,
        "completed_count": 1,
        "failed_module": "P196.NeutralNineCap.EightBulkTenPredecessors",
        "failed_build_exit_code": 1
    },
    {
        "sha256": "9f6aa1ae54c21c0adda2d79b79c0b55348c7b49b723ca44f57ba6318211306f7",
        "plan_sha256": "1e907f99a413f955cc26f9980ad9ab1a9683b0ca016dfd3e090537c71ba5eb1a",
        "controller_sha256": "ebe3344f2a510df1383a7cc8063cffebd62c6105b68ee89e8c10179a60407b00",
        "accepted_input_pairs": 211,
        "completed_count": 1,
        "failed_module": "P196.NeutralNineCap.EightBulkCorridorAdvance",
        "failed_build_exit_code": 1
    },
    {
        "sha256": "cdab5458c606344c4d5d90728773440941b04ea1b151c78987d084925ecce45e",
        "plan_sha256": "ebeac2e9607704580a654de1dc79bffd34bff07e903561cf02ed74ec817ac2cb",
        "controller_sha256": "fcb4ef554e33c1c61016880940a06e270f554670b8183ea88799a9273ab94f67",
        "accepted_input_pairs": 212,
        "completed_count": 2,
        "failed_module": "P196.NeutralNineCap.EightBulkCorridorAdvance",
        "failed_build_exit_code": -9
    },
    {
        "sha256": "920ed12bb81e705b4d9216d0ec0af5ed7a73e6c44038cc7d5381bedc27d2298e",
        "plan_sha256": "1110fccb84bb15ba7f18bb8faa05a2863d8993fb60af64550be00541681dd613",
        "controller_sha256": "46ab1c30d010bc718da5177651cb7d04778fdca4e90ce900579c61fa0b4b7d67",
        "accepted_input_pairs": 214,
        "completed_count": 2,
        "failed_module": "P196.NeutralNineCap.EightBulkFourteenTail",
        "failed_build_exit_code": 1
    },
    {
        "sha256": "e58d3579d3195144e1123c3d3262180b19a0b0259f5ecb6ea6feeda3ce7bb6d9",
        "plan_sha256": "91762ec85164da3527a534110b4c22cde341d83be83e4b75fe9784990690190c",
        "controller_sha256": "b889891110c2cb64d9a7805a84bbc1f77f7eecc10faa5718539c09f1dfee8b4f",
        "accepted_input_pairs": 219,
        "completed_count": 6,
        "failed_module": "P196.NeutralNineCap.EightBulkTenPhaseTwo",
        "failed_build_exit_code": -9
    },
    {
        "sha256": "26f5883b58adb380fc18a1d08a453fc5486b01093baf14f959e3b05986102a9a",
        "plan_sha256": "2a51bf8c4a2ff41f588ee51d0b1edd4ad2d5044517d50f6f9c36780ae69c961f",
        "controller_sha256": "4ae72b95df2bd71e9b5a16d307dd4aa9a43f33555034f11339caca868957486b",
        "accepted_input_pairs": 225,
        "completed_count": 4,
        "failed_module": "P196.NeutralNineCap.EightBulkSixteenPredecessors",
        "failed_build_exit_code": 1
    },
    {
        "sha256": "83dcf842239c34879c7059ec3a2ebcdd178ed1e9fb1dcf2bbf49b3f9b20f904a",
        "plan_sha256": "7594d73b2a083e1f5f0035da90ffd84fbf37fde258f41eb0356fd414c3211b2f",
        "controller_sha256": "7736ed052c564af336d6eab778850f015edd7633f3b5e0c2eb8b5480153b9a99",
        "accepted_input_pairs": 229,
        "completed_count": 1,
        "failed_module": "P196.NeutralNineCap.EightBulkThirteenClosing",
        "failed_build_exit_code": 1
    },
    {
        "sha256": "b2fef788e8e0b510bd7079a98fe714651fb9d8cb08b517bb72b74c96004e0ea7",
        "plan_sha256": "0761b55027597b2cbcb8a5cf23ec2dc5f289bcce384055a2ace0b51ae1dee221",
        "controller_sha256": "0dc317686e933801f16aa2712bc7b0caabcd6cd9dedf1aea54946615073c2fe5",
        "accepted_input_pairs": 230,
        "completed_count": 4,
        "failed_module": "P196.NeutralNineCap.EightBulkElevenPredecessorArithmetic",
        "failed_build_exit_code": 1
    },
    {
        "sha256": "815392c18caefc228e41be3fb05870e0f708c62ecee8625a37b173be4e847141",
        "plan_sha256": "ca894028011194427a75fbd435fdc503868448e4abc8f7ddb2879cb32d852e02",
        "controller_sha256": "da953ffd3e840a2ebb502fa344c54f0600d5622ce71e2601a5f47257ea218523",
        "accepted_input_pairs": 234,
        "completed_count": 3,
        "failed_module": "P196.NeutralNineCap.EightBulkElevenPredecessors",
        "failed_build_exit_code": 1
    },
    {
        "sha256": "ebd75c6ce9c6eafa2675c3a6f9b518cb04835234a08cec524f4c0d040e31ed77",
        "plan_sha256": "313ed485d14f50d18fec9f519433d04b9a0e0887ec0d3c4c634e9f33ea612ab6",
        "controller_sha256": "6d9c10883ba8d00eb3ce194bc0aec37d030887efb6ec3846644c8bf957c2e3e4",
        "accepted_input_pairs": 238,
        "completed_count": 9,
        "failed_module": "P196.NeutralNineCap.EightBulkSixteenTail",
        "failed_build_exit_code": 1
    }
]


CS = "92c3d35b5bfaa5e0fea413a775d504cf46cd95e1345df61c2274f76779e7e023"
KS = "4265f596843b1f2e9cce8bcd0a3d2015f1f6dbe4ef578b40fc6489317e2eabf9"
US = "3207a1388235d7cb4f44a6e573226b261992a640b61e5eb9d2bf7cadae0940a9"
RS = "60929e776bf4c9fdeee5d9b717090407bd20091d002f7a7fa754af668d9b21e9"

def digest(data):
    return hashlib.sha256(data).hexdigest()


def load_layer(path, plan, util, parse, item, earlier):
    raw = path.read_bytes()
    assert digest(raw) == item["sha256"]
    packet = parse(raw)
    assert packet["schema"] == "p196.native.symbolic.strict_increment.v1"
    assert packet["batch_status"] == "failed" and packet["query_executions"] == 0
    assert packet["accepted_input_pairs"] == item["accepted_input_pairs"]
    assert packet["existing_proof_rebuilds"] == 0
    files = {}
    for name, entry in packet["files"].items():
        p = PurePosixPath(name)
        assert name and not p.is_absolute() and ".." not in p.parts
        assert p.as_posix() == name and "\\" not in name
        assert entry["encoding"] == "zlib-base64"
        body = zlib.decompress(base64.b64decode(entry["body"], validate=True))
        assert len(body) == entry["bytes"] and digest(body) == entry["sha256"]
        files[name] = body
    def read(name):
        return files[name]
    old_raw = read("output/native_plan.json")
    assert digest(old_raw) == item["plan_sha256"] == packet["source_plan_sha256"]
    assert read("controls/native_plan.json") == old_raw
    old = parse(old_raw)
    assert digest(read("controls/native_gate.py")) == item["controller_sha256"] == old["controller_sha256"]
    assert digest(read("controls/utility.py")) == US == old["utility_sha256"]
    assert digest(read("controls/restore84.py")) == RS == old["restorer_sha256"]
    manifest = parse(read("output/artifact_files.json"))
    for name, body in files.items():
        if name.startswith("output/") and name != "output/artifact_files.json":
            assert manifest[name[len("output/"):]] == digest(body)
    master_raw = read("output/strict-object-verification.json")
    assert digest(master_raw) == packet["master_receipt_sha256"]
    master = parse(master_raw)
    assert master["status"] == "failed" and master["source_plan_sha256"] == item["plan_sha256"]
    assert master["controller_sha256"] == item["controller_sha256"]
    assert master["compiler_sha256"] == CS and master["checker_sha256"] == KS
    assert master["utility_sha256"] == US and master["restorer_sha256"] == RS
    assert master["exact_existing_pair_count"] == item["accepted_input_pairs"]
    assert master["restored_prefix_count"] == 84
    assert master.get("native_restored_prefix_count", 0) == len(earlier)
    assert master.get("native_prefix_validation", []) == earlier
    if item["accepted_input_pairs"] in (219, 225, 229, 230, 234, 238):
        assert old["width7_supplement"] == plan["width7_supplement"]
        assert old["width7_accepted_prefix"] == plan["width7_accepted_prefix"]
        assert len(old["width7_accepted_prefix"]) == 3
        assert master["width7_restored_pair_count"] == 3
        assert master["width7_prefix_validation"] == old["width7_accepted_prefix"]
        assert master["width7_supplement_sha256"] == old["width7_supplement"]["sha256"]
        assert old["width7_supplement_helper_sha256"] == plan["width7_supplement_helper_sha256"]
        assert master["width7_supplement_helper_sha256"] == old["width7_supplement_helper_sha256"]
        assert digest(read("controls/width7_supplement.py")) == old["width7_supplement_helper_sha256"]
        assert digest(read("output/evidence/width7-supplement-packet.json")) == old["width7_supplement"]["sha256"]
        assert digest(read("output/evidence/width7-supplement-plan.json")) == old["width7_supplement"]["plan_sha256"]
        assert digest(read("output/evidence/width7-supplement-master.json")) == old["width7_supplement"]["master_sha256"]
    else:
        assert "width7_supplement" not in old
        assert master.get("width7_restored_pair_count", 0) == 0
    if item["accepted_input_pairs"] == 238:
        # This historical layer consumed the separately completed native11 pair.
        # The caller validates that supplement before loading this chain.
        assert old["audit_completion_supplement"] == plan["audit_completion_supplement"]
        assert old["audit_completion_accepted_prefix"] == plan["audit_completion_accepted_prefix"]
        assert len(old["audit_completion_accepted_prefix"]) == 1
        assert master["audit_completion_restored_pair_count"] == 1
        assert master["audit_completion_validation"] == old["audit_completion_accepted_prefix"]
        assert master["audit_completion_supplement_sha256"] == old["audit_completion_supplement"]["sha256"]
        historical_helper = "66eb1aa2f32a5fbbd9d99c39e36714a3f9a5678d89f402549700eee46bc8ea38"
        assert old["audit_completion_supplement_helper_sha256"] == historical_helper
        assert master["audit_completion_supplement_helper_sha256"] == historical_helper
        assert digest(read("controls/audit_completion_supplement.py")) == historical_helper
        assert digest(read("output/evidence/audit-completion-packet.json")) == old["audit_completion_supplement"]["sha256"]
        assert digest(read("output/evidence/audit-completion-original_master.json")) == "43a593634bdb0711fb279a47e1d12f276e813a850f30be01cf46213fdff9f938"
        assert digest(read("output/evidence/audit-completion-original_plan.json")) == "f94287a78a9d100a1c9997c8b72149a5a34e6cf47b73ef2eaa36d9ca2995710c"
        assert digest(read("output/evidence/audit-completion-completion.json")) == "d49388a60b83b05bc891701f07940b996786281eca6e58e8e962d91dc1bcc9e1"
    else:
        assert "audit_completion_supplement" not in old
        assert master.get("audit_completion_restored_pair_count", 0) == 0
    assert packet["accepted_input_artifact"] == old["artifact"] == plan["artifact"]
    if earlier:
        if "native_prefix_increment" in old:
            assert len(earlier) == 10
            assert old["native_prefix_increment"]["sha256"] == EXPECTED_CHAIN[0]["sha256"]
        else:
            previous_layers = EXPECTED_CHAIN[:EXPECTED_CHAIN.index({key: item[key] for key in EXPECTED_CHAIN[0]})]
            assert [x["sha256"] for x in old["native_prefix_chain"]] == [x["sha256"] for x in previous_layers]
        assert digest(read("controls/native_prefix_evidence.py")) == old["native_prefix_helper_sha256"]
        assert master["native_prefix_helper_sha256"] == old["native_prefix_helper_sha256"]
    assert master["all_preflight_inputs_verified"] is True
    assert master["existing_modules_recompiled"] is False
    assert master["existing_modules_replayed"] is False
    assert master["census_or_solver_invocations"] == 0
    for key in ("compiler_sha256", "checker_sha256", "checker_commit",
                "base_pins_sha256", "base_zip_sha256"):
        assert master[key] == old[key] == plan[key]
    assert master["target_order"] == old["target_order"]
    completed = master["completed_targets"]
    count = item["completed_count"]
    assert len(completed) == count and completed == old["target_order"][:count]
    assert packet["completed_targets"] == completed
    assert [x["module"] for x in packet["verified_modules"]] == completed
    assert master["blocked_targets"] == old["target_order"][count + 1:]
    assert old["target_order"][count] == item["failed_module"]
    failed = master["targets"][item["failed_module"]]
    assert failed["status"] == "failed" and failed["build"]["exit_code"] == item["failed_build_exit_code"]
    assert len(old["modules"]) == item["accepted_input_pairs"]
    assert list(old["modules"]) == list(plan["modules"])[:item["accepted_input_pairs"]]
    for name, binding in old["modules"].items():
        assert binding == plan["modules"][name]
    required = plan["native_accepted_prefix"][len(earlier):len(earlier) + count]
    assert len(required) == count and [x["module"] for x in required] == completed
    previous, recovered, summaries = {}, {}, []
    for index, name in enumerate(completed):
        binding = old["targets"][name]
        current = plan["modules"][name]
        target_raw = read("output/target-" + str(index) + ".json")
        target = parse(target_raw)
        assert target == master["targets"][name]
        assert target["module"] == name and target["status"] == "passed"
        assert target["stage"] == "complete" and target["endpoints"] == binding["endpoints"]
        assert target["completed_predecessors"] == completed[:index]
        assert target["predecessor_objects"] == previous
        for flag in ("source_unchanged", "object_unchanged", "object_unchanged_after_replay",
                     "strict_object_and_replayed_object_identical"):
            assert target[flag] is True
        for key in ("source", "object", "source_sha256", "imports", "endpoints"):
            assert current[key] == binding[key]
        assert current["object_sha256"] == target["object_sha256"]
        assert target["source_sha256"] == binding["source_sha256"]
        source = read("output/payload/" + binding["source"])
        obj = read("output/payload/" + binding["object"])
        assert digest(source) == current["source_sha256"]
        assert digest(obj) == current["object_sha256"]
        assert re.findall(r"^\s*import\s+([A-Za-z0-9_.]+)\s*$", source.decode(), re.M) == current["imports"]
        assert target["source"].endswith("/" + binding["source"])
        assert target["object"].endswith("/" + binding["object"])
        assert target["build"]["command"] == [old["compiler_path"], "-j1", "-DwarningAsError=true",
                                                 "-o", target["object"], target["source"]]
        assert target["replay"]["command"] == [old["checker_path"], name]
        audit_command = target["endpoint_audit"]["command"]
        assert audit_command[:3] == [old["compiler_path"], "-j1", "-DwarningAsError=true"]
        assert len(audit_command) == 4 and PurePosixPath(audit_command[3]).name == "AuditTarget" + str(index) + ".lean"
        for key, prefix in (("build", "strict-build-"), ("replay", "official-same-object-replay-"),
                            ("endpoint_audit", "audit-imported-endpoints-")):
            action = target[key]
            stem = prefix + str(index)
            assert action["name"] == stem and action["status"] == "passed" and action["exit_code"] == 0
            assert action["wall_timeout"] is False
            assert action["cpu_limit_seconds"] == 1200 and action["wall_limit_seconds"] == 1210
            assert action["address_space_limit_bytes"] == 8 * 1024**3
            assert action["LEAN_NUM_THREADS"] == "1" and len(action["cpu_affinity"]) == 1
            assert parse(read("output/" + stem + ".json")) == action
            log = read("output/" + stem + ".log")
            assert digest(log) == action["log_sha256"]
            if key != "replay":
                assert util.audit_axioms(log.decode(), binding["endpoints"]) == target["axioms"] == target["build_axioms"]
        audit = ("import " + name + "\n" +
                 "".join("#print axioms " + e + "\n" for e in binding["endpoints"])).encode()
        assert read("output/AuditTarget" + str(index) + ".lean") == audit
        assert digest(audit) == target["audit_source_sha256"]
        expected = {"module": name, "source_sha256": current["source_sha256"],
                    "object_sha256": current["object_sha256"], "receipt_sha256": digest(target_raw)}
        assert required[index] == expected
        summaries.append(expected)
        recovered[name] = {"source": source, "object": obj}
        previous[name] = target["object_sha256"]
    return recovered, summaries, {"master": master_raw, "plan": old_raw,
                                  "increment_sha256": digest(raw)}


def load_completed_prefixes(plan, util, parse):
    assert len(plan["native_prefix_chain"]) == len(EXPECTED_CHAIN) == 11
    assert len(plan["native_accepted_prefix"]) == 43
    recovered, summaries, evidence = {}, [], []
    for layer_index, (item, expected) in enumerate(zip(plan["native_prefix_chain"], EXPECTED_CHAIN)):
        assert all(item[key] == value for key, value in expected.items())
        assert item["accepted_input_pairs"] == 200 + len(summaries) + (3 if layer_index >= 5 else 0) + (1 if layer_index >= 10 else 0)
        pairs, accepted, original = load_layer(Path(item["path"]), plan, util, parse, item, summaries)
        assert set(recovered).isdisjoint(pairs)
        recovered.update(pairs)
        summaries.extend(accepted)
        evidence.append(original)
    assert summaries == plan["native_accepted_prefix"] and len(recovered) == 43
    return recovered, summaries, evidence

"""Restore exactly three accepted width-seven import pairs from pinned evidence.
No compiler, checker, normalizer or query is invoked by this helper.
"""
from pathlib import Path
import base64
import hashlib
import re
import zlib

PACKET_SHA = "b61f9a2a0a19cd84f2330cf34ddba3d48104c6188f879bc82f222927b5f106c2"
PLAN_SHA = "396deb1bb335cf0339f0a2ab596469b6d4ca7c8d515c53af9b4d35b8bf531d4a"
MASTER_SHA = "8edd59f30a5f5ec8133fad97d3346a013988b25e0f59f7c70889bd67b6ee54ed"
MANIFEST_SHA = "a10d24b43d1426421ba82a5404cde12d5b01a804717a34496215e914a7abcfc4"
CONTROLLER_SHA = "17e983891f504e3f81a6edd17a0dd52d1f98a751beb85be5cd85f4d3ec21f80c"
US = "3207a1388235d7cb4f44a6e573226b261992a640b61e5eb9d2bf7cadae0940a9"
EXPECTED = {
    "P196.NeutralNineCap.EightBulkOpeningSecondNineArithmetic": (
        "103d525eca17cd2e3a709d73b925f247fea9baa269db00f7ca1443bbbe9a0da1",
        "bb6a2d7faf0b76467ad46505be6950e5e5aef8c64b1fa95dcdb2c7684eea754b",
        "685b50aeec635bf6ae97a860a871e86c854717aabf168f2e0dbf9886804a2feb"),
    "P196.NeutralNineCap.EightBulkOpeningSecondNine": (
        "6fd6db473943df3c9eb6e0a4049d58fb9e467c560f5c7bb3291a748fceec116a",
        "a40832e99b0dcfba997929c7874ce36ac88e23378ecc5eefdeaca0a862f43842",
        "da4e57e3be74c22544d170326e08f72664966a63b8eb54cc5e5e928284700e89"),
    "P196.NeutralNineCap.EightBulkWidthSevenDomain": (
        "22d77750f09ec312626d81a5fc0b8625b4cd4c894d11ff956aa2ce8427926cd3",
        "f748ed5642e16f7264f5b432c2baaeb79a7e0e382e91b4aee810068650cdd4dd",
        "2b1f71ffee5e7c11055216d52dfe8b81f03280aca9c6d429e43c33931d2b5d76")
}
DOMAIN = "P196.NeutralNineCap.EightBulkWidthSevenDomain"


def digest(body):
    return hashlib.sha256(body).hexdigest()


def checked_text(entry, expected):
    body = entry["body"].encode("utf-8")
    assert digest(body) == entry["sha256"] == expected
    return body


def load_supplement(plan, util, parse):
    pin = plan["width7_supplement"]
    raw = Path(pin["path"]).read_bytes()
    assert digest(raw) == pin["sha256"] == PACKET_SHA
    packet = parse(raw)
    assert packet["schema"] == "p196.native_width7_domain_exact_increment.v1"
    assert packet["status"] == "STRICT_DOMAIN_PASS_TWO_EXISTING_OBJECTS_RESTORED"
    assert packet["existing_modules_recompiled"] is False and packet["queries"] == 0
    old_raw = checked_text(packet["plan"], PLAN_SHA)
    master_raw = checked_text(packet["master"], MASTER_SHA)
    manifest_raw = checked_text(packet["artifact_manifest"], MANIFEST_SHA)
    old, master, manifest = map(parse, (old_raw, master_raw, manifest_raw))
    assert old["controller_sha256"] == master["controller_sha256"] == CONTROLLER_SHA
    assert old["utility_sha256"] == master["utility_sha256"] == US
    assert master["status"] == "passed" and master["domain_proved"] is True
    assert master["completed_targets"] == old["target_order"] == [DOMAIN]
    assert master["source_plan_sha256"] == PLAN_SHA
    assert master["exact_existing_pair_count"] == len(old["modules"]) == 201
    assert master["restored_prefix_count"] == 83 and master["second_nine_closure_count"] == 103
    for flag in ("all_preflight_inputs_verified", "all_input_bytes_unchanged",
                 "strict_objects_and_replayed_objects_identical"):
        assert master[flag] is True
    for flag in ("existing_modules_recompiled", "existing_modules_replayed"):
        assert master[flag] is False
    assert master["census_or_solver_invocations"] == 0
    for key in ("compiler_sha256", "checker_sha256", "checker_commit"):
        assert master[key] == old[key] == plan[key]
    for key in ("base_pins_sha256", "base_zip_sha256"):
        assert old[key] == plan[key]
    assert manifest["strict-object-verification.json"] == MASTER_SHA
    assert manifest["native_plan.json"] == PLAN_SHA
    for name, binding in old["modules"].items():
        current = plan["modules"][name]
        for key in ("source", "object", "source_sha256", "object_sha256", "imports"):
            assert current[key] == binding[key]
        for key in ("source", "object"):
            assert manifest["payload/" + binding[key]] == binding[key + "_sha256"]
    extra = list(EXPECTED)[:2]
    assert old["extra_modules"] == extra
    closure = set()
    def visit(name):
        if name in closure:
            return
        closure.add(name)
        for dep in old["modules"][name]["imports"]:
            if dep.startswith("P196."):
                visit(dep)
    for name in extra:
        visit(name)
    rows = old["second_nine_transitive_closure"]
    assert len(rows) == len(closure) == 103
    assert {row["module"] for row in rows} == closure
    for row in rows:
        binding = plan["modules"][row["module"]]
        for key in ("source_sha256", "object_sha256", "imports"):
            assert row[key] == binding[key]
    records = packet["source_records"]
    assert [record["module"] for record in records] == list(EXPECTED)
    recovered, summaries = {}, []
    for record in records:
        name = record["module"]
        binding = plan["modules"][name]
        source_sha, object_sha, receipt_sha = EXPECTED[name]
        entries = record["files"]
        assert set(entries) == {"source.lean", "object.olean", "receipt.json",
                                "build.log", "replay.log", "audit.log"}
        files = {}
        for label, entry in entries.items():
            if entry["encoding"] == "utf-8":
                body = entry["body"].encode("utf-8")
            else:
                assert label == "object.olean" and entry["encoding"] == "zlib-base64"
                body = zlib.decompress(base64.b64decode(entry["body"], validate=True))
            assert len(body) == entry["bytes"] and digest(body) == entry["sha256"]
            files[label] = body
        assert digest(files["source.lean"]) == source_sha == binding["source_sha256"]
        assert digest(files["object.olean"]) == object_sha == binding["object_sha256"]
        assert digest(files["receipt.json"]) == receipt_sha
        assert re.findall(r"^\s*import\s+([A-Za-z0-9_.]+)\s*$",
                          files["source.lean"].decode(), re.M) == binding["imports"]
        target = parse(files["receipt.json"])
        assert target["module"] == name and target["status"] == "passed" and target["stage"] == "complete"
        assert target["source_sha256"] == source_sha and target["object_sha256"] == object_sha
        assert target["endpoints"] == binding["endpoints"]
        for flag in ("source_unchanged", "object_unchanged", "object_unchanged_after_replay",
                     "strict_object_and_replayed_object_identical"):
            assert target[flag] is True
        assert target["source"].endswith("/" + binding["source"])
        assert target["object"].endswith("/" + binding["object"])
        assert target["build"]["command"][-3:] == ["-o", target["object"], target["source"]]
        assert target["build"]["command"][1:3] == ["-j1", "-DwarningAsError=true"]
        assert target["replay"]["command"][1:] == [name]
        assert target["endpoint_audit"]["command"][1:3] == ["-j1", "-DwarningAsError=true"]
        for key, label in (("build", "build.log"), ("replay", "replay.log"),
                           ("endpoint_audit", "audit.log")):
            action = target[key]
            assert action["status"] == "passed" and action["exit_code"] == 0
            assert action["wall_timeout"] is False
            assert action["cpu_limit_seconds"] == 1200 and action["wall_limit_seconds"] == 1210
            assert action["address_space_limit_bytes"] == 8 * 1024**3
            assert action["LEAN_NUM_THREADS"] == "1" and len(action["cpu_affinity"]) == 1
            assert digest(files[label]) == action["log_sha256"]
            if key != "replay":
                assert util.audit_axioms(files[label].decode(), binding["endpoints"]) == target["axioms"] == target["build_axioms"]
        audit = ("import " + name + "\n" +
                 "".join("#print axioms " + e + "\n" for e in binding["endpoints"])).encode()
        assert digest(audit) == target["audit_source_sha256"]
        if name == DOMAIN:
            assert record["role"] == "NEW_STRICT_DOMAIN"
            assert target == master["targets"][DOMAIN]
            assert target["completed_predecessors"] == [] and target["predecessor_objects"] == {}
            assert manifest["target-0.json"] == receipt_sha
            for key in ("source", "object", "source_sha256", "imports", "endpoints"):
                assert binding[key] == old["targets"][DOMAIN][key]
            for key in ("source", "object"):
                assert manifest["payload/" + binding[key]] == binding[key + "_sha256"]
        else:
            assert record["role"] == "EXISTING_STRICT_OBJECT_RESTORATION_ONLY"
            preserved = [r for r in master["supplemental_original_receipts"] if r["module"] == name]
            assert len(preserved) == 1
            row = preserved[0]
            assert row["original_receipt_sha256"] == receipt_sha
            assert row["source_sha256"] == source_sha and row["object_sha256"] == object_sha
            assert row["original_receipt_unchanged"] is True and row["original_predecessor_map_unchanged"] is True
            for dep, object_hash in target["predecessor_objects"].items():
                if dep in closure:
                    assert plan["modules"][dep]["object_sha256"] == object_hash
        recovered[name] = {"source": files["source.lean"], "object": files["object.olean"]}
        summaries.append({"module": name, "source_sha256": source_sha,
                          "object_sha256": object_sha, "receipt_sha256": receipt_sha})
    assert summaries == plan["width7_accepted_prefix"]
    return recovered, summaries, {"master": master_raw, "plan": old_raw,
                                  "increment_sha256": digest(raw), "packet": raw}

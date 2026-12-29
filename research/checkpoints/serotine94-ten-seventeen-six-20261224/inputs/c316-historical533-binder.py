#!/usr/bin/env python3
"""Preparation-only binder for three published historical533 source/object pairs.
Consumes already cached bytes. It has no network, compiler, checker, ref, or
original-console action. Actual selection requires a separately reviewed controller.
"""
import hashlib
import json
import re

if not __debug__:
    raise RuntimeError("historical533 requires Python assertions enabled")

METADATA_PIN = {
    "blob": "3910af2b0a30db634a2697cdd5c5e1cac2ca70ab",
    "bytes": 187668,
    "sha256": "6fa55a6a85a8ff9858206bb47b079613d35fa7f4a84edfe158ce0b1e48fc64cc",
}
ORIGINAL_COMMIT = "fbc4b6d875d96a2d10d086f0b9cb5f000de7ff0c"
ORIGINAL_TREE = "91b3519ebd902cbaf5a834e6beb696d7815c9d0d"
MODULES = (
    "P196.Direct196Nongrowth.Earlier100SecondColumn",
    "P196.Direct196Nongrowth.Earlier100Actual196",
    "P196.Direct196Nongrowth.Earlier100AgePruning",
)
ALLOWED_AXIOMS = {"propext", "Classical.choice", "Quot.sound"}
MAX_OBJECT_BYTES = 4 * 1024**2
MAX_SOURCE_BYTES = 64 * 1024

def digest(body):
    return hashlib.sha256(body).hexdigest()

def git_blob(body):
    return hashlib.sha1(b"blob "+str(len(body)).encode()+b"\0"+body).hexdigest()

def git_identity(pin):
    values=[pin[k] for k in ("blob","git_blob_sha1_computed","computed_git_blob") if k in pin]
    assert values and len(set(values))==1
    assert re.fullmatch(r"[0-9a-f]{40}",values[0])
    return values[0]

def check_pin(body,pin):
    assert type(pin["bytes"]) is int and pin["bytes"]>=0
    assert re.fullmatch(r"[0-9a-f]{64}",pin["sha256"])
    assert len(body)==pin["bytes"] and digest(body)==pin["sha256"]
    assert git_blob(body)==git_identity(pin)
    return body

def unique_json(body):
    def build(pairs):
        result={}
        for key,value in pairs:
            assert key not in result
            result[key]=value
        return result
    return json.loads(body.decode("utf-8"),object_pairs_hook=build)

def relative_member(module,kind):
    assert type(module) is str and re.fullmatch(r"P196(?:\.[A-Za-z_][A-Za-z0-9_]*)+",module)
    assert kind in ("source","object")
    return ("sources/" if kind=="source" else "lib/")+module.replace(".","/")+(".lean" if kind=="source" else ".olean")


def validate_historical533_metadata(plan, metadata_bytes):
    assert type(metadata_bytes) is bytes
    check_pin(metadata_bytes, METADATA_PIN)
    metadata = unique_json(metadata_bytes)
    assert metadata["historical_commit"] == ORIGINAL_COMMIT
    assert metadata["historical_tree"] == ORIGINAL_TREE
    assert metadata["all_checks_pass"] is True
    assert metadata["status"] == "FULL_ORDINARY_SOURCE_AUDIT_STAGE_BINDINGS_NO_NEW_NATIVE_EXECUTION"
    assert plan["schema"] == "P196_C315_HISTORICAL533_CACHED_ORIGINAL_PLAN_V1"
    assert plan["original_commit"] == ORIGINAL_COMMIT
    assert plan["original_tree"] == ORIGINAL_TREE
    assert {k: plan["metadata"][k] for k in METADATA_PIN} == METADATA_PIN
    assert tuple(r["module"] for r in metadata["records"]) == MODULES
    assert tuple(r["module"] for r in plan["modules"]) == MODULES
    ordinary = {}
    for item in metadata["complete_ordinary_inputs"]:
        pin = item["pin"]
        blob = git_identity(pin)
        assert blob not in ordinary
        assert type(item["complete_text"]) is str
        content = item["complete_text"].encode("utf-8")
        check_pin(content, pin)
        ordinary[blob] = content
    assert len(ordinary) == 24
    files = {}
    for row in metadata["metadata_directories"]["source_object_directory"]:
        assert row["path"] not in files
        assert row["type"] == "file"
        files[row["path"]] = row
    assert len(files) == 6
    def exact_ordinary(pin):
        content = ordinary[git_identity(pin)]
        return check_pin(content, pin)
    summaries = []
    sources = {}
    expected_boundary = {
        "P196.Foundations.LychrelDigitSums",
        "P196.Drafts.ResearchMainExistenceAttempt.PrefixObstruction",
    }
    assert set(plan["external_required_originals"]) == expected_boundary
    seen = set(expected_boundary)
    for planned, old in zip(plan["modules"], metadata["records"]):
        module = old["module"]
        assert planned["frozen_historical_record"] == old
        assert old["classification"] == "EXISTING_HISTORICAL_ORIGINAL_NATIVE_STAGE_PASS_SOURCE_OBJECT_AUDIT_JOIN"
        assert old["current284_admission_claim"] is False
        assert old["restoration_descriptor_selected"] is False
        assert old["proof_reexecution"] is False
        assert set(old["direct_imports"]) <= seen
        assert planned["imports"] == old["direct_imports"]
        for kind, maximum in (("source", MAX_SOURCE_BYTES), ("object", MAX_OBJECT_BYTES)):
            pin = old[kind]
            assert type(pin["bytes"]) is int and 0 < pin["bytes"] <= maximum
            row = files[pin["path"]]
            assert row["sha"] == git_identity(pin)
            assert row["size"] == pin["bytes"]
            assert row["git_url"] == "https://api.github.com/repos/taco-jpg/p196-algorithm/git/blobs/" + git_identity(pin)
            expected_url = "https://raw.githubusercontent.com/taco-jpg/p196-algorithm/" + ORIGINAL_COMMIT + "/" + pin["path"]
            assert row["download_url"] == expected_url
            assert planned[kind]["original_pin"] == pin
            assert planned[kind]["destination"] == relative_member(module, kind)
            if kind == "source":
                assert planned[kind]["transport"] == "EMBEDDED_AUTHENTICATED_ORDINARY_SOURCE"
                source = exact_ordinary(pin)
                sources[module] = source
            else:
                assert planned[kind]["transport"] == "CACHED_IMMUTABLE_PUBLISHED_ORIGINAL_OBJECT"
                assert planned[kind]["immutable_download_url"] == expected_url
        assert tuple(stage["kind"] for stage in old["stages"]) == ("compile", "replay", "audit")
        suffix = module.replace(".", "/")
        for stage in old["stages"]:
            receipt = unique_json(exact_ordinary(stage["receipt"]))
            assert receipt == stage["metadata"]
            assert type(receipt["returncode"]) is int and receipt["returncode"] == 0
            assert receipt["source_sha256"] == old["source"]["sha256"]
            assert receipt["object_sha256"] == old["object"]["sha256"]
            assert receipt["address_space_limit_bytes"] == 8589934592
            assert receipt["cpu_limit_seconds"] == 180
            assert receipt["wall_limit_seconds"] == 210
            assert type(receipt["wall_seconds"]) in (int, float)
            assert 0 <= receipt["wall_seconds"] <= receipt["wall_limit_seconds"]
            argv = receipt["argv"]
            assert type(argv) is list and all(type(x) is str for x in argv)
            log = exact_ordinary(stage["log"]).decode("utf-8")
            if stage["kind"] == "compile":
                assert argv == ["/tmp/lean-4.19.0-linux/bin/lean", "--profile", "-j1", "-s65536", "-o", suffix + ".olean", suffix + ".lean"]
            elif stage["kind"] == "replay":
                assert argv == ["/tmp/check528/checker_git/.lake/build/bin/lean4checker", "-v", module]
                assert log == "replaying " + module + "\n"
            else:
                expected_audit = module.split(".")[-1] + "Audit.lean"
                assert argv == ["/tmp/lean-4.19.0-linux/bin/lean", "-j1", "-s65536", expected_audit]
                audit = exact_ordinary(old["audit"]).decode("utf-8")
                assert re.findall(r"(?m)^import\s+(\S+)\s*$", audit) == [module]
                queries = re.findall(r"(?m)^#print\s+axioms\s+([A-Za-z0-9_.']+)\s*$", audit)
                if any("." not in query for query in queries):
                    assert re.search(r"(?m)^open\s+" + re.escape(module) + r"(?:\s|$)", audit)
                    queries = [query if "." in query else module + "." + query for query in queries]
                assert queries == old["qualified_queries"]
                found = list(re.finditer(r"'([^']+)' depends on axioms: \[([^\]]*)\]", log))
                assert [m.group(1) for m in found] == queries
                observed = [[x.strip() for x in m.group(2).split(",") if x.strip()] for m in found]
                assert observed == old["observed_axioms"]
                assert all(set(xs) <= ALLOWED_AXIOMS for xs in observed)
                remainder = re.sub(r"'([^']+)' depends on axioms: \[([^\]]*)\]", "", log)
                assert not remainder.strip()
        summaries.append({
            "module": module,
            "source": old["source"],
            "object": old["object"],
            "saved_stages": old["stages"],
            "direct_imports": old["direct_imports"],
            "observed_axioms": old["observed_axioms"],
            "historical_admission_flags_unchanged": True,
        })
        seen.add(module)
    assert len(summaries) == 3 and len(sources) == 3
    return sources, summaries


def bind_historical533_cached_pairs(plan_bytes, plan_pin, metadata_bytes,
                                    cached_objects, parse_imports):
    assert type(plan_bytes) is bytes
    check_pin(plan_bytes, plan_pin)
    plan = unique_json(plan_bytes)
    sources, summaries = validate_historical533_metadata(plan, metadata_bytes)
    expected = {git_identity(row["object"]["original_pin"]) for row in plan["modules"]}
    assert type(cached_objects) is dict and set(cached_objects) == expected
    assert callable(parse_imports)
    payloads = {}
    receipts = []
    for planned, authority in zip(plan["modules"], summaries):
        module = planned["module"]
        object_pin = planned["object"]["original_pin"]
        object_bytes = cached_objects[git_identity(object_pin)]
        assert type(object_bytes) is bytes
        check_pin(object_bytes, object_pin)
        source_bytes = sources[module]
        check_pin(source_bytes, planned["source"]["original_pin"])
        assert parse_imports(source_bytes.decode("utf-8")) == planned["imports"]
        assert module not in payloads
        payloads[module] = (source_bytes, object_bytes)
        receipts.append({
            "module": module,
            "source": planned["source"]["original_pin"],
            "object": object_pin,
            "direct_imports": planned["imports"],
            "historical_authority": authority,
            "source_recompiled": False,
            "object_replayed": False,
            "new_native_acceptance": False,
        })
    assert len(payloads) == 3
    assert sum(len(v) for pair in payloads.values() for v in pair) == plan["raw_pair_bytes"]
    return payloads, {
        "schema": "P196_C315_HISTORICAL533_CACHED_PAIR_BINDING_V1",
        "status": "EXACT_EXISTING_SOURCE_OBJECT_BYTES_BOUND_NO_NEW_PROOF",
        "plan": plan_pin,
        "metadata": METADATA_PIN,
        "original_commit": ORIGINAL_COMMIT,
        "ordered_originals": receipts,
        "raw_pair_bytes": plan["raw_pair_bytes"],
        "original_history_flags_modified": False,
        "source_recompiles": 0,
        "object_replays": 0,
        "original_endpoint_calls": 0,
        "network_requests_by_adapter": 0,
        "new_native_acceptance": False,
        "actual_controller_admission": "EXTERNAL_REVIEWED_CONTROLLER_REQUIRED",
    }

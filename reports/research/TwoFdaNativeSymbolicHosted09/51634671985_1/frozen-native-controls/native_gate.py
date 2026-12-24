#!/usr/bin/env python3
"""Strict continuation after the actual one-target hosted08 accepted prefix.

The exact 116 base, 84 actual07, twenty-seven accepted native/hosted pairs and
three accepted width-seven supplementary pairs are imported unchanged.
Only the declared pending targets are compiled, officially replayed as the same
objects, and audited through imported endpoints by the unchanged utility.
"""
from pathlib import Path, PurePosixPath
import copy
import hashlib
import importlib.util
import json
import os
import re
import sys
import traceback

ROOT = Path(__file__).resolve().parent
CS = "92c3d35b5bfaa5e0fea413a775d504cf46cd95e1345df61c2274f76779e7e023"
KS = "4265f596843b1f2e9cce8bcd0a3d2015f1f6dbe4ef578b40fc6489317e2eabf9"
US = "3207a1388235d7cb4f44a6e573226b261992a640b61e5eb9d2bf7cadae0940a9"
RS = "60929e776bf4c9fdeee5d9b717090407bd20091d002f7a7fa754af668d9b21e9"
BP = "71bc134d455e91cf9077a48503d01c9d176a8b69fbc52407f981bdb9502ea064"
BZ = "50e7544f928e9f3213806897c73702b6a66afb7cb9d87690c86866a4c40287cc"
IP = "ba57275803f143c35ae16c28db0d6f565778316fc81bc96cd89654bedd3feae9"
NS = "f59190276e2e93cbaa931a9ee02021e7c2b1ad3d3ccf044b93f031fe87819a3b"
WS = "f13aa6fe72597df94411708503ee4d451397fe2eefa26a4d873007d6311363c1"
TARGET_PINS = {
    "P196.NeutralNineCap.EightBulkThirteenClosing": "22944b33c7403dff1e17089c286576c01fa786980d0159201721e6a7519e9473",
    "P196.NeutralNineCap.EightBulkSixTwelveTail": "066664671fe85ab68c163afc1cea487ff76f90022c67a1055afa937aa107e697",
    "P196.NeutralNineCap.EightBulkFourteenFourTail": "074318218f8df4290a6d4ded5df63def279e23b89daa635d54b1289ac3ffce9e",
    "P196.NeutralNineCap.EightBulkNineFiveTail": "da9e604018a3ab8b7486e98f472e96cbe54911176884825223942a4843f296ba",
    "P196.NeutralNineCap.EightBulkElevenPredecessorArithmetic": "1013136b2016d17757f8768ec85e5ce11af34deb71aa154ba3661fe3463c6367",
    "P196.NeutralNineCap.EightBulkElevenPredecessors": "a4d9720335e31666202d8f2f83b712ff30774f57a32ed393c6bfe96c699b3389",
    "P196.NeutralNineCap.EightBulkTenPhaseTwo": "244d81baf455b0424ec8c45be691205022891407d4ce2510e3131e201209e013",
    "P196.NeutralNineCap.EightBulkSixteenTail": "cf37ca647e82e114fa5233d46877408a360d4e5d73e21e31c3cfc4f322a29320",
    "P196.NeutralNineCap.EightBulkElevenTail": "906221c0aadb780ff4286c9a8ffc2d711b812836903bbde65450a4e50085f0d3",
    "P196.NeutralNineCap.EightBulkTenTail": "bb3c85347f154fecf7bc05c2ec7cc91847de25b500c966897b850234c2057e8a",
    "P196.NeutralNineCap.EightBulkDoubleElevenCorridor": "6110d402db991695a8ca9ade08af103bbee3d7bb2c7d0b29c1f0ad6fd20a9100",
    "P196.NeutralNineCap.EightBulkTwelvePredecessors": "0437920cae4eaccc1fc5fe04c0fc40ac6258c0ddb9170bc2f8167573db63b787",
    "P196.NeutralNineCap.EightBulkEightSevenTail": "41f8ebbde445b07683aa9c8cfbe2b229022adaca47ac8c5b72bfb440a4f1ea79",
    "P196.NeutralNineCap.EightBulkFiveTail": "a46375b074e99c24e382bac1d8f81d17250fe791878da898ae4d8d3aafc6abd0",
    "P196.NeutralNineCap.EightBulkFifteenPredecessors": "8b2418095cb866b9117f53cd96497ed1092859888077ea10db3aea0ddd69fabc",
    "P196.NeutralNineCap.EightBulkFifteenTail": "5c89c46aa42ace92e7d1071af1456330a7521bbb1e12953fa510bf4f64884672",
    "P196.NeutralNineCap.EightBulkThirteenPredecessors": "6fccb35723556db217c2872167fe72df596f1f2c544419fb17b3a2383a8da78f",
    "P196.NeutralNineCap.EightBulkThirteenTail": "ac9a7572b20e17c2292155f613804bdfeb08e898feb65a6790466ea7937305fd",
    "P196.NeutralNineCap.EightBulkThirteenMatchedTail": "18bb4ebbe66ce3c3fc217e951948feb7c224881f843d29fb44da572464c392c8",
    "P196.NeutralNineCap.EightBulkSeventeenPredecessors": "c29b30b61a3324c9ca8b995e1427572feea9ff808ee7c307acb253fa881830db",
    "P196.NeutralNineCap.EightBulkSeventeenBranches": "3f57bd022c456ec6374756b2166fa15295c1ae2c4ca476cb1ee1d26c48dc6cf3",
    "P196.NeutralNineCap.EightBulkSeventeenElevenBridge": "a60bd35b99eb04e2020a92aa10ffdc48d571cd03288b4500a46e339a1a557268",
    "P196.NeutralNineCap.EightBulkSeventeenMatchedTail": "8ba1f2d6d2f22bb738419f0c0c4848615652c4cca7ce7848b9728afbe48a9af7",
    "P196.NeutralNineCap.EightBulkMatchedPredecessorCharge": "ad8e6b57086837adb469f065af1038c35134843df2e773d629209fdc3a9fa3da",
    "P196.NeutralNineCap.EightBulkMatchedSevenTail": "2a454bf1dc03cf4d0cc73a29b20d8de93e57298941bb09e64c9793ed311c59ca",
    "P196.NeutralNineCap.EightBulkRootSeventeen": "e7f256a48164668fa558edccc1f7de983f4292ada631b94f5ef192a94dce1e5d",
    "P196.NeutralNineCap.EightBulkSeventeenElevenOptions": "90abc44717f03516c9b659a681ec393ee6150b2abb087f067d321e6ca85e45da",
    "P196.NeutralNineCap.EightBulkSeventeenRefinedPredecessors": "2f0b3372cd5353b483c250f20cb177b56f745a3dee5b0d0107aa0b74efe78f27",
    "P196.NeutralNineCap.EightBulkSeventeenSecondPredecessors": "b13d1198759496e912d46f51c6284925eaceaa955270f8867054f50acec757d0",
    "P196.NeutralNineCap.EightBulkSeventeenFiveSeven": "d54af1e532690579e0045c063b1326522018a7d57edbc6046cb7d447f1a98f97",
    "P196.NeutralNineCap.EightBulkSeventeenSevenObstruction": "4f2e9395927f05f798fc87f3240da6938e65c2bb86f0fc6584ca353a5d99b9ea",
    "P196.NeutralNineCap.EightBulkSeventeenTail": "a649b549f43297b63454b5aad928c236fca5d3f0b90e5f2237c17111eb3f1cd6",
    "P196.NeutralNineCap.EightBulkZeroOneOneFourTail": "bc3722f3c13ffad15c4371001d3159b65e3346ef35561703ffc2e93284f4f8e5"
}
FIXED_SOURCES = {
    "P196.NeutralNineCap.EightBulkThirteenClosing": (
        "769b0aa4276ebc529e8224021870877966bae3e7db911cbd05bbc0729ae7bdcf",
        "22944b33c7403dff1e17089c286576c01fa786980d0159201721e6a7519e9473"),
    "P196.NeutralNineCap.EightBulkSixTwelveTail": (
        "ff505b890a1fc85b9568f8a3f90b0a552317f724866c768b1210363491ce17b9",
        "066664671fe85ab68c163afc1cea487ff76f90022c67a1055afa937aa107e697")
}


def sha(path):
    h = hashlib.sha256()
    with Path(path).open("rb") as stream:
        for block in iter(lambda: stream.read(1048576), b""):
            h.update(block)
    return h.hexdigest()


def digest(data):
    return hashlib.sha256(data).hexdigest()


def atomic(path, value):
    path = Path(path)
    tmp = path.with_name(path.name + ".tmp")
    tmp.write_text(json.dumps(value, indent=2) + "\n")
    tmp.replace(path)


def import_pinned(label, path, wanted):
    assert sha(path) == wanted
    spec = importlib.util.spec_from_file_location(label, path)
    obj = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(obj)
    return obj


def safe_path(name):
    p = PurePosixPath(name)
    assert name and not p.is_absolute() and ".." not in p.parts
    assert "\\" not in name and p.as_posix() == name
    return p


def imports(data):
    return re.findall(r"^\s*import\s+([A-Za-z0-9_.]+)\s*$", data.decode("utf-8"), re.M)


def main():
    if not __debug__:
        raise RuntimeError("Assertions must remain enabled")
    assert len(sys.argv) in (2, 3)
    preflight_only = len(sys.argv) == 3
    if preflight_only:
        assert sys.argv[2] == "--preflight-only"
    out = Path(sys.argv[1]).resolve()
    assert not out.exists(), "Never overwrite an earlier attempt"
    out.mkdir(parents=True)
    receipt = out / "strict-object-verification.json"
    record = {"status": "preflight_running", "targets": {}, "completed_targets": [],
              "actions": [], "p196_status": "UNDECIDED", "preflight_only": preflight_only,
              "existing_modules_recompiled": False, "existing_modules_replayed": False,
              "census_or_solver_invocations": 0}
    atomic(receipt, record)
    archive = None
    try:
        plan_path = ROOT / "native_plan.json"
        assert sha(plan_path) == os.environ["PINS_SHA256"]
        util = import_pinned("symbolic_unchanged_utility", ROOT / "utility.py", US)
        restorer = import_pinned("symbolic_existing_restorer84", ROOT / "restore84.py", RS)
        parse = restorer.parse_json
        plan = parse(plan_path.read_bytes())
        assert sha(__file__) == plan["controller_sha256"]
        assert plan["utility_sha256"] == US and plan["restorer_sha256"] == RS
        inherited_path = ROOT / "inherited_attempt08_plan.json"
        assert sha(inherited_path) == IP == plan["inherited_plan_sha256"]
        inherited = parse(inherited_path.read_bytes())
        assert len(inherited["order"]) == 96
        assert plan["target_order"] == list(TARGET_PINS)
        assert len(plan["target_order"]) == len(TARGET_PINS) == len(set(plan["target_order"]))
        assert set(plan["targets"]) == set(plan["target_order"])
        assert len(plan["modules"]) == 230
        assert len(plan["native_accepted_prefix"]) == 27
        assert len(plan["width7_accepted_prefix"]) == 3
        assert len(plan["base_modules"]) == 116 and len(plan["accepted_prefix"]) == 84
        assert plan["accepted_prefix"] == inherited["required_verified_prefix"]
        assert [x["module"] for x in plan["accepted_prefix"]] == inherited["order"][:84]
        assert set(plan["modules"]) == (set(plan["base_modules"]) |
               {x["module"] for x in plan["accepted_prefix"]} |
               {x["module"] for x in plan["native_accepted_prefix"]} |
               {x["module"] for x in plan["width7_accepted_prefix"]})
        assert set(plan["targets"]).isdisjoint(plan["modules"])
        assert plan["new_math_targets"] == plan["target_order"]
        assert len(plan["new_math_targets"]) == len(TARGET_PINS)
        assert plan["restoration_targets"] == [n for n in plan["target_order"]
                                                if n not in plan["new_math_targets"]]
        prefix_helper = import_pinned("symbolic_native01_evidence", ROOT / "native_prefix_evidence.py", NS)
        assert plan["native_prefix_helper_sha256"] == NS
        prefix_paths = [Path(item["path"]) for item in plan["native_prefix_chain"]]
        prefix_pairs, prefix_summaries, prefix_evidence = prefix_helper.load_completed_prefixes(plan, util, parse)
        assert len(prefix_pairs) == 27
        width7_helper = import_pinned("symbolic_width7_evidence", ROOT / "width7_supplement.py", WS)
        assert plan["width7_supplement_helper_sha256"] == WS
        width7_pairs, width7_summaries, width7_evidence = width7_helper.load_supplement(plan, util, parse)
        assert len(width7_pairs) == 3 and set(prefix_pairs).isdisjoint(width7_pairs)
        prefix_pairs.update(width7_pairs)
        width7_path = Path(plan["width7_supplement"]["path"])
        predecessor_plan = parse(prefix_evidence[-1]["plan"])
        for name, (old_source, new_source) in FIXED_SOURCES.items():
            assert predecessor_plan["targets"][name]["source_sha256"] == old_source
            assert TARGET_PINS[name] == new_source
        archive = restorer.VerifiedArtifact(plan["artifact"]["path"])
        for key, value in restorer.SEED.items():
            assert plan["artifact"][key] == value
        base_bytes = archive.read("base-pins.json")
        assert digest(base_bytes) == BP
        base = parse(base_bytes)
        assert base["payload_sha256"] == BZ and len(base["modules"]) == 116
        assert set(plan["base_modules"]) == set(base["modules"])
        old_plan = parse(archive.read("source_pins.json"))
        master = parse(archive.read("strict-object-verification.json"))
        for key in ("compiler_sha256", "checker_sha256", "checker_commit",
                    "base_pins_sha256", "base_zip_sha256"):
            assert master[key] == plan[key]
        payload = out / "payload"
        payload.mkdir()
        for name, binding in plan["modules"].items():
            rel = name.replace(".", "/")
            assert binding["source"] == "sources/" + rel + ".lean"
            assert binding["object"] == "lib/" + rel + ".olean"
            assert all(d in plan["modules"] for d in binding["imports"] if d.startswith("P196."))
            if name in base["modules"]:
                original = base["modules"][name]
                for key in ("source_sha256", "object_sha256", "imports"):
                    assert binding[key] == original[key]
            for key in ("source", "object"):
                data = prefix_pairs[name][key] if name in prefix_pairs else archive.read("payload/" + binding[key])
                assert digest(data) == binding[key + "_sha256"]
                path = payload / binding[key]
                assert not path.exists()
                path.parent.mkdir(parents=True, exist_ok=True)
                path.write_bytes(data)
                path.chmod(0o444)
                if key == "source":
                    assert imports(data) == binding["imports"]
        restored_plan = copy.deepcopy(old_plan)
        restored_plan["required_verified_prefix"] = plan["accepted_prefix"]
        for item in plan["accepted_prefix"]:
            name = item["module"]
            restored_plan["modules"][name]["public_source_path"] = (
                "payload/" + restored_plan["modules"][name]["source"])
            binding = plan["modules"][name]
            assert binding["imports"] == restored_plan["modules"][name]["imports"]
            assert binding["source_sha256"] == item["source_sha256"]
            assert binding["object_sha256"] == item["object_sha256"]
        validated = restorer.prepare_bundles(archive, restored_plan, out, util)
        assert len(validated) == 84
        record["validated_prefix"] = [dict(x["binding"], evidence=x["origin"]) for x in validated]
        evidence_dir = out / "evidence"
        evidence_dir.mkdir()
        for filename, data in (("actual07-master.json", archive.read("strict-object-verification.json")),
                               ("actual07-plan.json", archive.read("source_pins.json")),
                               ("base-pins.json", base_bytes),
                               ("inherited-attempt08-plan.json", inherited_path.read_bytes())):
            (evidence_dir / filename).write_bytes(data)
        for layer, original in enumerate(prefix_evidence):
            for kind in ("master", "plan"):
                (evidence_dir / ("native-prefix-" + str(layer + 1) + "-" + kind + ".json")).write_bytes(original[kind])
        for kind in ("master", "plan", "packet"):
            (evidence_dir / ("width7-supplement-" + kind + ".json")).write_bytes(width7_evidence[kind])
        (out / "native_plan.json").write_bytes(plan_path.read_bytes())
        target_sources = {}
        for index, name in enumerate(plan["target_order"]):
            binding = plan["targets"][name]
            assert binding["source_sha256"] == TARGET_PINS[name]
            if name in predecessor_plan["targets"]:
                original = predecessor_plan["targets"][name]
                for key in ("source", "object", "imports", "endpoints", "role"):
                    assert binding[key] == original[key]
                if name in FIXED_SOURCES:
                    old_source, new_source = FIXED_SOURCES[name]
                    assert original["source_sha256"] == old_source
                    assert binding["source_sha256"] == new_source
                else:
                    assert binding["source_sha256"] == original["source_sha256"]
            rel = name.replace(".", "/")
            assert binding["source"] == "sources/" + rel + ".lean"
            assert binding["object"] == "lib/" + rel + ".olean"
            assert binding["control_source"] == "targets/" + rel + ".lean"
            assert all(d in plan["modules"] or d in plan["target_order"][:index]
                       for d in binding["imports"] if d.startswith("P196."))
            source = ROOT / safe_path(binding["control_source"])
            data = source.read_bytes()
            assert digest(data) == binding["source_sha256"]
            assert imports(data) == binding["imports"]
            assert not re.search(r"\b(sorry|admit|native_decide|unsafe)\b|^\s*axiom\s",
                                 data.decode("utf-8"), re.M)
            target_source = payload / binding["source"]
            assert not target_source.exists() and not (payload / binding["object"]).exists()
            target_source.parent.mkdir(parents=True, exist_ok=True)
            target_source.write_bytes(data)
            target_source.chmod(0o444)
            target_sources[name] = source
        compiler, checker = Path(plan["compiler_path"]), Path(plan["checker_path"])
        assert sha(compiler) == CS and sha(checker) == KS
        assert plan["compiler_sha256"] == CS and plan["checker_sha256"] == KS
        assert len(os.sched_getaffinity(0)) == 1, "Launch with a single allowed CPU"
        env = dict(os.environ, LEAN_PATH=str(payload / "lib"), LEAN_NUM_THREADS="1",
                   LEAN_SYSROOT=str(compiler.parent.parent))
        generated = {}
        def check_inputs():
            assert sha(plan_path) == os.environ["PINS_SHA256"]
            assert sha(__file__) == plan["controller_sha256"]
            assert sha(ROOT / "utility.py") == US and sha(ROOT / "restore84.py") == RS
            assert sha(inherited_path) == IP
            assert sha(ROOT / "native_prefix_evidence.py") == NS
            assert sha(ROOT / "width7_supplement.py") == WS
            assert sha(width7_path) == plan["width7_supplement"]["sha256"]
            assert all(sha(path) == item["sha256"] for path, item in zip(prefix_paths, plan["native_prefix_chain"]))
            assert sha(compiler) == CS and sha(checker) == KS
            for binding in plan["modules"].values():
                assert sha(payload / binding["source"]) == binding["source_sha256"]
                assert sha(payload / binding["object"]) == binding["object_sha256"]
            for name, binding in plan["targets"].items():
                assert sha(target_sources[name]) == binding["source_sha256"]
                assert sha(payload / binding["source"]) == binding["source_sha256"]
                obj = payload / binding["object"]
                if name in generated:
                    assert sha(obj) == generated[name]
                else:
                    assert not obj.exists()
            expected = {x["object"] for x in plan["modules"].values()}
            expected.update(plan["targets"][n]["object"] for n in generated)
            actual = {p.relative_to(payload).as_posix() for p in (payload / "lib").rglob("*.olean")}
            assert actual == expected
        check_inputs()
        record.update(source_plan_sha256=sha(plan_path), controller_sha256=plan["controller_sha256"],
                      utility_sha256=US, restorer_sha256=RS, inherited_plan_sha256=IP,
                      compiler_sha256=CS, checker_sha256=KS, checker_commit=plan["checker_commit"],
                      base_pins_sha256=BP, base_zip_sha256=BZ,
                      exact_existing_pair_count=230, restored_prefix_count=84,
                      native_restored_prefix_count=27, native_prefix_validation=prefix_summaries,
                      width7_restored_pair_count=3, width7_prefix_validation=width7_summaries,
                      width7_supplement_sha256=width7_evidence["increment_sha256"],
                      width7_supplement_helper_sha256=WS,
                      native_prefix_increment_sha256s=[x["increment_sha256"] for x in prefix_evidence],
                      native_prefix_helper_sha256=NS,
                      target_order=plan["target_order"], new_math_targets=plan["new_math_targets"],
                      restoration_targets=plan["restoration_targets"],
                      all_preflight_inputs_verified=True,
                      preflight_cpu_affinity=list(os.sched_getaffinity(0)))
        if preflight_only:
            record["status"] = "preflight_pass_no_compiler"
            return
        record["status"] = "pending_symbolic_strict_gate_running"
        atomic(receipt, record)
        c = {"modules": plan["modules"], "targets": plan["targets"], "target_order": plan["target_order"]}
        util.run_targets(c, out, payload, compiler, checker, env, receipt, record, generated, check_inputs)
        check_inputs()
        assert record["completed_targets"] == plan["target_order"]
        assert all(record["targets"][n]["status"] == "passed" for n in plan["target_order"])
        record.update(status="passed", all_input_bytes_unchanged=True,
                      strict_objects_and_replayed_objects_identical=True)
    except BaseException as error:
        record.update(status="failed", error=repr(error), traceback=traceback.format_exc())
        raise
    finally:
        if archive is not None:
            archive.close()
        atomic(receipt, record)
        atomic(out / "artifact_files.json",
               {p.relative_to(out).as_posix(): sha(p) for p in out.rglob("*") if p.is_file()})


if __name__ == "__main__":
    main()

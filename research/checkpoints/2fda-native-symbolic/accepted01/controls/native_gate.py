#!/usr/bin/env python3
"""Strict native continuation of the twelve pending symbolic targets.

The exact 116 base and 84 actual07 source/object pairs are imported unchanged.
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
FIXED_MODULE = "P196.NeutralNineCap.EightBulkAfterSecondCrop"
OLD_SOURCE = "0630794945b618d2a8b7943e087685286a87c35bf8d1124c9e8221e792a1ebee"
FIXED_SOURCE = "45b30368ca8ec49dc75730e0897650d6fa3809ba451b8599f5ee67a904f080fa"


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
        assert plan["target_order"] == inherited["order"][84:]
        assert len(plan["target_order"]) == 12 and len(set(plan["target_order"])) == 12
        assert set(plan["targets"]) == set(plan["target_order"])
        assert len(plan["modules"]) == 200
        assert len(plan["base_modules"]) == 116 and len(plan["accepted_prefix"]) == 84
        assert plan["accepted_prefix"] == inherited["required_verified_prefix"]
        assert [x["module"] for x in plan["accepted_prefix"]] == inherited["order"][:84]
        assert set(plan["modules"]) == (set(plan["base_modules"]) |
               {x["module"] for x in plan["accepted_prefix"]})
        assert set(plan["targets"]).isdisjoint(plan["modules"])
        assert plan["new_math_targets"] == inherited["new_targets"]
        assert len(plan["new_math_targets"]) == 7
        assert plan["restoration_targets"] == [n for n in plan["target_order"]
                                                if n not in plan["new_math_targets"]]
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
                data = archive.read("payload/" + binding[key])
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
        (out / "native_plan.json").write_bytes(plan_path.read_bytes())
        target_sources = {}
        for index, name in enumerate(plan["target_order"]):
            binding = plan["targets"][name]
            original = inherited["modules"][name]
            for key in ("source", "object", "imports", "endpoints", "role"):
                assert binding[key] == original[key]
            if name == FIXED_MODULE:
                assert original["source_sha256"] == OLD_SOURCE
                assert binding["source_sha256"] == FIXED_SOURCE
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
                      exact_existing_pair_count=200, restored_prefix_count=84,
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

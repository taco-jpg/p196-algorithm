#!/usr/bin/env python3
"""Disjoint strict closing-branch gate over the exact native13 input foundation.

Only the ten declared closing leaves can reach the unchanged strict utility.
All 248 accepted inputs, the separate native11 completion, the eleven ordinary
layers and historical Moving provenance are identical to the reviewed native13
foundation. No native13 target, output, or running process is consumed.
"""
from pathlib import Path, PurePosixPath
import copy
import hashlib
import importlib.util
import json
import os
import re
import shutil
import stat
import sys
import traceback

sys.dont_write_bytecode = True

ROOT = Path(__file__).resolve().parent
CS = "92c3d35b5bfaa5e0fea413a775d504cf46cd95e1345df61c2274f76779e7e023"
KS = "4265f596843b1f2e9cce8bcd0a3d2015f1f6dbe4ef578b40fc6489317e2eabf9"
US = "3207a1388235d7cb4f44a6e573226b261992a640b61e5eb9d2bf7cadae0940a9"
RS = "60929e776bf4c9fdeee5d9b717090407bd20091d002f7a7fa754af668d9b21e9"
BP = "71bc134d455e91cf9077a48503d01c9d176a8b69fbc52407f981bdb9502ea064"
BZ = "50e7544f928e9f3213806897c73702b6a66afb7cb9d87690c86866a4c40287cc"
IP = "ba57275803f143c35ae16c28db0d6f565778316fc81bc96cd89654bedd3feae9"
NS = "a510c46c13eb735945988a8156006be3706a24396c08bb92c45e39814d341501"
WS = "f13aa6fe72597df94411708503ee4d451397fe2eefa26a4d873007d6311363c1"
AS = "78cd7679be6d7f0cd9170d7b5d99fa6a2fdf72c44f63f3c126b80b564523d532"
MS = "6a10041453936ef9da54d7f953732975a1ec643f87c3f716336d8f687557bf3f"
MIN_FREE_BYTES = 64 * 1024**2
TARGET_PINS = {
    "P196.NeutralNineCap.EightBulkClosingPairArithmetic": "13d6b501da04666b399ef3898635447eaa54619fe0e53f800b548e82eeb1016a",
    "P196.NeutralNineCap.EightBulkClosingPair": "74d161ace4f5346eca0e0f1857a60d88c3944166dd1c65e25b5b5693ea3cefa6",
    "P196.NeutralNineCap.EightBulkOpeningThirdTen": "0da0966bc35c4dfac3d6770792127ed19468427464a9f3058f995740d082ccb0",
    "P196.NeutralNineCap.EightBulkClosingThirdTen": "1b1d89d1b3365511ea9a4d61f8112d5c367ba29e5d89af5ce2a26ef26a5a61fc",
    "P196.NeutralNineCap.EightBulkClosingTenAlphabet": "eadb0f76fdbcaf3edcddcc24328ad9f5af1186d0eab96c14787a945bcf8c2882",
    "P196.NeutralNineCap.EightBulkClosingOddThird": "24271ccd7b0c98903553e37ca55745b6b9960e7ebacf87d5b5aca210aa04b01c",
    "P196.NeutralNineCap.EightBulkClosingThreeTail": "f6d2ed1f3bcf60768da1b1c53717ffce46a2dd002748f90e6dd1f2cc8495ff57",
    "P196.NeutralNineCap.EightBulkClosingPrefix": "3e889bbd2a09aebcafc02cbd67528af08cff215bc11c33ad88cea035eb0ba6ab",
    "P196.NeutralNineCap.EightBulkClosingSixFive": "a8668837779b84f27880d01ad6fa13aad29f193543db45ac86f2eb6c7016b98e",
    "P196.NeutralNineCap.EightBulkClosingFiveCorridor": "b3ad6a5d7bcb240c88de1534d59b76df93af2c4596ba60bb4ae045e26302ee2a"
}
FIXED_SOURCES = {}
REFERENCE_PLAN_SHA = "e020bf3d28752a568d966e0d457bc9eefe008098402e69874f4b34db56e8bbeb"
CLOSING_OUTPUT = "/workspace/scratch/2fda1e9ac317/recovery_after_hosted10/hosted_closing03_attempt01"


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


def link_verified_input(path, original, data, wanted):
    """Link a checked immutable input; never copy or change the original mode."""
    path, original = Path(path), Path(original)
    assert digest(data) == wanted
    assert original.is_file() and not original.is_symlink()
    before = original.stat()
    assert stat.S_ISREG(before.st_mode) and before.st_mode & 0o222 == 0
    assert sha(original) == wanted
    assert not path.exists() and not path.is_symlink()
    path.parent.mkdir(parents=True, exist_ok=True)
    assert before.st_dev == path.parent.stat().st_dev, "Accepted input must support a hardlink"
    os.link(original, path, follow_symlinks=False)
    assert os.path.samefile(original, path)
    assert sha(path) == wanted and path.stat().st_mode & 0o222 == 0
    assert original.stat().st_mode == before.st_mode


def main():
    if not __debug__:
        raise RuntimeError("Assertions must remain enabled")
    assert len(sys.argv) in (2, 3)
    preflight_only = len(sys.argv) == 3
    if preflight_only:
        assert sys.argv[2] == "--preflight-only"
    out = Path(sys.argv[1]).resolve()
    assert out == Path(CLOSING_OUTPUT).resolve(), "Use the separate closing attempt output"
    assert not out.exists(), "Never overwrite an earlier attempt"
    assert out.parent.is_dir()
    assert shutil.disk_usage(out.parent).free >= MIN_FREE_BYTES, "Insufficient evidence reserve"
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
        reference_path = ROOT / "accepted_foundation_native13_plan.json"
        assert sha(reference_path) == REFERENCE_PLAN_SHA
        reference = parse(reference_path.read_bytes())
        assert plan["declared_output_path"] == CLOSING_OUTPUT
        assert plan["accepted_foundation_plan_sha256"] == REFERENCE_PLAN_SHA
        for key in ["utility_sha256","restorer_sha256","inherited_plan_sha256","compiler_path","checker_path","compiler_sha256","checker_sha256","checker_commit","base_pins_sha256","base_zip_sha256","limits","artifact","base_modules","accepted_prefix","modules","native_prefix_helper_sha256","inherited_modules","native_accepted_prefix","native_prefix_chain","width7_accepted_prefix","width7_supplement","width7_supplement_helper_sha256","audit_completion_accepted_prefix","audit_completion_supplement","audit_completion_supplement_helper_sha256","interrupted_predecessor_plan_sha256","accepted_input_reuse_root","input_materialization_mode","min_free_output_bytes","historical_moving_accepted_prefix","historical_moving_supplement","historical_moving_supplement_helper_sha256","historical_moving_input_reuse_root"]:
            assert plan[key] == reference[key], key
        assert plan["target_order"] == list(TARGET_PINS)
        assert set(TARGET_PINS).isdisjoint(reference["targets"])
        assert plan["disjoint_from_native13_targets"] == reference["target_order"]
        assert len(TARGET_PINS) == 10
        assert sum(len(plan["targets"][n]["endpoints"]) for n in TARGET_PINS) == 33
        assert plan["utility_sha256"] == US and plan["restorer_sha256"] == RS
        inherited_path = ROOT / "inherited_attempt08_plan.json"
        assert sha(inherited_path) == IP == plan["inherited_plan_sha256"]
        inherited = parse(inherited_path.read_bytes())
        assert len(inherited["order"]) == 96
        assert plan["target_order"] == list(TARGET_PINS)
        assert len(plan["target_order"]) == len(TARGET_PINS) == len(set(plan["target_order"]))
        assert set(plan["targets"]) == set(plan["target_order"])
        assert len(plan["modules"]) == 248
        assert len(plan["audit_completion_accepted_prefix"]) == 1
        assert len(plan["historical_moving_accepted_prefix"]) == 1
        assert plan["min_free_output_bytes"] == MIN_FREE_BYTES
        assert plan["input_materialization_mode"] == "HASH_VERIFIED_READONLY_HARDLINKS"
        reuse_root = Path(plan["accepted_input_reuse_root"])
        assert reuse_root.is_dir()
        moving_reuse_root = Path(plan["historical_moving_input_reuse_root"])
        assert moving_reuse_root.is_dir()
        assert len(plan["native_accepted_prefix"]) == 43
        assert len(plan["width7_accepted_prefix"]) == 3
        assert len(plan["base_modules"]) == 116 and len(plan["accepted_prefix"]) == 84
        assert plan["accepted_prefix"] == inherited["required_verified_prefix"]
        assert [x["module"] for x in plan["accepted_prefix"]] == inherited["order"][:84]
        assert set(plan["modules"]) == (set(plan["base_modules"]) |
               {x["module"] for x in plan["accepted_prefix"]} |
               {x["module"] for x in plan["native_accepted_prefix"]} |
               {x["module"] for x in plan["width7_accepted_prefix"]} |
               {x["module"] for x in plan["audit_completion_accepted_prefix"]} |
               {x["module"] for x in plan["historical_moving_accepted_prefix"]})
        assert set(plan["targets"]).isdisjoint(plan["modules"])
        assert plan["new_math_targets"] == plan["target_order"]
        assert len(plan["new_math_targets"]) == len(TARGET_PINS)
        assert plan["restoration_targets"] == [n for n in plan["target_order"]
                                                if n not in plan["new_math_targets"]]
        # Validate the separately completed original object before the native12 layer.
        completion_helper = import_pinned("symbolic_audit_completion_evidence",
                                          ROOT / "audit_completion_supplement.py", AS)
        assert plan["audit_completion_supplement_helper_sha256"] == AS
        completion_pairs, completion_summaries, completion_evidence = completion_helper.load_supplement(
            plan, util, parse)
        assert len(completion_pairs) == 1
        completion_path = Path(plan["audit_completion_supplement"]["path"])
        interrupted_plan = parse(completion_evidence["original_plan"])
        assert digest(completion_evidence["original_plan"]) == plan["interrupted_predecessor_plan_sha256"]
        assert list(interrupted_plan["modules"]) == list(plan["modules"])[:237]
        assert set(interrupted_plan["modules"]) | set(completion_pairs) == set(list(plan["modules"])[:238])
        assert set(plan["targets"]).isdisjoint(interrupted_plan["targets"])
        prefix_helper = import_pinned("symbolic_native01_evidence", ROOT / "native_prefix_evidence.py", NS)
        assert plan["native_prefix_helper_sha256"] == NS
        prefix_paths = [Path(item["path"]) for item in plan["native_prefix_chain"]]
        prefix_pairs, prefix_summaries, prefix_evidence = prefix_helper.load_completed_prefixes(plan, util, parse)
        assert len(prefix_pairs) == 43 and set(prefix_pairs).isdisjoint(completion_pairs)
        prefix_pairs.update(completion_pairs)
        width7_helper = import_pinned("symbolic_width7_evidence", ROOT / "width7_supplement.py", WS)
        assert plan["width7_supplement_helper_sha256"] == WS
        width7_pairs, width7_summaries, width7_evidence = width7_helper.load_supplement(plan, util, parse)
        assert len(width7_pairs) == 3 and set(prefix_pairs).isdisjoint(width7_pairs)
        prefix_pairs.update(width7_pairs)
        width7_path = Path(plan["width7_supplement"]["path"])
        moving_helper = import_pinned("symbolic_historical_moving_evidence",
                                      ROOT / "historical_moving_supplement.py", MS)
        assert plan["historical_moving_supplement_helper_sha256"] == MS
        moving_pairs, moving_summaries, moving_evidence = moving_helper.load_supplement(plan, util, parse)
        assert len(moving_pairs) == 1 and set(prefix_pairs).isdisjoint(moving_pairs)
        prefix_pairs.update(moving_pairs)
        moving_path = Path(plan["historical_moving_supplement"]["path"])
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
                input_root = moving_reuse_root if name in moving_pairs else reuse_root
                link_verified_input(path, input_root / binding[key], data,
                                    binding[key + "_sha256"])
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
        for kind in ("original_master", "original_plan", "completion", "packet"):
            (evidence_dir / ("audit-completion-" + kind + ".json")).write_bytes(completion_evidence[kind])
        for kind in ("packet", "receipt", "review", "compile_log", "replay_log"):
            (evidence_dir / ("historical-moving-" + kind + ".json")).write_bytes(moving_evidence[kind])
        (out / "native_plan.json").write_bytes(plan_path.read_bytes())
        target_sources = {}
        for index, name in enumerate(plan["target_order"]):
            binding = plan["targets"][name]
            assert binding["source_sha256"] == TARGET_PINS[name]
            if name in interrupted_plan["targets"]:
                old_pending = interrupted_plan["targets"][name]
                for key in ("source", "object", "imports", "endpoints", "role"):
                    assert binding[key] == old_pending[key]
                if name not in FIXED_SOURCES:
                    assert binding["source_sha256"] == old_pending["source_sha256"]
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
            assert shutil.disk_usage(out).free >= MIN_FREE_BYTES, "Insufficient evidence reserve"
            assert sha(plan_path) == os.environ["PINS_SHA256"]
            assert sha(__file__) == plan["controller_sha256"]
            assert sha(ROOT / "utility.py") == US and sha(ROOT / "restore84.py") == RS
            assert sha(inherited_path) == IP
            assert sha(reference_path) == REFERENCE_PLAN_SHA
            assert sha(ROOT / "native_prefix_evidence.py") == NS
            assert sha(ROOT / "width7_supplement.py") == WS
            assert sha(ROOT / "audit_completion_supplement.py") == AS
            assert sha(completion_path) == plan["audit_completion_supplement"]["sha256"]
            assert sha(ROOT / "historical_moving_supplement.py") == MS
            assert sha(moving_path) == plan["historical_moving_supplement"]["sha256"]
            assert sha(width7_path) == plan["width7_supplement"]["sha256"]
            assert all(sha(path) == item["sha256"] for path, item in zip(prefix_paths, plan["native_prefix_chain"]))
            assert sha(compiler) == CS and sha(checker) == KS
            for name, binding in plan["modules"].items():
                assert sha(payload / binding["source"]) == binding["source_sha256"]
                assert sha(payload / binding["object"]) == binding["object_sha256"]
                for key in ("source", "object"):
                    linked = payload / binding[key]
                    input_root = moving_reuse_root if name in moving_pairs else reuse_root
                    original = input_root / binding[key]
                    assert os.path.samefile(linked, original)
                    assert linked.stat().st_mode & 0o222 == 0
                    assert not original.is_symlink()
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
        record.update(gate_scope="DISJOINT_CLOSING_PAIR",
                      accepted_foundation_plan_sha256=REFERENCE_PLAN_SHA,
                      disjoint_from_native13_targets=True,
                      declared_output_path=CLOSING_OUTPUT,
                      source_plan_sha256=sha(plan_path), controller_sha256=plan["controller_sha256"],
                      utility_sha256=US, restorer_sha256=RS, inherited_plan_sha256=IP,
                      compiler_sha256=CS, checker_sha256=KS, checker_commit=plan["checker_commit"],
                      base_pins_sha256=BP, base_zip_sha256=BZ,
                      exact_existing_pair_count=248, restored_prefix_count=84,
                      input_materialization_mode=plan["input_materialization_mode"],
                      accepted_input_reuse_root=str(reuse_root),
                      min_free_output_bytes=MIN_FREE_BYTES,
                      audit_completion_restored_pair_count=1,
                      audit_completion_validation=completion_summaries,
                      audit_completion_supplement_sha256=completion_evidence["increment_sha256"],
                      audit_completion_supplement_helper_sha256=AS,
                      historical_moving_restored_pair_count=1,
                      historical_moving_validation=moving_summaries,
                      historical_moving_supplement_sha256=moving_evidence["increment_sha256"],
                      historical_moving_supplement_helper_sha256=MS,
                      historical_moving_input_reuse_root=str(moving_reuse_root),
                      native_restored_prefix_count=43, native_prefix_validation=prefix_summaries,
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

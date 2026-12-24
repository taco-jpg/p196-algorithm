#!/usr/bin/env python3
"""Require all 24 previously completed gates before any new proof."""
from pathlib import Path
import hashlib
import importlib.util
import json
import os
import sys
import traceback

EXPECTED = [
    "P196.MovingWall.NineWireCore",
    "P196.NeutralNineCap.FrontierZeroCycle",
    "P196.NeutralNineCap.EightBulkRotation",
    "P196.NeutralNineCap.EightBulkShiftOneHeadTrace",
    "P196.NeutralNineCap.EightBulkShiftOneTwoColumnTrace",
    "P196.NeutralNineCap.EightBulkShiftOneHeadSupport",
    "P196.NeutralNineCap.EightBulkShiftOneThreeColumn",
    "P196.UniformCapGluing.SixChecker",
    "P196.UniformCapAccounting.Charge",
    "P196.UniformCapGluing.Right114",
    "P196.NeutralNineCap.EightBulkMass",
    "P196.NeutralNineCap.EightBulkCuts",
    "P196.NeutralNineCap.EightBulkPeriod",
    "P196.NeutralNineCap.EightBulkCutPeriod",
    "P196.NeutralNineCap.EightBulkWidth",
    "P196.NeutralNineCap.EightBulkSmallCapStep",
    "P196.NeutralNineCap.EightBulkSmallCapRun",
    "P196.NeutralNineCap.EightBulkSuccessor",
    "P196.NeutralNineCap.EightBulkOpeningHeadArithmetic",
    "P196.NeutralNineCap.EightBulkOpeningHead",
    "P196.NeutralNineCap.EightBulkFirstCropLowerBound",
    "P196.NeutralNineCap.EightBulkOpeningSecondNineArithmetic",
    "P196.NeutralNineCap.EightBulkOpeningSecondNine",
    "P196.NeutralNineCap.EightBulkFirstCropSupport",
]
CONTROLLER_SHA = "2ce867d9a2fdb3fe0990ff07e0979a677c2957e391a87770758d64edf1943306"
UTILITY_SHA = "3207a1388235d7cb4f44a6e573226b261992a640b61e5eb9d2bf7cadae0940a9"
BASE_PINS_SHA = "71bc134d455e91cf9077a48503d01c9d176a8b69fbc52407f981bdb9502ea064"

def digest(path):
    h = hashlib.sha256()
    with Path(path).open("rb") as source:
        for chunk in iter(lambda: source.read(1048576), b""):
            h.update(chunk)
    return h.hexdigest()

def load_module(name, path):
    spec = importlib.util.spec_from_file_location(name, path)
    module = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(module)
    return module

def main():
    repo = Path.cwd().resolve()
    report_path = Path(sys.argv[1]).resolve()
    assert not report_path.exists()
    report = {
        "schema": 1,
        "status": "running",
        "source_commit": os.environ.get("GITHUB_SHA"),
        "required_modules": EXPECTED,
        "checked_modules": [],
        "compiler_invoked": False,
        "checker_invoked": False,
        "cache_mutated": False,
    }
    try:
        root = repo / "research/ci/e8_eight_head_recovery"
        plan_path = root / "source_pins.json"
        assert digest(plan_path) == os.environ["PINS_SHA256"]
        plan = json.loads(plan_path.read_text())
        assert os.environ["GITHUB_REF_NAME"] == plan["branch"] == "research/e8-eight-head-recovery"
        assert plan["required_cached_prefix"] == EXPECTED
        assert plan["order"][:len(EXPECTED)] == EXPECTED
        assert set(plan["required_cached_objects"]) == set(EXPECTED)
        assert digest(root / "gate.py") == plan["controller_sha256"] == CONTROLLER_SHA
        assert digest(repo / plan["utility_path"]) == plan["utility_sha256"] == UTILITY_SHA
        assert digest(repo / plan["base_pins_path"]) == plan["base_pins_sha256"] == BASE_PINS_SHA
        assert digest(__file__) == plan["cache_preflight_sha256"]
        controller = load_module("pinned_e8_controller", root / "gate.py")
        utility = load_module("pinned_e8_utility", repo / plan["utility_path"])
        cache = repo / "lean/.lake/e8-eight-head-recovery-cache"
        previous = {}
        expected_files = {"source.lean", "object.olean", "receipt.json", "build.log", "replay.log", "audit.log"}
        for name in EXPECTED:
            binding = plan["modules"][name]
            expected = plan["required_cached_objects"][name]
            assert expected["source_sha256"] == binding["source_sha256"]
            directory = cache / name.replace(".", "_") / binding["source_sha256"]
            files = json.loads((directory / "files.json").read_text())
            assert set(files) == expected_files
            for filename, pinned in files.items():
                assert digest(directory / filename) == pinned
            receipt = json.loads((directory / "receipt.json").read_text())
            assert receipt["status"] == "passed"
            assert receipt["module"] == name
            assert receipt["source_sha256"] == binding["source_sha256"]
            assert receipt["object_sha256"] == expected["object_sha256"]
            assert receipt["source_unchanged"] and receipt["object_unchanged"]
            assert receipt["strict_object_and_replayed_object_identical"]
            assert receipt["recovery_compiler_sha256"] == controller.CS
            assert receipt["recovery_checker_sha256"] == controller.KS
            assert receipt["recovery_previous_objects"] == previous
            assert receipt["recovery_cache_identity"] == controller.cache_identity(name, binding, plan)
            assert receipt["endpoints"] == binding["endpoints"]
            assert digest(directory / "source.lean") == binding["source_sha256"]
            assert digest(directory / "object.olean") == expected["object_sha256"]
            for key, filename in (("build", "build.log"), ("replay", "replay.log"), ("endpoint_audit", "audit.log")):
                action = receipt[key]
                assert action["status"] == "passed" and action["exit_code"] == 0
                assert not action["wall_timeout"]
                assert action["log_sha256"] == expected["log_sha256"][key]
                assert digest(directory / filename) == action["log_sha256"]
            assert "-j1" in receipt["build"]["command"]
            assert "-DwarningAsError=true" in receipt["build"]["command"]
            assert receipt["replay"]["command"][-1] == name
            audited = utility.audit_axioms((directory / "audit.log").read_text(), binding["endpoints"])
            assert audited == receipt["axioms"] == expected["axioms"]
            previous[name] = expected["object_sha256"]
            report["checked_modules"].append({
                "module": name,
                "source_sha256": binding["source_sha256"],
                "object_sha256": expected["object_sha256"],
                "cache_receipt_sha256": digest(directory / "receipt.json"),
                "cache_manifest_sha256": digest(directory / "files.json"),
            })
        report["status"] = "passed"
        report["source_plan_sha256"] = digest(plan_path)
    except BaseException as error:
        report["status"] = "failed"
        report["error"] = repr(error)
        report["traceback"] = traceback.format_exc()
        raise
    finally:
        report_path.parent.mkdir(parents=True, exist_ok=True)
        report_path.write_text(json.dumps(report, indent=2) + "\n")
        print(json.dumps({"status": report["status"], "report": str(report_path)}), flush=True)

if __name__ == "__main__":
    main()

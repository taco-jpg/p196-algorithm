#!/usr/bin/env python3
"""Stage only native7 source/metadata from exact native6 and recovered accepted inputs.

No compiler, checker, intake helper, generator, catalogue, Git mutation or query is
invoked. This is a new guarded plan-delta helper, not the unavailable old helper.
"""
from pathlib import Path, PurePosixPath
import argparse
import copy
import hashlib
import json
import os
import re
import subprocess
import sys
import traceback

SPEC_SHA = "ed4d994b86227a57e8bded09b3982b68b2855a8ed1b15c44e56b4fb3654f2bb4"
NEW = "NEW_SOURCE_ONLY_PENDING_STRICT_KERNEL_GATE"
OLD_LEAF_SHA = "3780b0e443b76042c0058e029ea82c1b7d7034c47d373b9d00c3b983d3be4e3e"
NEW_LEAF_SHA = "adb2adf9adea81f85022d05d3fc681f2f7830f7d9e764276061cb0c0f2e27f87"
INTAKE_REPO_PATH = "research/ci/e8_prefix_certificate_recovery/intake249_source_pins.json"
STAGER_REPO_PATH = "research/ci/e8_prefix_certificate_recovery/stage_native7_sources.py"
SPEC_REPO_PATH = "research/ci/e8_prefix_certificate_recovery/native7_staging_inputs.json"
EXPECTED_COMPILER = "92c3d35b5bfaa5e0fea413a775d504cf46cd95e1345df61c2274f76779e7e023"
EXPECTED_CHECKER = "4265f596843b1f2e9cce8bcd0a3d2015f1f6dbe4ef578b40fc6489317e2eabf9"


def digest(path):
    h = hashlib.sha256()
    with path.open("rb") as stream:
        for block in iter(lambda: stream.read(1048576), b""):
            h.update(block)
    return h.hexdigest()


def relpath(value):
    p = PurePosixPath(value)
    if not value or p.is_absolute() or p.as_posix() != value or any(x in ("", ".", "..") for x in p.parts):
        raise ValueError("Unsafe relative path: " + repr(value))
    return p


def at(root, relative):
    p = relpath(relative)
    result = root
    for part in p.parts:
        result = result / part
        if result.is_symlink():
            raise ValueError("Symlink path component: " + str(result))
    if not result.resolve().is_relative_to(root):
        raise ValueError("Path escaped root")
    return result


def checked_file(path, expected_sha, expected_bytes=None):
    assert re.fullmatch(r"[0-9a-f]{64}", expected_sha)
    assert path.is_file() and not path.is_symlink(), str(path)
    if expected_bytes is not None:
        assert path.stat().st_size == expected_bytes, str(path)
    assert digest(path) == expected_sha, str(path)
    return path


def read_json(path):
    return json.loads(path.read_text(encoding="utf-8"))


def atomic_json(path, value):
    path.parent.mkdir(parents=True, exist_ok=True)
    tmp = path.with_name(path.name + ".new")
    assert not os.path.lexists(tmp)
    with tmp.open("x", encoding="utf-8") as stream:
        json.dump(value, stream, indent=2)
        stream.write("\n")
        stream.flush()
        os.fsync(stream.fileno())
    os.replace(tmp, path)


def git(repo, *args):
    # All invocations are read-only; no arbitrary command is accepted.
    allowed = {"rev-parse", "status"}
    assert args and args[0] in allowed
    env = dict(os.environ)
    for name in list(env):
        if name.startswith(("GIT_CONFIG_", "GIT_TRACE")):
            env.pop(name, None)
    return subprocess.check_output(["git", *args], cwd=repo, env=env)


def status(repo):
    raw = git(repo, "status", "--porcelain=v1", "-z", "--untracked-files=all")
    entries = []
    for item in raw.split(b"\0"):
        if item:
            assert len(item) > 3
            entries.append((item[:2].decode("ascii"), item[3:].decode("utf-8")))
    return entries


def imports(text):
    found = []
    for line in text.splitlines():
        match = re.fullmatch(r"\s*import\s+([A-Za-z0-9_.]+)\s*", line)
        if match:
            found.append(match.group(1))
    return found


def printed_endpoints(text):
    # These pinned interval leaves use one explicit namespace and print valid
    # inside it. Resolve that local spelling without changing the plan's fully
    # qualified endpoint inventory; this is not a general Lean name resolver.
    ns = re.findall(r"^\s*namespace\s+([A-Za-z0-9_.]+)\s*$", text, re.M)
    ends = re.findall(r"^\s*end\s+([A-Za-z0-9_.]+)\s*$", text, re.M)
    assert len(ns) == 1 and ends == ns
    active = None
    result = []
    for line in text.splitlines():
        begin = re.fullmatch(r"\s*namespace\s+([A-Za-z0-9_.]+)\s*", line)
        end = re.fullmatch(r"\s*end\s+([A-Za-z0-9_.]+)\s*", line)
        printed = re.fullmatch(r"\s*#print\s+axioms\s+([A-Za-z0-9_.]+)\s*", line)
        if begin:
            assert active is None
            active = begin[1]
        elif end:
            assert active == end[1]
            active = None
        elif printed:
            assert active == ns[0]
            name = printed[1]
            assert name == "valid" or name == active + ".valid"
            result.append(active + ".valid")
    assert active is None and len(result) == 1
    return result


def main():
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("--repo", required=True)
    ap.add_argument("--bundle", required=True, help="Materialized exact specification.json and its listed files.")
    ap.add_argument("--intake", required=True, help="The actually recovered 249-pair intake, not a historical reconstruction.")
    ap.add_argument("--intake-receipt-relative", required=True)
    ap.add_argument("--payload-relative", required=True)
    ap.add_argument("--input-plan-sha256", required=True)
    ap.add_argument("--intake-receipt-sha256", required=True)
    ap.add_argument("--modules-sha256", required=True)
    ap.add_argument("--runner-relative", required=True)
    ap.add_argument("--out", required=True, help="Fresh external staging evidence directory.")
    args = ap.parse_args()
    if not __debug__:
        raise RuntimeError("Optimized Python is not permitted.")
    repo = Path(args.repo).resolve()
    bundle = Path(args.bundle).resolve()
    intake = Path(args.intake).resolve()
    out_argument = Path(args.out).absolute()
    assert not os.path.lexists(out_argument)
    out = out_argument.resolve()
    assert repo.is_dir() and bundle.is_dir() and intake.is_dir()
    assert len({str(repo), str(bundle), str(intake), str(out)}) == 4
    for other in (bundle, intake, out):
        assert not other.is_relative_to(repo) and not repo.is_relative_to(other)
    assert not os.path.lexists(out)
    for other in (bundle, intake):
        assert not out.is_relative_to(other) and not other.is_relative_to(out)
    spec_path = checked_file(at(bundle, "specification.json"), SPEC_SHA)
    spec = read_json(spec_path)
    assert spec["schema"] == "e8-native7-source-staging-inputs-v1"
    assert git(repo, "rev-parse", "HEAD").decode().strip() == spec["expected_repo_head"]
    assert git(repo, "rev-parse", "HEAD^{tree}").decode().strip() == spec["expected_repo_tree"]
    before_status = status(repo)
    assert all(code == "??" and path == INTAKE_REPO_PATH for code, path in before_status)
    base_item = spec["base_plan"]
    base_path = checked_file(at(repo, base_item["path"]), base_item["sha256"], base_item["bytes"])
    base = read_json(base_path)
    assert base["execution_mode"] == "native"
    for key in ("runner_sha256", "intake_sha256", "utility_sha256", "limits"):
        assert base[key] == spec["controls"][key]
    assert base["scope"]["graph_query"] is False
    assert base["runtime"]["compiler_sha256"] == EXPECTED_COMPILER
    assert base["runtime"]["checker_sha256"] == EXPECTED_CHECKER
    assert base["runtime"]["lean_release"] == "leanprover/lean4:v4.19.0"
    runner = checked_file(at(repo, args.runner_relative), base["runner_sha256"])
    checked_file(at(repo, base["intake_path"]), base["intake_sha256"])
    checked_file(at(repo, base["utility_path"]), base["utility_sha256"])
    if "runner_path" in base:
        assert base["runner_path"] == args.runner_relative
    listed = {}
    for item in spec["files"]:
        assert item["path"] not in listed
        listed[item["path"]] = checked_file(at(bundle, item["path"]), item["sha256"], item["bytes"])
    expected = read_json(listed["native6_expected_bindings.json"])["record"]
    assert base["target_order"] == expected["target_order"]
    for name, partial in expected["targets"].items():
        assert name in base["modules"]
        for key, value in partial.items():
            assert base["modules"][name][key] == value, (name, key)
    assert base["native_input"] == expected["native_input"]
    input_plan = checked_file(at(intake, "source_pins.json"), args.input_plan_sha256)
    receipt_path = checked_file(at(intake, args.intake_receipt_relative), args.intake_receipt_sha256)
    map_path = checked_file(at(intake, "modules.json"), args.modules_sha256)
    input_record = read_json(input_plan)
    receipt = read_json(receipt_path)
    bindings = read_json(map_path)
    assert len(bindings) == spec["expected_reused_pairs"] == 249
    assert receipt["source_plan_sha256"] == args.input_plan_sha256
    assert receipt["status"] == "EXACT_SOURCE_BOUND_PASSED_TARGETS_RESTORED_NO_PROOF_EXECUTION"
    assert input_record["intake_path"] == base["intake_path"]
    assert input_record["intake_sha256"] == base["intake_sha256"]
    assert input_record["utility_path"] == base["utility_path"]
    assert input_record["utility_sha256"] == base["utility_sha256"]
    payload = at(intake, args.payload_relative)
    assert payload.is_dir()
    for name, binding in bindings.items():
        assert re.fullmatch(r"P196(?:\.[A-Za-z0-9_]+)+", name)
        checked_file(at(payload, binding["source"]), binding["source_sha256"])
        checked_file(at(payload, binding["object"]), binding["object_sha256"])
        assert all(dep in bindings for dep in binding["imports"] if dep.startswith("P196."))
    for name in spec["native6_passed_inputs"]:
        assert name in bindings and bindings[name]["source_sha256"] == base["modules"][name]["sha256"]
    old_name = spec["failed_old_leaf"]
    assert old_name not in bindings
    manifest = read_json(listed[spec["next32_manifest"]])
    new_blocks = manifest["new_blocks"]
    assert len(new_blocks) == 32 and sum(b["count"] for b in new_blocks) == 7872
    new_names = {b["module"] for b in new_blocks}
    assert len(new_names) == 32 and not new_names.intersection(bindings)
    old_records = [b for b in manifest["all_blocks"] if b["module"] not in new_names]
    assert len(old_records) == 78
    for b in old_records:
        assert b["module"] in bindings and bindings[b["module"]]["source_sha256"] == b["source_sha256"]
    accepted_source_intervals = []
    for name in bindings:
        m = re.fullmatch(r"P196\.NeutralNineCap\.DepthTwoProduction\.Source(\d+)Count(\d+)", name)
        if m:
            accepted_source_intervals.append((int(m[1]), int(m[1]) + int(m[2]), name))
    new_intervals = []
    for b in new_blocks:
        assert b["kind"] == "source" and isinstance(b["start"], int) and isinstance(b["count"], int)
        lo, hi = b["start"], b["start"] + b["count"]
        assert 0 <= lo < hi <= 219488
        assert all(max(lo, a) >= min(hi, z) for a, z, _ in accepted_source_intervals + new_intervals)
        new_intervals.append((lo, hi, b["module"]))
    modules = {}
    sources = []
    for b in new_blocks:
        relative = "next32/sources/" + b["path"]
        src = checked_file(listed[relative], b["source_sha256"], b["bytes"])
        text = src.read_text(encoding="utf-8")
        deps = imports(text)
        eps = printed_endpoints(text)
        assert deps == ["P196.NeutralNineCap.EightBulkDepthTwoProduction"]
        assert eps == [b["theorem"]]
        target = spec["source_prefix"] + "/" + b["path"]
        assert not os.path.lexists(at(repo, target))
        modules[b["module"]] = {
            "module": b["module"], "path": target, "sha256": b["source_sha256"],
            "bytes": b["bytes"], "imports": deps, "endpoints": eps,
            "classification": NEW, "new_mathematical_credit": True,
        }
        sources.append((src, target, None))
    fixed = checked_file(listed[spec["repaired_source"]], NEW_LEAF_SHA, 1096)
    fixed_text = fixed.read_text(encoding="utf-8")
    old_item = base["modules"][old_name]
    old_path = checked_file(at(repo, old_item["path"]), OLD_LEAF_SHA, 854)
    old_text = old_path.read_text(encoding="utf-8")
    old_saved = checked_file(listed["repair/history/Source000000Count000064.3780.lean"], OLD_LEAF_SHA, 854)
    assert old_saved.read_bytes() == old_path.read_bytes()
    added_import = "import P196.NeutralNineCap.RangeAssemblies.DepthTwoRetained\n"
    added_change = (
        "  change rangeCheck (sourceCheck3\n"
        "    (NeutralNineCap.EightBulkDepthTwoProduction.all_retained_inverse\n"
        "      NeutralNineCap.RangeAssemblies.DepthTwoRetained.full_range)) 0 64 = true\n"
    )
    assert fixed_text.count(added_import) == fixed_text.count(added_change) == 1
    assert fixed_text.replace(added_import, "", 1).replace(added_change, "", 1) == old_text
    fixed_deps = imports(fixed_text)
    assert fixed_deps == ["P196.NeutralNineCap.EightBulkDepthChainProduction.Depth3",
                          "P196.NeutralNineCap.RangeAssemblies.DepthTwoRetained"]
    assert printed_endpoints(fixed_text) == old_item["endpoints"]
    fixed_item = copy.deepcopy(old_item)
    fixed_item.update(module=old_name, sha256=NEW_LEAF_SHA, bytes=1096, imports=fixed_deps)
    modules[old_name] = fixed_item
    sources.append((fixed, old_item["path"], OLD_LEAF_SHA))
    order = [b["module"] for b in new_blocks] + [old_name]
    assert len(order) == len(set(order)) == len(modules) == 33
    assert not set(order).intersection(bindings)
    for name in order:
        assert all(dep in bindings for dep in modules[name]["imports"] if dep.startswith("P196."))
    plan = copy.deepcopy(base)
    plan["status"] = "SOURCE_READY_NOT_RUN"
    plan["native_input"] = {
        "pairs": 249, "source_plan_sha256": args.input_plan_sha256,
        "intake_receipt_sha256": args.intake_receipt_sha256, "modules_sha256": args.modules_sha256,
    }
    plan["modules"] = modules
    plan["target_order"] = order
    plan["target_counts"] = {
        "modules": 33, "restoration_modules": 0, "new_proof_modules": 33, "literal_data_modules": 0,
        "printed_endpoints": 33, "restored_endpoints": 0, "new_endpoints": 33,
    }
    plan["scope"] = {
        "graph_query": False, "reused_pairs": 249,
        "native7": "32 unchanged D2 source leaves followed by the repaired conditional D3 source leaf.",
        "d2_new_source_indices_pending": 7872, "d3_conditional_interval": [0, 64],
        "normalization_export": False, "full_d2_source_certificate": False, "HeadRigid7_proved": False,
        "P196_status": "UNDECIDED",
    }
    plan["native7_staging"] = {
        "specification_sha256": SPEC_SHA, "base_plan_sha256": base_item["sha256"],
        "base_plan_scope_preserved_as_history": base["scope"],
        "original_helper_not_recovered": True,
        "native6_passed_modules_are_inputs": spec["native6_passed_inputs"],
        "observed_failed_old_source_sha256": OLD_LEAF_SHA, "repaired_source_sha256": NEW_LEAF_SHA,
        "historical_local249_receipt_not_reconstructed": True,
        "all_new_targets_uncompiled": True,
    }
    evidence = list(copy.deepcopy(base["evidence"]))
    support = list(copy.deepcopy(base["support_files"]))
    scheduled = []
    seen = {}
    for item in list(modules.values()) + evidence + support:
        if item["path"] in seen:
            raise ValueError("Duplicate pre-existing plan path: " + item["path"])
        seen[item["path"]] = item["sha256"]
    def add_evidence(src, destination):
        h = digest(src)
        assert destination not in seen
        assert not os.path.lexists(at(repo, destination))
        item = {"path": destination, "sha256": h, "bytes": src.stat().st_size}
        evidence.append(item)
        seen[destination] = h
        scheduled.append((src, destination, None))
    target_sources = {"next32/sources/" + b["path"] for b in new_blocks} | {spec["repaired_source"]}
    for relative, src in listed.items():
        if relative not in target_sources:
            add_evidence(src, spec["evidence_prefix"] + "/" + relative)
    add_evidence(base_path, spec["evidence_prefix"] + "/original_native6_source_pins.json")
    add_evidence(receipt_path, spec["evidence_prefix"] + "/actual_accepted_input_receipt.json")
    add_evidence(map_path, spec["evidence_prefix"] + "/actual_accepted_input_modules.json")
    add_evidence(input_plan, spec["evidence_prefix"] + "/actual_accepted_input_source_pins.json")
    for src, destination in ((Path(__file__).resolve(), STAGER_REPO_PATH), (spec_path, SPEC_REPO_PATH)):
        assert destination not in seen and not os.path.lexists(at(repo, destination))
        support.append({"path": destination, "sha256": digest(src), "bytes": src.stat().st_size})
        seen[destination] = digest(src)
        scheduled.append((src, destination, None))
    input_repo = at(repo, INTAKE_REPO_PATH)
    if input_repo.exists():
        checked_file(input_repo, args.input_plan_sha256)
    else:
        scheduled.append((input_plan, INTAKE_REPO_PATH, None))
    plan["evidence"] = evidence
    plan["support_files"] = support
    # Every inherited control/evidence member must still match before any write.
    for item in base["evidence"] + base["support_files"]:
        checked_file(at(repo, item["path"]), item["sha256"], item["bytes"])
    assert plan["runtime"] == base["runtime"] and plan["limits"] == base["limits"]
    assert plan["historical_attempts"] == base["historical_attempts"]
    allowed_changes = {"status", "native_input", "modules", "target_order", "target_counts",
                       "scope", "native7_staging", "evidence", "support_files"}
    assert all(plan.get(k) == base.get(k) for k in set(plan) | set(base) if k not in allowed_changes)
    plan_path = at(repo, spec["output_plan_path"])
    assert not os.path.lexists(plan_path)
    # All possible replacements have now been checked. Only the unaccepted leaf
    # is replaceable; its exact original has already been pinned for evidence.
    out.mkdir(parents=True)
    review_path = out / "STAGING_REVIEW.json"
    record = {
        "schema": "native7-source-staging-review-v1", "status": "STAGING_STARTED",
        "base_head": spec["expected_repo_head"], "base_tree": spec["expected_repo_tree"],
        "base_plan_sha256": base_item["sha256"], "specification_sha256": SPEC_SHA,
        "helper_sha256": digest(Path(__file__).resolve()), "initial_git_status": before_status,
        "native_input": plan["native_input"], "reused_pairs_bytes_checked": len(bindings),
        "target_order": order, "target_counts": plan["target_counts"],
        "actual_native6_passed_inputs": spec["native6_passed_inputs"],
        "new_d2_intervals": new_intervals, "new_d2_source_indices": 7872,
        "accepted_d2_source_intervals": accepted_source_intervals,
        "source_interval_overlap": False, "import_closure_pass": True,
        "writes": [], "compiler_invoked": False, "checker_invoked": False,
        "intake_invoked": False, "generator_invoked": False, "predicate_evaluated": False,
        "catalog_invoked": False, "git_mutation": False, "source_commit_or_context_created": False,
    }
    atomic_json(review_path, record)
    try:
        def install(src, relative, expected_old=None):
            dst = at(repo, relative)
            data = src.read_bytes()
            expected_new = hashlib.sha256(data).hexdigest()
            if expected_old is None:
                assert not os.path.lexists(dst), relative
                dst.parent.mkdir(parents=True, exist_ok=True)
                with dst.open("xb") as stream:
                    stream.write(data)
                    stream.flush()
                    os.fsync(stream.fileno())
            else:
                checked_file(dst, expected_old)
                old_evidence = at(repo, spec["evidence_prefix"] + "/repair/history/Source000000Count000064.3780.lean")
                checked_file(old_evidence, expected_old)
                assert old_evidence.read_bytes() == dst.read_bytes()
                temp = dst.with_name(dst.name + ".native7-new")
                assert not os.path.lexists(temp)
                with temp.open("xb") as stream:
                    stream.write(data)
                    stream.flush()
                    os.fsync(stream.fileno())
                checked_file(temp, expected_new, len(data))
                os.replace(temp, dst)
            checked_file(dst, expected_new, len(data))
            record["writes"].append({"path": relative, "sha256": expected_new, "bytes": len(data),
                                     "replaced_original_sha256": expected_old})
            atomic_json(review_path, record)
        for src, destination, expected_old in scheduled:
            install(src, destination, expected_old)
        for src, destination, expected_old in sources:
            install(src, destination, expected_old)
        atomic_json(plan_path, plan)
        record["writes"].append({"path": spec["output_plan_path"], "sha256": digest(plan_path),
                                 "bytes": plan_path.stat().st_size, "replaced_original_sha256": None})
        for item in list(plan["modules"].values()) + plan["evidence"] + plan["support_files"]:
            checked_file(at(repo, item["path"]), item["sha256"], item["bytes"])
        checked_file(input_plan, args.input_plan_sha256)
        checked_file(receipt_path, args.intake_receipt_sha256)
        checked_file(map_path, args.modules_sha256)
        checked_file(base_path, base_item["sha256"], base_item["bytes"])
        checked_file(runner, base["runner_sha256"])
        assert git(repo, "rev-parse", "HEAD").decode().strip() == spec["expected_repo_head"]
        assert git(repo, "rev-parse", "HEAD^{tree}").decode().strip() == spec["expected_repo_tree"]
        allowed_paths = {x["path"] for x in record["writes"]} | {INTAKE_REPO_PATH}
        after_status = status(repo)
        assert all(path in allowed_paths for _, path in after_status)
        assert all(code == "??" or (code == " M" and path == old_item["path"])
                   for code, path in after_status)
        record.update(status="STAGED_SOURCE_ONLY_NOT_RUN", source_plan_path=str(plan_path),
                      source_plan_sha256=digest(plan_path), source_plan_bytes=plan_path.stat().st_size,
                      final_git_status=after_status, original_failed_source_preserved=True)
    except BaseException as error:
        record.update(status="STAGING_FAILED_PRESERVED", error=repr(error), traceback=traceback.format_exc())
        raise
    finally:
        atomic_json(review_path, record)
    print(json.dumps({"status": record["status"], "plan": record["source_plan_path"],
                      "plan_sha256": record["source_plan_sha256"], "targets": 33,
                      "reused_pairs": 249, "review": str(review_path),
                      "review_sha256": digest(review_path)}, sort_keys=True))


if __name__ == "__main__":
    main()

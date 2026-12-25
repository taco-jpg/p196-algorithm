#!/usr/bin/env python3
"""Stage only native9's200 bounded composite D2 source certificates.
The exact accepted316 input and emitted200-source packet are caller-bound.
No compiler, checker, intake, generator, catalogue, Git mutation or query runs.
All10 generic helpers below are copied byte-for-byte from native8 ebb17620.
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

NEW = "NEW_SOURCE_ONLY_PENDING_STRICT_KERNEL_GATE"
BASE_PLAN_SHA = "e3f0450dbade0734584aa16042160a6da3c3903535f762b99f330d1320774c38"
BASE_HEAD = "c4a95c96e16e51c185fc53e343f2d7af0172c6c1"
BASE_TREE = "7bec55166f262557d5269589000f0f8d1ced78b3"
FIRST_SOURCE_SHA = "604886c51ed358b08e74ff283e9006638b30091fd9651c45a5111f2328d532b2"
EMITTER_SHA = "e299edaaa285db22ebec169c4f2def7df6c798495a4d02622817b98ea62485ac"
EMITTER_SPEC_SHA = "702837324675581b15940d6f85e88c6e215f9473fdefbc10586d9794afe34569"
PRIOR_MANIFEST_SHA = "d42026385749861ba48538cebab4022aa93c5147a532cf9d9ac1114c85eb8d04"
INTAKE_REPO_PATH = "research/ci/e8_prefix_certificate_recovery/intake316_source_pins.json"
STAGER_REPO_PATH = "research/ci/e8_prefix_certificate_recovery/stage_native9_sources.py"
SPEC_REPO_PATH = "research/ci/e8_prefix_certificate_recovery/native9_staging_inputs.json"
PLAN_REPO_PATH = "research/ci/e8_prefix_certificate_recovery/native9_source_pins.json"
EXPECTED_COMPILER = "92c3d35b5bfaa5e0fea413a775d504cf46cd95e1345df61c2274f76779e7e023"
EXPECTED_CHECKER = "4265f596843b1f2e9cce8bcd0a3d2015f1f6dbe4ef578b40fc6489317e2eabf9"
PRODUCTION = "P196.NeutralNineCap.EightBulkDepthTwoProduction"
PREDICATE = "NeutralNineCap.EightBulkDepthTwoProduction.sourceCheck"
OPTIONS = ["set_option autoImplicit false", "set_option Elab.async false",
           "set_option maxHeartbeats 12000000", "set_option maxRecDepth 1000"]
GAPS = [(16640,54400),(54464,109504),(109568,109824),(109888,164096),
        (164160,165120),(165184,175360),(175424,218880),(218944,219488)]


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
    ap.add_argument("--bundle", required=True, help="Materialized actual specification.json and every listed source/evidence file.")
    ap.add_argument("--specification-sha256", required=True)
    ap.add_argument("--intake", required=True, help="The actual recovered316-pair intake; no synthetic receipt.")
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
    assert re.fullmatch(r"[0-9a-f]{64}", args.specification_sha256)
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
    spec_path = checked_file(at(bundle, "specification.json"), args.specification_sha256)
    spec = read_json(spec_path)
    assert spec["schema"] == "e8-native9-source-staging-inputs-v1"
    assert spec["stager_sha256"] == digest(Path(__file__).resolve())
    assert spec["expected_repo_head"] == BASE_HEAD
    assert spec["expected_repo_tree"] == BASE_TREE
    assert git(repo, "rev-parse", "HEAD").decode().strip() == BASE_HEAD
    assert git(repo, "rev-parse", "HEAD^{tree}").decode().strip() == BASE_TREE
    before_status = status(repo)
    assert all(code == "??" and path == INTAKE_REPO_PATH for code, path in before_status)
    base_item = spec["base_plan"]
    assert base_item == {
        "path": "research/ci/e8_prefix_certificate_recovery/native8_source_pins.json",
        "sha256": BASE_PLAN_SHA, "bytes": 169003,
    }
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
    assert spec["accepted_input"] == {
        "pairs": 316, "source_plan_sha256": args.input_plan_sha256,
        "intake_receipt_sha256": args.intake_receipt_sha256, "modules_sha256": args.modules_sha256,
    }
    input_plan = checked_file(at(intake, "source_pins.json"), args.input_plan_sha256)
    receipt_path = checked_file(at(intake, args.intake_receipt_relative), args.intake_receipt_sha256)
    map_path = checked_file(at(intake, "modules.json"), args.modules_sha256)
    input_record = read_json(input_plan)
    receipt = read_json(receipt_path)
    bindings = read_json(map_path)
    assert len(bindings) == receipt["pairs"] == spec["expected_reused_pairs"] == 316
    assert receipt["source_plan_sha256"] == args.input_plan_sha256
    assert receipt["modules_sha256"] == args.modules_sha256
    assert receipt["status"] == "EXACT_SOURCE_BOUND_PASSED_TARGETS_RESTORED_NO_PROOF_EXECUTION"
    for field in ("compilers_invoked", "checkers_invoked", "graph_queries_invoked"):
        assert receipt[field] == 0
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
    assert spec["native8_passed_inputs"] == base["target_order"] and len(base["target_order"]) == 34
    for name in spec["native8_passed_inputs"]:
        item = base["modules"][name]
        assert name in bindings and bindings[name]["source_sha256"] == item["sha256"]
        checked_file(at(repo, item["path"]), item["sha256"], item["bytes"])
    assert spec["source_prefix"] == "research/checkpoints/e8-prefix-certificate-recovery/sources"
    assert spec["output_plan_path"] == PLAN_REPO_PATH
    assert spec["expected_accepted_d2_indices"] == 17088
    assert spec["expected_new_d2_indices"] == 202400
    assert spec["expected_target_count"] == 200
    assert spec["expected_private_decisions"] == 793
    assert spec["expected_domain"] == 219488
    assert spec["first_source_sha256"] == FIRST_SOURCE_SHA
    manifest_path = listed[spec["source_manifest"]]
    manifest = read_json(manifest_path)
    generation_path = listed[spec["generation_receipt"]]
    generation = read_json(generation_path)
    assert manifest["schema"] == "e8-depth2-composite-production-blocks-v1"
    assert manifest["status"] == "UNCOMPILED_CONDITIONAL_ON_NATIVE8_D2_ACCEPTANCE"
    assert manifest["generator_sha256"] == generation["producer_sha256"] == EMITTER_SHA
    assert manifest["spec_sha256"] == generation["spec_sha256"] == EMITTER_SPEC_SHA
    assert generation["status"] == "SOURCE_EMISSION_PASS_ALL200_UNCOMPILED"
    assert generation["source_manifest_sha256"] == digest(manifest_path)
    assert generation["modules"] == 200 and generation["private_decisions"] == 793
    assert generation["source_indices"] == 202400 and generation["balanced_joins"] == 593
    assert generation["copied_first_source_sha256"] == FIRST_SOURCE_SHA
    assert generation["proof_acceptance"] is False and generation["first_source_copied"] is True
    for field in ("compiler_calls", "checker_calls", "predicate_calls", "intake_calls", "graph_queries"):
        assert generation[field] == 0
    assert manifest["domain"] == 219488 and manifest["predicate"] == PREDICATE
    assert manifest["options"] == OPTIONS and manifest["gaps"] == [list(x) for x in GAPS]
    assert manifest["new_source_indices"] == 202400 and manifest["private_decision_count"] == 793
    assert manifest["full256_decisions"] == 787 and manifest["short_decisions"] == 6
    assert manifest["join_count"] == 593 and manifest["first_source_copied_byte_identical"] is True
    assert manifest["pending_native8_plan_sha256"] == BASE_PLAN_SHA
    assert manifest["historical_accepted_input"] == base["native_input"]
    for field in ("candidate_predicates_evaluated", "CSR_read", "graph_query",
                  "Lean_compile", "official_replay", "intake_invoked", "HeadRigid7_proved"):
        assert manifest[field] is False
    assert manifest["accepted_objects_created"] == 0
    prior_path = checked_file(listed[spec["prior_manifest"]], PRIOR_MANIFEST_SHA, 86464)
    prior = read_json(prior_path)
    assert manifest["all_prior_records"]["sha256"] == PRIOR_MANIFEST_SHA
    prior_records = prior["all_blocks"]
    assert len(prior_records) == 142 and len({b["module"] for b in prior_records}) == 142
    for b in prior_records:
        assert b["module"] in bindings
        assert bindings[b["module"]]["source_sha256"] == b["source_sha256"]
    accepted_source_intervals = []
    accepted_source_names = set()
    for name in bindings:
        match = re.fullmatch(r"P196\.NeutralNineCap\.DepthTwoProduction\.Source(\d{6})Count(\d{6})", name)
        if match:
            lo, count = int(match[1]), int(match[2])
            assert 0 <= lo < lo + count <= 219488
            accepted_source_intervals.append((lo, lo + count, name))
            accepted_source_names.add(name)
    assert len(accepted_source_intervals) == 77
    assert sum(hi-lo for lo,hi,_ in accepted_source_intervals) == 17088
    assert accepted_source_names == {b["module"] for b in prior_records if b["kind"] == "source"}
    accepted_source_intervals.sort()
    for left, right in zip(accepted_source_intervals, accepted_source_intervals[1:]):
        assert left[1] <= right[0]
    complement, cursor = [], 0
    for lo,hi,_ in accepted_source_intervals:
        if cursor < lo:
            complement.append((cursor,lo))
        cursor = hi
    if cursor < 219488:
        complement.append((cursor,219488))
    assert complement == GAPS
    new_blocks = manifest["new_blocks"]
    assert len(new_blocks) == 200 and sum(b["count"] for b in new_blocks) == 202400
    assert (new_blocks[0]["start"],new_blocks[0]["count"]) == (16640,1024)
    assert new_blocks[0]["source_sha256"] == FIRST_SOURCE_SHA and new_blocks[0]["bytes"] == 1625
    new_names = {b["module"] for b in new_blocks}
    assert len(new_names) == 200 and not new_names.intersection(bindings)
    scheduled_ranges = []
    for lower, upper in GAPS:
        while lower < upper:
            width = min(1024, upper-lower)
            scheduled_ranges.append((lower,width))
            lower += width
    assert [(b["start"],b["count"]) for b in new_blocks] == scheduled_ranges
    checked_file(listed[spec["emitter_source"]], EMITTER_SHA)
    checked_file(listed[spec["emitter_specification"]], EMITTER_SPEC_SHA)
    new_intervals, modules, sources, target_source_relatives = [], {}, [], set()
    private_count = full256_count = short_count = join_count = 0
    for ordinal, b in enumerate(new_blocks):
        assert b["kind"] == "source" and type(b["start"]) is int and type(b["count"]) is int
        lo, count = b["start"], b["count"]
        hi = lo + count
        assert 0 <= lo < hi <= 219488 and count <= 1024
        short = f"Source{lo:06d}Count{count:06d}"
        name = "P196.NeutralNineCap.DepthTwoProduction." + short
        endpoint = "NeutralNineCap.DepthTwoProduction." + short + ".valid"
        assert b["module"] == name and b["theorem"] == endpoint and b["ordinal"] == ordinal
        assert b["path"] == name.replace(".","/")+".lean"
        assert b["status"] == "UNCOMPILED_CONDITIONAL_ON_NATIVE8_D2_ACCEPTANCE"
        assert b["imports"] == [PRODUCTION] and b["options"] == OPTIONS
        assert b["object_sha256"] is None and b["accepted_receipt_sha256"] is None
        assert b["copied_first_calibration"] is (ordinal == 0)
        assert all(max(lo,a) >= min(hi,z) for a,z,_ in accepted_source_intervals+new_intervals)
        expected_private, position = [], lo
        while position < hi:
            width = min(256,hi-position)
            expected_private.append({"start":position,"count":width})
            position += width
        assert 1 <= len(expected_private) <= 4
        assert b["private_intervals"] == expected_private
        assert b["balanced_join_count"] == len(expected_private)-1
        assert b["public_type"] == f"P196.PackedRankData.ValidRange {PREDICATE} {lo} {count}"
        private_count += len(expected_private)
        full256_count += sum(x["count"] == 256 for x in expected_private)
        short_count += sum(x["count"] < 256 for x in expected_private)
        join_count += len(expected_private)-1
        relative = spec["emitted_sources_prefix"] + "/" + b["path"]
        target_source_relatives.add(relative)
        src = checked_file(listed[relative], b["source_sha256"], b["bytes"])
        assert b["bytes"] <= 4096
        text = src.read_text(encoding="utf-8")
        deps, eps = imports(text), printed_endpoints(text)
        assert deps == [PRODUCTION] and eps == [endpoint]
        assert re.findall(r"^set_option .+$",text,re.M) == OPTIONS
        assert re.findall(r"^theorem ([A-Za-z0-9_]+)",text,re.M) == ["valid"]
        checks = re.findall(
            r"private theorem (checked_[0-9]+) :\n"
            r"    rangeCheck sourceCheck ([0-9]+) ([0-9]+)=true := by\n"
            r"  decide \+kernel", text)
        expected_checks = [("checked_"+str(i),str(x["start"]),str(x["count"]))
                           for i,x in enumerate(expected_private)]
        assert checks == expected_checks
        assert text.count("decide +kernel") == len(expected_private)
        assert text.count("rangeCheck_sound sourceCheck") == len(expected_private)
        assert text.count("ValidRange.join sourceCheck") == len(expected_private)-1
        assert f"ValidRange {PREDICATE} {lo} {count} :=" in text
        assert not re.search(r"\b(sorry|admit|axiom|native_decide|implemented_by)\b",text)
        if ordinal == 0:
            assert digest(src) == FIRST_SOURCE_SHA
        target = spec["source_prefix"] + "/" + b["path"]
        assert not os.path.lexists(at(repo,target))
        modules[name] = {
            "module":name,"path":target,"sha256":b["source_sha256"],"bytes":b["bytes"],
            "imports":deps,"endpoints":eps,"classification":NEW,"new_mathematical_credit":True,
            "range":{"kind":"source","depth":2,"start":lo,"count":count},
            "private_intervals":expected_private,
            "source_scope":"One bounded composite D2 interval; at most four closed private decide +kernel proofs, each at most256 indices, converted once and joined by accepted ValidRange.join. One valid endpoint, no whole-domain assembly or HeadRigid7 claim.",
        }
        sources.append((src,target,None))
        new_intervals.append((lo,hi,name))
    assert private_count == 793 and full256_count == 787 and short_count == 6 and join_count == 593
    coverage_cursor = 0
    for lo,hi,name in sorted(accepted_source_intervals+new_intervals):
        assert lo == coverage_cursor, ("metadata_partition_gap_or_overlap",name,coverage_cursor,lo)
        coverage_cursor = hi
    assert coverage_cursor == 219488
    order = [b["module"] for b in new_blocks]
    assert len(order) == len(set(order)) == len(modules) == 200
    assert not set(order).intersection(bindings)
    for name in order:
        assert all(dep in bindings for dep in modules[name]["imports"] if dep.startswith("P196."))
    plan = copy.deepcopy(base)
    plan["status"] = "SOURCE_READY_NOT_RUN"
    plan["native_input"] = {
        "pairs":316,"source_plan_sha256":args.input_plan_sha256,
        "intake_receipt_sha256":args.intake_receipt_sha256,"modules_sha256":args.modules_sha256,
    }
    plan["modules"] = modules
    plan["target_order"] = order
    plan["target_counts"] = {
        "modules":200,"restoration_modules":0,"new_proof_modules":200,"literal_data_modules":0,
        "printed_endpoints":200,"restored_endpoints":0,"new_endpoints":200,
    }
    plan["branch"] = "e8-native-source/e8-native-0009"
    plan["proposal_parent_commit"] = BASE_HEAD
    plan["source_restoration_policy"]["reused_input_pairs"] = 316
    plan["actual_intake_control"] = {
        "status":receipt["status"],"pairs":316,"intake_source_sha256":base["intake_sha256"],
        "source_plan_sha256":args.input_plan_sha256,"intake_receipt_sha256":args.intake_receipt_sha256,
        "modules_sha256":args.modules_sha256,"compiler_calls":0,"checker_calls":0,"graph_queries":0,
    }
    plan["scope"] = {
        "graph_query":False,"reused_pairs":316,
        "native9":"200 new bounded composite D2 source modules, first exact604886 calibration, covering only the eight metadata gaps.",
        "d2_previously_accepted_source_leaves":77,"d2_previously_accepted_source_indices":17088,
        "d2_new_source_indices_pending":202400,"d2_domain":219488,
        "metadata_partition_covers_domain":True,"metadata_partition_is_not_a_proof":True,
        "private_decisions_pending":793,"maximum_private_decision_indices":256,
        "maximum_private_decisions_per_module":4,"maximum_module_indices":1024,
        "first_calibration_source_sha256":FIRST_SOURCE_SHA,
        "accepted_sources_repeated":False,"normalization_export":False,
        "full_d2_source_certificate":False,"full_range_assembly_included":False,
        "HeadRigid7_proved":False,"P196_status":"UNDECIDED",
        "later_assembly":"Unchanged87ff only after real acceptance of all required interval certificates.",
    }
    plan["native9_staging"] = {
        "specification_sha256":args.specification_sha256,"base_plan_sha256":BASE_PLAN_SHA,
        "original_stager_sha256":"ebb17620fe1cf23528758a31018cdbeab8361ba8f308929805d2e9bd003592f0",
        "base_plan_scope_preserved_as_history":base["scope"],
        "base_descriptive_metadata_history":{k:base[k] for k in (
            "branch","proposal_parent_commit","source_restoration_policy","actual_intake_control")},
        "native8_passed_modules_are_inputs":spec["native8_passed_inputs"],
        "emitter_source_sha256":EMITTER_SHA,"emitter_specification_sha256":EMITTER_SPEC_SHA,
        "emission_receipt_sha256":digest(generation_path),"emitted_manifest_sha256":digest(manifest_path),
        "first_source_preserved":FIRST_SOURCE_SHA,
        "actual_input_receipt_required_unchanged":True,"all_new_targets_uncompiled":True,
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
    for relative, src in listed.items():
        if relative not in target_source_relatives:
            add_evidence(src, spec["evidence_prefix"] + "/" + relative)
    add_evidence(base_path, spec["evidence_prefix"] + "/original_native8_source_pins.json")
    add_evidence(receipt_path, spec["evidence_prefix"] + "/actual_accepted_input_receipt.json")
    add_evidence(map_path, spec["evidence_prefix"] + "/actual_accepted_input_modules.json")
    add_evidence(input_plan, spec["evidence_prefix"] + "/actual_accepted_input_source_pins.json")
    for src, destination in ((Path(__file__).resolve(),STAGER_REPO_PATH),(spec_path,SPEC_REPO_PATH)):
        assert destination not in seen and not os.path.lexists(at(repo,destination))
        support.append({"path":destination,"sha256":digest(src),"bytes":src.stat().st_size})
        seen[destination] = digest(src)
        scheduled.append((src,destination,None))
    input_repo = at(repo,INTAKE_REPO_PATH)
    if input_repo.exists():
        checked_file(input_repo,args.input_plan_sha256)
    else:
        scheduled.append((input_plan,INTAKE_REPO_PATH,None))
    plan["evidence"] = evidence
    plan["support_files"] = support
    # Every inherited control/evidence member must still match before any write.
    for item in base["evidence"] + base["support_files"]:
        checked_file(at(repo,item["path"]),item["sha256"],item["bytes"])
    assert plan["runtime"] == base["runtime"] and plan["limits"] == base["limits"]
    assert plan["historical_attempts"] == base["historical_attempts"]
    allowed_changes = {
        "status","native_input","modules","target_order","target_counts","scope",
        "native9_staging","evidence","support_files","branch","proposal_parent_commit",
        "source_restoration_policy","actual_intake_control",
    }
    assert all(plan.get(k) == base.get(k) for k in set(plan) | set(base) if k not in allowed_changes)
    plan_path = at(repo,spec["output_plan_path"])
    assert not os.path.lexists(plan_path)
    # All targets and evidence use new paths; accepted bytes are never replaced.
    out.mkdir(parents=True)
    review_path = out/"STAGING_REVIEW.json"
    record = {
        "schema":"native9-source-staging-review-v1","status":"STAGING_STARTED",
        "base_head":BASE_HEAD,"base_tree":BASE_TREE,"base_plan_sha256":BASE_PLAN_SHA,
        "specification_sha256":args.specification_sha256,
        "helper_sha256":digest(Path(__file__).resolve()),"initial_git_status":before_status,
        "native_input":plan["native_input"],"reused_pairs_bytes_checked":len(bindings),
        "target_order":order,"target_counts":plan["target_counts"],
        "actual_native8_passed_inputs":spec["native8_passed_inputs"],
        "new_d2_intervals":new_intervals,"new_d2_source_indices":202400,
        "accepted_d2_source_intervals":accepted_source_intervals,
        "accepted_d2_source_indices":17088,"metadata_full_partition":[0,219488],
        "first_source_preserved":FIRST_SOURCE_SHA,"private_decisions":793,
        "balanced_joins":593,"source_interval_overlap":False,"import_closure_pass":True,
        "full_range_proof_or_assembly_claimed":False,"HeadRigid7_proved":False,
        "writes":[],"compiler_invoked":False,"checker_invoked":False,
        "intake_invoked":False,"generator_invoked":False,"predicate_evaluated":False,
        "catalog_invoked":False,"git_mutation":False,"source_commit_or_context_created":False,
    }
    atomic_json(review_path,record)
    try:
        def install(src, relative, expected_old=None):
            dst = at(repo, relative)
            data = src.read_bytes()
            expected_new = hashlib.sha256(data).hexdigest()
            assert expected_old is None and not os.path.lexists(dst), relative
            dst.parent.mkdir(parents=True, exist_ok=True)
            with dst.open("xb") as stream:
                stream.write(data)
                stream.flush()
                os.fsync(stream.fileno())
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
        assert all(code == "??" for code, path in after_status)
        for item in base["modules"].values():
            checked_file(at(repo,item["path"]),item["sha256"],item["bytes"])
        record.update(status="STAGED_SOURCE_ONLY_NOT_RUN", source_plan_path=str(plan_path),
                      source_plan_sha256=digest(plan_path), source_plan_bytes=plan_path.stat().st_size,
                      final_git_status=after_status, all_accepted_source_files_preserved=True)
    except BaseException as error:
        record.update(status="STAGING_FAILED_PRESERVED", error=repr(error), traceback=traceback.format_exc())
        raise
    finally:
        atomic_json(review_path, record)
    print(json.dumps({"status": record["status"], "plan": record["source_plan_path"],
                      "plan_sha256": record["source_plan_sha256"], "targets": 200,
                      "reused_pairs": 316, "review": str(review_path),
                      "review_sha256": digest(review_path)}, sort_keys=True))


if __name__ == "__main__":
    main()

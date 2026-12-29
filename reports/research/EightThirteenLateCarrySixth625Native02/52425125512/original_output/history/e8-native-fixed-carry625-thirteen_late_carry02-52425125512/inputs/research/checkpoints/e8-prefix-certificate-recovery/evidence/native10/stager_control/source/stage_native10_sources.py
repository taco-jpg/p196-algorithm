#!/usr/bin/env python3
"""Stage native10 source-only102 targets after actual516 acceptance.
Reuse unchanged generic helpers, controls and resource limits from native9.
Require actual original87ff277-leaf assembly and fixed reviewed D3/D4 sources.
No compiler, checker, intake, generator, catalogue, Git mutation or query runs.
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
LITERAL = "EXACT_RECOVERED_LITERAL_DATA_DEFINITIONS_PENDING_KERNEL"
BASE_PLAN_SHA = "a569a0c9d534558e5f684df8a459d20b6ed85a4f0ec3c54c07d3d11bf30dadfc"
BASE_HEAD = "d55ca0a6bb53d8a209c21dda06c2162e14dba06f"
BASE_TREE = "8bf8ba5de49d21de66a90533af22d440cbd40c33"
ORIGINAL_STAGER_SHA = "76cf0b828f2dcd96675d725dda8a615586fa37c77c3377c5fb1073134ad5c791"
INTAKE_REPO_PATH = "research/ci/e8_prefix_certificate_recovery/intake516_source_pins.json"
STAGER_REPO_PATH = "research/ci/e8_prefix_certificate_recovery/stage_native10_sources.py"
SPEC_REPO_PATH = "research/ci/e8_prefix_certificate_recovery/native10_staging_inputs.json"
PLAN_REPO_PATH = "research/ci/e8_prefix_certificate_recovery/native10_source_pins.json"
EXPECTED_COMPILER = "92c3d35b5bfaa5e0fea413a775d504cf46cd95e1345df61c2274f76779e7e023"
EXPECTED_CHECKER = "4265f596843b1f2e9cce8bcd0a3d2015f1f6dbe4ef578b40fc6489317e2eabf9"
ASSEMBLER_SHA = "87ff37c8fd347728da9c5e016d2a528da7051775412d57c6e14351e577db1be0"
MANIFEST_PREPARER_SHA = "fe805f9022cb85ab146b8ab37238440f2dc170a3acb36e407631d789935179a0"
D2 = "P196.NeutralNineCap.EightBulkDepthTwoProduction"
D2_PREDICATE = "NeutralNineCap.EightBulkDepthTwoProduction.sourceCheck"
ASSEMBLY_NS = "NeutralNineCap.RangeAssemblies.DepthTwoSource"
ASSEMBLY = "P196."+ASSEMBLY_NS
ASSEMBLY_OPTIONS = ["set_option autoImplicit false","set_option Elab.async false","set_option maxRecDepth 1000"]
D3 = "P196.NeutralNineCap.EightBulkDepthChainProduction.Depth3"
D3_PARAMETER = "NeutralNineCap.EightBulkDepthChainProduction.D2Inverse"
D3_IMPORTS = [D3,"P196.NeutralNineCap.RangeAssemblies.DepthTwoRetained"]
D3_OPTIONS = ["set_option autoImplicit false","set_option Elab.async false",
              "set_option maxHeartbeats 12000000","set_option maxRecDepth 1000"]
D3_MANIFEST_SHA = "5b10fd1917153839f9f44d686a7995fc670e9247663dd39814066dfe1812be9c"
D3_GENERATION_SHA = "c95f5f4c97b468e311c1fbd28355126a50d52d75589d54f523c0f9f146cd3ae4"
D3_OUTPUT_REVIEW_SHA = "35dbf6bf61f88acdd7676b9f72ea3fd519c34417541befc542935cc18dcaaa75"
D3_EMITTER_SHA = "28ff06080f18b174e4fa6b664aa23adaf1ee1b4203d649e2611d8c8e985c6af0"
D3_EMITTER_SPEC_SHA = "edf0965343c6641ec9d7142772d16be5e635208b814c78790f1c3dd25bf8cf3d"
FIRST_D3_SHA = "724e662bc8318ef00a36521a2779a2ba95b18497ad9a0dac359f6e8c4dccac91"
HISTORICAL316_MAP_SHA = "ab4639cb504240a75c2d2757cdc4f639beef07b9c4647905a8e97d2419b21324"
HISTORICAL316_PLAN_SHA = "22a4cf82125c1f239e828cc0efcf4a8ca9c2e3419a4efa7d2c2e40ce41254d9f"
HISTORICAL316_RECEIPT_SHA = "4ad88619ed2060557bc2d9581ba8f8128b0fda772c07ab208bb56215a7635a06"
COVERAGE = "P196.NeutralNineCap.DepthThreeCoverage"
COVERAGE_SHA = "92482b223e12e1b31eb2c39e8081f87a7d4ad8cb09b8813100a551ecef41e826"
COVERAGE_REVIEW_SHA = "94cebe79593f001173738230e7c6e607db95f0e7b1327577dc5f84aa58912efc"
COVERAGE_OPTIONS = ["set_option autoImplicit false","set_option Elab.async false",
                    "set_option maxHeartbeats 3000000","set_option maxRecDepth 1000"]
DATA4 = "P196.NeutralNineCap.RankDataRecovered.Depth4"
TREE4 = "P196.NeutralNineCap.RetainedTreeRecovered.Depth4"
PRODUCTION4 = "P196.NeutralNineCap.EightBulkDepthChainProduction.Depth4"
DATA4_SHA = "f29801e379f6037f3637261ce46ace0055018fdd730252d5dbf0e2e954912c1a"
D4_SOURCES = {
    DATA4:(DATA4_SHA,2360740),
    TREE4:("090b257aee4ee528767279f6f1441d9721ad6e321d8979563c993517e47ac57f",750760),
    PRODUCTION4:("100d226a5b260c9a29a746599762c9a55bbc9ca92c0a7c7218a98cd8678e62b7",2808),
}
D4_SCOPE_SHA = "ffea0829a2a0317a4a40e67d51e5608f6a153ac5cb3bea0afab16f197ed52d6f"
D4_REVIEW_SHA = "cdbc0c2ef9864f41c7810bf683d7fd146202ae1c27f3d5cea2de6e989a0708f7"
LITERAL_PRODUCER_SHA = "4745656a701453b2f137d69e1e0cb538318c4c7cd1caa9d20c7b8d1f797562b2"
LITERAL_RECOVERY_FILES_SHA = "1e9399b74894f91f51fa95674b8948d85c8bccab0f8827c15c9313fd1dcfb420"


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
    ap.add_argument("--intake", required=True, help="The actual recovered516-pair intake; no synthetic receipt.")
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
    assert spec["schema"] == "e8-native10-source-staging-inputs-v1"
    assert spec["stager_sha256"] == digest(Path(__file__).resolve())
    assert spec["expected_repo_head"] == BASE_HEAD
    assert spec["expected_repo_tree"] == BASE_TREE
    assert git(repo, "rev-parse", "HEAD").decode().strip() == BASE_HEAD
    assert git(repo, "rev-parse", "HEAD^{tree}").decode().strip() == BASE_TREE
    before_status = status(repo)
    assert all(code == "??" and path == INTAKE_REPO_PATH for code, path in before_status)
    base_item = spec["base_plan"]
    assert base_item == {
        "path": "research/ci/e8_prefix_certificate_recovery/native9_source_pins.json",
        "sha256": BASE_PLAN_SHA, "bytes": 450256,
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
        "pairs": 516, "source_plan_sha256": args.input_plan_sha256,
        "intake_receipt_sha256": args.intake_receipt_sha256, "modules_sha256": args.modules_sha256,
    }
    input_plan = checked_file(at(intake, "source_pins.json"), args.input_plan_sha256)
    receipt_path = checked_file(at(intake, args.intake_receipt_relative), args.intake_receipt_sha256)
    map_path = checked_file(at(intake, "modules.json"), args.modules_sha256)
    input_record = read_json(input_plan)
    receipt = read_json(receipt_path)
    bindings = read_json(map_path)
    assert len(bindings) == receipt["pairs"] == spec["expected_reused_pairs"] == 516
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
    assert spec["native9_passed_inputs"] == base["target_order"] and len(base["target_order"]) == 200
    for name in spec["native9_passed_inputs"]:
        item = base["modules"][name]
        assert name in bindings and bindings[name]["source_sha256"] == item["sha256"]
        checked_file(at(repo, item["path"]), item["sha256"], item["bytes"])
    assert spec["source_prefix"] == "research/checkpoints/e8-prefix-certificate-recovery/sources"
    assert spec["evidence_prefix"] == "research/checkpoints/e8-prefix-certificate-recovery/evidence/native10"
    assert spec["output_plan_path"] == PLAN_REPO_PATH
    assert spec["expected_target_count"] == 102 and spec["expected_endpoint_count"] == 107
    assert spec["expected_category_order"] == [
        {"category":"d2_grouped_assembly","modules":21,"endpoints":22},
        {"category":"depth3_coverage","modules":1,"endpoints":1},
        {"category":"d3_source","modules":77,"endpoints":77},
        {"category":"depth4_literal","modules":1,"endpoints":0},
        {"category":"depth4_tree","modules":1,"endpoints":5},
        {"category":"depth4_production","modules":1,"endpoints":2},
    ]
    # The inherited single-valid parser is unchanged. This separate resolver is
    # limited to the other pinned native10 forms, each with one explicit namespace.
    def scoped_endpoints(text, expected, literal=False):
        ns = re.findall(r"^\s*namespace\s+([A-Za-z0-9_.]+)\s*$", text, re.M)
        ends = re.findall(r"^\s*end\s+([A-Za-z0-9_.]+)\s*$", text, re.M)
        assert len(ns) == 1 and ends == ns
        active, resolved = None, []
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
                name = printed[1] if "." in printed[1] else active+"."+printed[1]
                assert name.startswith(active+".")
                assert re.fullmatch(r"[A-Za-z_][A-Za-z0-9_]*",name[len(active)+1:])
                resolved.append(name)
            elif re.match(r"^\s*#print\b",line):
                raise ValueError("Unsupported endpoint print")
        assert active is None and resolved == expected
        assert len(set(resolved)) == len(resolved)
        assert (len(resolved) == 0) is literal

    # The actual original87ff output must bind all277 passed leaves and the SAME
    # common516 intake. No assembler or intake helper is invoked by this stager.
    a = spec["assembly"]
    checked_file(listed[a["assembler_source"]], ASSEMBLER_SHA, 26866)
    checked_file(listed[a["manifest_builder_source"]], MANIFEST_PREPARER_SHA)
    am_path, ar_path = listed[a["input_manifest"]], listed[a["source_manifest"]]
    build_receipt_path = listed[a["manifest_build_receipt"]]
    built = read_json(build_receipt_path)
    assert built["schema"] == "e8-complete-d2-passed-manifest-preparation-v1"
    assert built["status"] == "ACTUAL277_ACCEPTED_LEAVES_BOUND_ASSEMBLER_NOT_RUN"
    assert built["producer_sha256"] == MANIFEST_PREPARER_SHA and built["assembler_sha256"] == ASSEMBLER_SHA
    assert built["manifest_sha256"] == digest(am_path) and built["manifest_bytes"] == am_path.stat().st_size
    assert built["leaf_count"] == 277 and built["common_intake_pairs"] == 516
    assert all(built[k] == 0 for k in ("assembler_invocations","intake_invocations",
                                      "compiler_or_checker_calls","predicate_or_graph_queries"))
    am, ar = read_json(am_path), read_json(ar_path)
    assert am["schema"] == "e8-validrange-passed-leaves-v1"
    assert am["profile"] == "depth2_source" and am["predicate"] == D2_PREDICATE
    assert am["total"] == 219488 and am["parameter"] is None and am["namespace"] == ASSEMBLY_NS
    accepted = am["accepted"]
    assert accepted["pairs"] == 516 and accepted["source_plan_sha256"] == args.input_plan_sha256
    assert accepted["receipt_sha256"] == args.intake_receipt_sha256
    assert accepted["modules_sha256"] == args.modules_sha256
    assert accepted["helper"]["sha256"] == base["intake_sha256"]
    assert accepted["helper"]["path"] == base["intake_path"]
    assert am["predicate_source_sha256"] == bindings[D2]["source_sha256"]
    assert am["predicate_object_sha256"] == bindings[D2]["object_sha256"]
    assert ar["schema"] == "e8-validrange-grouped-assembly-source-v1"
    assert ar["status"] == "SOURCE_READY_NOT_COMPILED" and ar["generator_sha256"] == ASSEMBLER_SHA
    assert ar["input_manifest_sha256"] == digest(am_path)
    assert ar["accepted_intake_helper_sha256"] == base["intake_sha256"]
    assert all(ar[k] == am[k] for k in ("profile","predicate","parameter","total"))
    assert ar["leaf_count"] == 277 and ar["join_count"] == len(ar["join_tree"]) == 276
    assert ar["max_certificate_imports_per_module"] == 16
    assert ar["max_total_imports_per_module"] <= 18 and ar["max_local_join_depth"] <= 4
    assert ar["support_imports"] == ["P196.PackedRankData",D2]
    assert all(ar[k] == 0 for k in ("predicate_evaluations","compiler_invocations","checker_invocations","graph_queries"))
    leaves, leaf_by_module, cursor = am["leaves"], {}, 0
    assert len(leaves) == 277
    for ordinal,leaf in enumerate(leaves):
        name,lo,count = leaf["module"],leaf["start"],leaf["count"]
        assert type(lo) is int and type(count) is int and count > 0
        assert lo == cursor and lo+count <= 219488
        assert name == f"P196.NeutralNineCap.DepthTwoProduction.Source{lo:06d}Count{count:06d}"
        assert name in bindings and name not in leaf_by_module
        b = bindings[name]
        assert leaf["source_sha256"] == b["source_sha256"] and leaf["object_sha256"] == b["object_sha256"]
        assert leaf["endpoint"] == name[5:]+".valid" and leaf["endpoint"] in b["endpoints"]
        assert leaf["predicate"] == D2_PREDICATE and leaf["parameter"] is None
        assert leaf["receipt"]["sha256"] == b["provenance"]["target_receipt_sha256"]
        assert leaf["master"]["sha256"] == b["provenance"]["master_sha256"]
        assert b["provenance"]["definition_only"] is False
        leaf_by_module[name] = (ordinal,leaf)
        cursor += count
    assert cursor == 219488
    assert set(leaf_by_module) == {n for n in bindings if re.fullmatch(
        r"P196\.NeutralNineCap\.DepthTwoProduction\.Source\d{6}Count\d{6}",n)}
    assert set(leaf_by_module) <= set(ar["required_pairs"])
    for name,pin in ar["required_pairs"].items():
        assert pin == {"source_sha256":bindings[name]["source_sha256"],
                       "object_sha256":bindings[name]["object_sha256"]}
    units, assembly_order = ar["generated_modules"],ar["target_order"]
    assert len(units) == len(assembly_order) == len(set(assembly_order)) == 21
    assert set(units) == set(assembly_order) and assembly_order[-1] == ASSEMBLY
    records, available, total_joins = [], {}, 0
    for name in assembly_order:
        u = units[name]
        assert u["module"] == name and u["namespace"] == name[5:]
        assert u["status"] == "SOURCE_READY_NOT_COMPILED" and u["final"] is (name == ASSEMBLY)
        ci_list = u["certificate_inputs"]
        assert 1 <= len(ci_list) <= 16 and u["local_join_depth"] <= 4
        position, first, last = u["start"], None, None
        for ci in ci_list:
            assert ci["start"] == position and ci["count"] > 0
            if ci["origin"] == "ACCEPTED_INPUT_LEAF":
                ordinal,leaf = leaf_by_module[ci["module"]]
                assert all(ci[k] == leaf[k] for k in ("start","count","endpoint","source_sha256","object_sha256"))
                assert (ci["first_leaf"],ci["last_leaf_exclusive"],ci["join_depth"]) == (ordinal,ordinal+1,0)
            else:
                assert ci["origin"] == "GENERATED_PREDECESSOR_PENDING_STRICT_GATE"
                p = available[ci["module"]]
                assert ci["endpoint"] == p["endpoints"][0] and ci["source_sha256"] == p["source"]["sha256"]
                assert ci["object_sha256"] is None and ci["requires_prior_full_gate"] is True
                assert all(ci[k] == p[k] for k in ("start","count","first_leaf","last_leaf_exclusive","join_depth"))
            if first is None:
                first = ci["first_leaf"]
            if last is not None:
                assert last == ci["first_leaf"]
            last,position = ci["last_leaf_exclusive"],position+ci["count"]
        assert position == u["start"]+u["count"] and (first,last) == (u["first_leaf"],u["last_leaf_exclusive"])
        assert len(u["joins"]) == len(ci_list)-1
        total_joins += len(u["joins"])
        deps = sorted({"P196.PackedRankData",D2}|{ci["module"] for ci in ci_list})
        eps = [name[5:]+".full_range",name[5:]+".full_fin"] if u["final"] else [name[5:]+".valid"]
        assert u["imports"] == deps and u["endpoints"] == eps and len(deps) <= 18
        assert u["source"]["path"] == name.replace(".","/")+".lean"
        records.append({"module":name,"bundle_path":a["sources_prefix"]+"/"+u["source"]["path"],
            "sha256":u["source"]["sha256"],"bytes":u["source"]["bytes"],"imports":deps,"endpoints":eps,
            "options":ASSEMBLY_OPTIONS,"category":"d2_grouped_assembly",
            "extra":{"range":{"kind":"source_assembly","depth":2,"start":u["start"],"count":u["count"]}},
            "source_scope":"Original87ff symbolic joins of actual277 passed intervals; generated predecessors require their own successful strict gates."})
        available[name] = u
    final = units[ASSEMBLY]
    assert total_joins == 276
    assert (final["start"],final["count"],final["first_leaf"],final["last_leaf_exclusive"]) == (0,219488,0,277)
    assert ar["source"] == final["source"] and ar["endpoints"] == final["endpoints"]

    checked_file(listed[spec["coverage_review"]], COVERAGE_REVIEW_SHA, 5881)
    records.append({"module":COVERAGE,"bundle_path":spec["coverage_source"],
        "sha256":COVERAGE_SHA,"bytes":2095,
        "imports":["P196.NeutralNineCap.EightBulkDomainHierarchy",D3,ASSEMBLY],
        "endpoints":["NeutralNineCap.DepthThreeCoverage.periodic_walk_covered"],
        "options":COVERAGE_OPTIONS,"category":"depth3_coverage","extra":{},
        "source_scope":"Conditional all-time depth3 coverage consuming the pending full D2 assembly; the original positive304*k walk and universal D2Inverse remain."})
    # Fixed reviewed actual emission: no rerendering or predicate evaluation.
    d = spec["d3"]
    manifest_path = checked_file(listed[d["source_manifest"]], D3_MANIFEST_SHA, 142973)
    generation_path = checked_file(listed[d["generation_receipt"]], D3_GENERATION_SHA, 22278)
    checked_file(listed[d["output_review"]], D3_OUTPUT_REVIEW_SHA, 6320)
    checked_file(listed[d["emitter_source"]], D3_EMITTER_SHA, 30998)
    checked_file(listed[d["emitter_specification"]], D3_EMITTER_SPEC_SHA, 4241)
    manifest,generation = read_json(manifest_path),read_json(generation_path)
    assert manifest["schema"] == "e8-native10-complete-d3-uncompiled-source-manifest-v1"
    assert manifest["status"] == "UNCOMPILED_PENDING_ORIGINAL_STRICT_KERNEL_GATE"
    assert generation["status"] == "SOURCE_EMISSION_PASS_NO_PROOF_EXECUTION"
    assert manifest["producer_sha256"] == generation["producer_sha256"] == D3_EMITTER_SHA
    assert manifest["spec_sha256"] == generation["spec_sha256"] == D3_EMITTER_SPEC_SHA
    assert manifest["domain"] == 78964 and manifest["new_gap"] == [320,78708]
    assert manifest["new_module_count"] == generation["new_modules"] == 77
    assert manifest["new_indices"] == generation["new_indices"] == 78388
    assert manifest["private_decisions"] == generation["private_decisions"] == 307
    assert manifest["balanced_joins"] == generation["balanced_joins"] == 230
    assert manifest["public_parameter"] == D3_PARAMETER
    assert manifest["accepted_input_pairs"] == generation["accepted_input_pairs"] == 316
    assert manifest["accepted_input_map_sha256"] == HISTORICAL316_MAP_SHA
    assert manifest["accepted_input_plan_sha256"] == HISTORICAL316_PLAN_SHA
    assert manifest["accepted_input_receipt_sha256"] == HISTORICAL316_RECEIPT_SHA
    assert generation["input_bytes_unchanged"] is True and generation["all_output_members_read_back"] is True
    for field in ("emitter_graph_queries","emitter_intake_calls","emitter_predicate_evaluations",
                  "emitter_proof_calls","emitter_subprocess_or_network_calls","repo_or_workflow_mutations"):
        assert generation[field] == 0
    for field in ("HeadRigid7_proved","full_range_assembly_generated","native9_success_assumed"):
        assert generation[field] is False
    for member in generation["generated_members"]:
        relative = d["generation_prefix"]+"/"+member["path"]
        checked_file(listed[relative],member["sha256"],member["bytes"])
    assert d["source_manifest"] == d["generation_prefix"]+"/sources/manifest.json"
    assert d["generation_receipt"] == d["generation_prefix"]+"/GENERATION_RECEIPT.json"
    prior_d3 = manifest["prior_accepted_blocks"]
    assert [(x["start"],x["count"]) for x in prior_d3] == [(0,64),(64,256),(78708,256)]
    for x in prior_d3:
        b = bindings[x["module"]]
        assert b["source_sha256"] == x["source_sha256"] and b["object_sha256"] == x["object_sha256"]
        assert b["provenance"]["target_receipt_sha256"] == x["original_target_receipt_sha256"]
    new_blocks = manifest["new_blocks"]
    source_records = read_json(listed[d["generation_prefix"]+"/metadata/source_plan_records.json"])
    assert len(new_blocks) == len(source_records) == 77
    d3_intervals,cursor,private_count,join_count = [],320,0,0
    for ordinal,b in enumerate(new_blocks):
        lo,count = b["start"],b["count"]
        assert type(lo) is int and type(count) is int
        assert lo == cursor and count == min(1024,78708-lo)
        assert b["ordinal"] == ordinal and b["kind"] == "source" and b["depth"] == 3
        name = f"P196.NeutralNineCap.DepthChainProduction.Depth3.Source{lo:06d}Count{count:06d}"
        endpoint = name[5:]+".valid"
        assert b["module"] == name and b["theorem"] == endpoint
        assert b["path"] == name.replace(".","/")+".lean"
        assert b["parameter"] == D3_PARAMETER and b["options"] == D3_OPTIONS and b["imports"] == D3_IMPORTS
        assert b["status"] == "UNCOMPILED_PENDING_ORIGINAL_STRICT_KERNEL_GATE"
        assert b["object_sha256"] is None and b["accepted_receipt_sha256"] is None
        private,p = [],lo
        while p < lo+count:
            width = min(256,lo+count-p)
            private.append({"start":p,"count":width})
            p += width
        assert 1 <= len(private) <= 4 and b["private_intervals"] == private
        assert b["private_decision_count"] == len(private) and b["balanced_join_count"] == len(private)-1
        assert b["first_prototype_copied_exactly"] is (ordinal==0)
        assert b["bytes"] <= 4096
        if ordinal == 0:
            assert b["source_sha256"] == FIRST_D3_SHA
        r3 = source_records[ordinal]
        assert r3["module"] == name and r3["path"] == spec["source_prefix"]+"/"+b["path"]
        assert r3["sha256"] == b["source_sha256"] and r3["bytes"] == b["bytes"]
        assert r3["imports"] == D3_IMPORTS and r3["endpoints"] == [endpoint]
        assert r3["classification"] == NEW and r3["new_mathematical_credit"] is True
        assert r3["range"] == {"kind":"source","depth":3,"start":lo,"count":count,"parameter":D3_PARAMETER}
        assert r3["private_intervals"] == private
        records.append({"module":name,"bundle_path":d["generation_prefix"]+"/sources/"+b["path"],
            "sha256":b["source_sha256"],"bytes":b["bytes"],"imports":D3_IMPORTS,"endpoints":[endpoint],
            "options":D3_OPTIONS,"category":"d3_source",
            "extra":{"range":copy.deepcopy(r3["range"]),
                     "private_intervals":private,"public_parameter":D3_PARAMETER,
                     "expanded_public_type":b["expanded_public_type"]},
            "source_scope":r3["source_scope"]})
        d3_intervals.append((lo,lo+count,name))
        cursor += count
        private_count += len(private)
        join_count += len(private)-1
    assert cursor == 78708 and private_count == 307 and join_count == 230

    # The three D4 targets are last so any later failure preserves completed D3.
    s4 = spec["depth4"]
    scope_path = checked_file(listed[s4["scope"]],D4_SCOPE_SHA,8851)
    checked_file(listed[s4["review"]],D4_REVIEW_SHA,5244)
    scope = read_json(scope_path)
    assert scope["status"] == "COMPLETE_SOURCE_METADATA_REVIEWED_NO_GATE_STAGED"
    assert scope["target_order"] == [DATA4,TREE4,PRODUCTION4] and scope["total_endpoint_count"] == 7
    for ordinal,item in enumerate(scope["modules"]):
        name = item["module"]
        expected_sha,expected_size = D4_SOURCES[name]
        assert item["sha256"] == expected_sha and item["bytes"] == expected_size
        assert item["accepted_in_actual316"] is False
        assert item["proposed_tracked_source_path"] == spec["source_prefix"]+"/"+name.replace(".","/")+".lean"
        extra = {}
        if ordinal == 0:
            assert item["classification"] == LITERAL and item["definition_only"] is True
            assert item["new_mathematical_credit"] is False and item["endpoints"] == []
            assert item["literal_evidence"] == {
                "mathematical_endpoint_count":0,"producer_sha256":LITERAL_PRODUCER_SHA,
                "recovery_files_sha256":LITERAL_RECOVERY_FILES_SHA,"source_sha256":DATA4_SHA}
            extra["literal_evidence"] = item["literal_evidence"]
        else:
            assert item["classification"] == NEW and item["definition_only"] is False
            assert item["new_mathematical_credit"] is True
        records.append({"module":name,"bundle_path":s4["sources_prefix"]+"/"+name.replace(".","/")+".lean",
            "sha256":expected_sha,"bytes":expected_size,"imports":item["imports"],"endpoints":item["endpoints"],
            "options":item["options"],"category":["depth4_literal","depth4_tree","depth4_production"][ordinal],
            "extra":extra,"source_scope":[
                "Exact recovered Data4 literal definitions with zero mathematical endpoint credit.",
                "Exact recovered same-tree kept/lookup/rank interfaces; kernel acceptance pending.",
                "New100d source split of original b141 declarations; historical46279 bytes remain unavailable."][ordinal]})
    expected_categories = ["d2_grouped_assembly"]*21+["depth3_coverage"]+["d3_source"]*77+[
        "depth4_literal","depth4_tree","depth4_production"]
    assert len(records) == 102 and [x["category"] for x in records] == expected_categories
    assert sum(len(x["endpoints"]) for x in records) == 107
    modules,sources,order,target_source_relatives = {},[],[],set()
    for x in records:
        name,relative = x["module"],x["bundle_path"]
        assert name not in modules and name not in bindings and relative not in target_source_relatives
        assert re.fullmatch(r"P196(?:\.[A-Za-z0-9_]+)+",name)
        src = checked_file(listed[relative],x["sha256"],x["bytes"])
        text = src.read_text(encoding="utf-8")
        deps,eps = imports(text),x["endpoints"]
        assert deps == x["imports"] and re.findall(r"^set_option .+$",text,re.M) == x["options"]
        literal = x["category"] == "depth4_literal"
        if x["category"] == "d3_source":
            assert printed_endpoints(text) == eps
        else:
            scoped_endpoints(text,eps,literal)
        assert all(dep in bindings or dep in modules for dep in deps if dep.startswith("P196."))
        destination = spec["source_prefix"]+"/"+name.replace(".","/")+".lean"
        assert not os.path.lexists(at(repo,destination))
        item = {"module":name,"path":destination,"sha256":x["sha256"],"bytes":x["bytes"],
            "imports":deps,"endpoints":eps,"classification":LITERAL if literal else NEW,
            "definition_only":literal,"new_mathematical_credit":not literal,
            "options":x["options"],"source_scope":x["source_scope"]}
        assert not set(x["extra"]).intersection(item)
        item.update(x["extra"])
        modules[name] = item
        sources.append((src,destination,None))
        order.append(name)
        target_source_relatives.add(relative)
    assert len(order) == len(set(order)) == len(modules) == 102
    assert not set(order).intersection(bindings)
    if "target_order" in spec:
        assert spec["target_order"] == order

    plan = copy.deepcopy(base)
    plan["status"] = "SOURCE_READY_NOT_RUN"
    plan["native_input"] = {
        "pairs":516,"source_plan_sha256":args.input_plan_sha256,
        "intake_receipt_sha256":args.intake_receipt_sha256,"modules_sha256":args.modules_sha256}
    plan["modules"],plan["target_order"] = modules,order
    plan["target_counts"] = {
        "modules":102,"restoration_modules":0,"new_proof_modules":101,"literal_data_modules":1,
        "printed_endpoints":107,"restored_endpoints":0,"new_endpoints":107}
    plan["branch"] = "e8-native-source/e8-native-0010"
    plan["proposal_parent_commit"] = BASE_HEAD
    plan["source_restoration_policy"]["reused_input_pairs"] = 516
    plan["actual_intake_control"] = {
        "status":receipt["status"],"pairs":516,"intake_source_sha256":base["intake_sha256"],
        "source_plan_sha256":args.input_plan_sha256,"intake_receipt_sha256":args.intake_receipt_sha256,
        "modules_sha256":args.modules_sha256,"compiler_calls":0,"checker_calls":0,"graph_queries":0}
    plan["scope"] = {
        "graph_query":False,"reused_pairs":516,
        "native10":"21 original87ff D2 assemblies, concrete depth3 coverage,77 reviewed D3 sources, then exact Data4/Tree4 and new ProductionDepth4.",
        "d2_actual_accepted_source_leaves":277,"d2_source_domain":219488,
        "d2_assembly_modules_pending":21,"d2_assembly_endpoints_pending":22,
        "depth3_coverage_consumer_pending":True,"d3_accepted_source_indices":576,
        "d3_new_source_modules_pending":77,"d3_new_source_indices_pending":78388,"d3_domain":78964,
        "private_d3_decisions_pending":307,"maximum_private_decision_indices":256,
        "maximum_private_decisions_per_d3_module":4,"maximum_d3_module_indices":1024,
        "depth4_prologue_last":True,"depth4_new_finite_ranges":0,
        "literal_data_mathematical_credit":0,"accepted_sources_repeated":False,
        "normalization_export":False,"full_d2_source_certificate":False,
        "pending_full_d2_range_assembly_included":True,"full_d3_range_assembly_included":False,
        "HeadRigid7_proved":False,"P196_status":"UNDECIDED"}
    plan["native10_staging"] = {
        "specification_sha256":args.specification_sha256,"base_plan_sha256":BASE_PLAN_SHA,
        "original_stager_sha256":ORIGINAL_STAGER_SHA,
        "base_plan_scope_preserved_as_history":base["scope"],
        "base_descriptive_metadata_history":{k:base[k] for k in (
            "branch","proposal_parent_commit","source_restoration_policy","actual_intake_control")},
        "native9_passed_modules_are_inputs":spec["native9_passed_inputs"],
        "assembly_generator_sha256":ASSEMBLER_SHA,"assembly_input_manifest_sha256":digest(am_path),
        "assembly_source_manifest_sha256":digest(ar_path),
        "assembly_manifest_build_receipt_sha256":digest(build_receipt_path),
        "d3_generation_receipt_sha256":D3_GENERATION_SHA,"d3_source_manifest_sha256":D3_MANIFEST_SHA,
        "d3_actual_output_review_sha256":D3_OUTPUT_REVIEW_SHA,
        "coverage_source_sha256":COVERAGE_SHA,"coverage_review_sha256":COVERAGE_REVIEW_SHA,
        "depth4_scope_sha256":D4_SCOPE_SHA,"depth4_review_sha256":D4_REVIEW_SHA,
        "actual_input_receipt_required_unchanged":True,"all_new_targets_uncompiled":True,
        "same_batch_predecessors_require_successful_strict_gates":True}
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
    add_evidence(base_path, spec["evidence_prefix"] + "/original_native9_source_pins.json")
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
        "native10_staging","evidence","support_files","branch","proposal_parent_commit",
        "source_restoration_policy","actual_intake_control",
    }
    assert all(plan.get(k) == base.get(k) for k in set(plan) | set(base) if k not in allowed_changes)
    plan_path = at(repo,spec["output_plan_path"])
    assert not os.path.lexists(plan_path)
    # All targets and evidence use new paths; accepted bytes are never replaced.
    out.mkdir(parents=True)
    review_path = out/"STAGING_REVIEW.json"
    record = {
        "schema":"native10-source-staging-review-v1","status":"STAGING_STARTED",
        "base_head":BASE_HEAD,"base_tree":BASE_TREE,"base_plan_sha256":BASE_PLAN_SHA,
        "specification_sha256":args.specification_sha256,
        "helper_sha256":digest(Path(__file__).resolve()),"initial_git_status":before_status,
        "native_input":plan["native_input"],"reused_pairs_bytes_checked":len(bindings),
        "target_order":order,"target_counts":plan["target_counts"],
        "actual_native9_passed_inputs":spec["native9_passed_inputs"],
        "category_order":spec["expected_category_order"],
        "assembly_input_manifest_sha256":digest(am_path),"assembly_source_manifest_sha256":digest(ar_path),
        "actual_d2_accepted_leaf_count":277,"assembly_pending_module_count":21,
        "d3_generation_receipt_sha256":D3_GENERATION_SHA,"d3_source_manifest_sha256":D3_MANIFEST_SHA,
        "new_d3_intervals":d3_intervals,"new_d3_source_indices":78388,
        "d3_private_decisions":307,"d3_balanced_joins":230,
        "coverage_source_sha256":COVERAGE_SHA,"depth4_scope_sha256":D4_SCOPE_SHA,
        "depth4_prologue_last":True,"literal_mathematical_endpoint_credit":0,
        "source_interval_overlap":False,"import_closure_pass":True,
        "same_batch_imports_require_predecessor_gate_acceptance":True,
        "full_d2_range_assembly_acceptance_claimed":False,"HeadRigid7_proved":False,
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
                      "plan_sha256": record["source_plan_sha256"], "targets": 102,
                      "reused_pairs": 516, "review": str(review_path),
                      "review_sha256": digest(review_path)}, sort_keys=True))


if __name__ == "__main__":
    main()

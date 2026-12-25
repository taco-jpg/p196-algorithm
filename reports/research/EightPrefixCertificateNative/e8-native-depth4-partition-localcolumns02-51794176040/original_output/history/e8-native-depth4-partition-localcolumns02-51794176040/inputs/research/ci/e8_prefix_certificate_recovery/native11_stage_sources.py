#!/usr/bin/env python3
"""Stage the fixed native11 literal foundation from original actual615 inputs.
Source-only staging: no helper import, intake, assembler, predicate or proof.
Preserve original99 acceptance and failed f298; use reviewed12a/ded with b00 input.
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
BASE_PLAN_SHA = "bc9288f6ef2522e5672ebb4e11ad4350bde30eb3befd80664254080687169f4d"
BASE_HEAD = "daff4c8869d7e5b08a2a485dac6af5411666ae6c"
BASE_TREE = "17ff1810635afe75b270c3bfdd1bf8fa20f89205"
BASE_BUNDLE_SHA = "026a4b22525b94526560560b060ef2f055cfe36803780caf76c06caf3ac1dd41"
ORIGINAL_STAGER_SHA = "a19a753e3ef46e01f5564e876ffca43795267f590528d48ce80a4711f4ff463f"
B9_SHA = "b9fc2db1abbc97cfcd95569bd1981a8cb8ca8692d625b43df3d1703b0fedcbc5"
B00_SHA = "b00ded0f016cd8bf14b60db3b61597580caf707e00c4d7cff387ed5b037edd4d"
UTILITY_SHA = "3207a1388235d7cb4f44a6e573226b261992a640b61e5eb9d2bf7cadae0940a9"
EXPECTED_COMPILER = "92c3d35b5bfaa5e0fea413a775d504cf46cd95e1345df61c2274f76779e7e023"
EXPECTED_CHECKER = "4265f596843b1f2e9cce8bcd0a3d2015f1f6dbe4ef578b40fc6489317e2eabf9"
INTAKE_STATUS = "EXACT_SOURCE_BOUND_PASSED_TARGETS_RESTORED_NO_PROOF_EXECUTION"
ASSEMBLER_SHA = "87ff37c8fd347728da9c5e016d2a528da7051775412d57c6e14351e577db1be0"
MANIFEST_PREPARER_SHA = "bba58160d41980c0edcd7f5cc00737fda22f5a2886e123e257e936c379b4b30b"
D3_EXPECTATIONS_SHA = "1ce26c6fb2a108c71ae996cbd9bc50695bcc9515afa675154a4b1a410cf60fd2"
D4_INVENTORY_SHA = "62660ad9f48c10f7798314532e68098725a9495ebbf1a5e13e2f36388f360590"
D3 = "P196.NeutralNineCap.EightBulkDepthChainProduction.Depth3"
D4 = "P196.NeutralNineCap.EightBulkDepthChainProduction.Depth4"
D3_SHA = "8fad50294bb2d515c5ee19a22b3d89be8beef2a9365893bca960ddc37c5622f4"
D4_SHA = "100d226a5b260c9a29a746599762c9a55bbc9ca92c0a7c7218a98cd8678e62b7"
PARAMETER = "NeutralNineCap.EightBulkDepthChainProduction.D2Inverse"
D3_PREDICATE = "NeutralNineCap.EightBulkDepthChainProduction.sourceCheck3"
D4_PREDICATE = "NeutralNineCap.EightBulkDepthChainProduction.sourceCheck4"
ASSEMBLY_NS = "NeutralNineCap.RangeAssemblies.DepthThreeSource"
ASSEMBLY = "P196."+ASSEMBLY_NS
RETAINED = "P196.NeutralNineCap.RangeAssemblies.DepthTwoRetained"
ASSEMBLY_OPTIONS = ["set_option autoImplicit false","set_option Elab.async false","set_option maxRecDepth 1000"]
LEAF_OPTIONS = ["set_option autoImplicit false","set_option Elab.async false",
                "set_option maxHeartbeats 12000000","set_option maxRecDepth 1000"]
CI = "research/ci/e8_prefix_certificate_recovery/"
SOURCE_PREFIX = "research/checkpoints/e8-prefix-certificate-recovery/sources"
EVIDENCE_PREFIX = "research/checkpoints/e8-prefix-certificate-recovery/evidence/"


LITERAL = "EXACT_RECOVERED_LITERAL_DATA_DEFINITIONS_PENDING_KERNEL"
NEW_GATE_SHA = "12a5326f29ee58194a72b9a645ca30c71a52eb0be90715d247b8e8db3ce41664"
NEW_GATE_PATH = "research/ci/e8_prefix_certificate_recovery/gate_native_depth4_partition_v2.py"
RESULT_INTAKE_SHA = "ded8884e6c73219c715f4fd0203c4ef704f69279fe76c17ae2c4673ff852c556"
RESULT_INTAKE_PATH = "research/ci/e8_prefix_certificate_recovery/intake_native_depth4_partition_v2.py"
CONTROL_REVIEW_SHA = "6cea43c4812f477e989e475c4489d0051f0d4cb82c46c7442f6998663432a8b3"
CONTROL_PACKET_SHA = "45957d3486ee23334fecaceb7234b61b140c3e21d3412389429ac472b51c1312"
PROFILE_SHA = "420f87c59d810c93ee1151a98917c083d69365586995498754c1eefa31a470e6"
CANDIDATES_SHA = "642051117a35152b37b6eb1cb36602ebc1fa4302c5093b42f6537031c1426885"
EMITTED_FILES_SHA = "ca757eee2da43c4f613269af0958c3759791db7dd5276271f8577edf5ef5f3a0"
ORIGINAL_DATA4_SHA = "f29801e379f6037f3637261ce46ace0055018fdd730252d5dbf0e2e954912c1a"
FACADE_SHA = "e8a010e959f5c64dc5e26dcc1561ef003364e8eb0a3a1b06461e1f926b31243f"
DATA4 = "P196.NeutralNineCap.RankDataRecovered.Depth4"
CHUNKS = "P196.NeutralNineCap.RankDataRecovered.Depth4LiteralChunks."
TREE4 = "P196.NeutralNineCap.RetainedTreeRecovered.Depth4"
TREE4_SHA = "090b257aee4ee528767279f6f1441d9721ad6e321d8979563c993517e47ac57f"
PARTITION_EVIDENCE_PREFIX = "research/ci/e8_prefix_certificate_recovery/depth4_literal_partition_v1/"
INPUT_PLAN_SHA = "becd910aacde9e42e8d50095a0ea4f68c898116790cd6d4de2e0d62292279a70"
INPUT_RECEIPT_SHA = "a5429fb6976d464acd6d594f43f53a466dbb45988b36e272b10069d09992d48e"
INPUT_MODULES_SHA = "5924819c47e00376677b0a242f183a72d2ab2a03f645a00d88ba8cbaf2b8f6ae"
NATIVE10_MASTER_SHA = "c90d510cfc54c244e3a36908902c0cf62e638ce382e589be83452e1cae2ea57a"
NATIVE10_MANIFEST_SHA = "c1faa0e4db3cc30610ef12356cc772049af81db7480224e348167a1b891aed7e"
NATIVE10_FAILED_RECEIPT_SHA = "db0d4e2cd8e1499e32713320d998834b5a4f989f88ae5f57cac42980682604dc"
LITERAL_OPTIONS = ["set_option autoImplicit false","set_option Elab.async false","set_option maxRecDepth 10000"]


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


def native10_anchor(spec, listed, base, bindings, intake):
    """Bind the actual failed native10 master and its complete99 accepted prefix."""
    a = spec["native10_anchor"]
    ip, rp, mp, xp = (listed[a[k]] for k in ("input_plan","receipt","modules","execution"))
    checked_file(ip,INPUT_PLAN_SHA,47666)
    checked_file(rp,INPUT_RECEIPT_SHA,488785)
    checked_file(mp,INPUT_MODULES_SHA,1788830)
    checked_file(xp,NATIVE10_MASTER_SHA,3854002)
    manifest_path = checked_file(listed[a["gate_manifest"]],NATIVE10_MANIFEST_SHA,345767)
    failed_receipt_path = checked_file(listed[a["failed_target_receipt"]],NATIVE10_FAILED_RECEIPT_SHA,24373)
    plan, receipt, modules, master = (read_json(x) for x in (ip,rp,mp,xp))
    artifact = plan["transport_artifact"]
    assert plan["intake_sha256"] == B00_SHA and plan["utility_sha256"] == UTILITY_SHA
    assert receipt["status"] == INTAKE_STATUS and receipt["artifact"] == artifact
    assert receipt["source_plan_sha256"] == digest(ip) and receipt["modules_sha256"] == digest(mp)
    assert all(receipt[k] == 0 for k in ("compilers_invoked","checkers_invoked","graph_queries_invoked"))
    assert artifact["source_commit"] == BASE_HEAD and artifact["source_tree"] == BASE_TREE
    assert artifact["source_plan_sha256"] == BASE_PLAN_SHA
    assert artifact["native_source_packet"]["bundle_sha256"] == BASE_BUNDLE_SHA
    assert artifact["execution_sha256"] == digest(xp)
    assert artifact["gate_manifest_sha256"] == digest(manifest_path)
    assert master["schema"] == "e8-native-prefix-certificate-gate-v1"
    assert master["source_commit"] == BASE_HEAD and master["source_tree"] == BASE_TREE
    assert master["source_plan_sha256"] == BASE_PLAN_SHA
    assert master["status"] == master["proof_gate_status"] == artifact["master_status"] == "failed"
    full_order = base["target_order"]
    assert len(full_order) == len(set(full_order)) == len(base["modules"]) == 102
    assert sum(len(x["endpoints"]) for x in base["modules"].values()) == 107
    order = full_order[:99]
    assert full_order[99:] == [DATA4,TREE4,D4]
    assert master["completed_targets"] == artifact["accepted_target_order"] == order
    assert list(master["targets"]) == full_order[:100]
    assert master["blocked_targets"] == full_order[100:] == [TREE4,D4]
    assert set(artifact["accepted_targets"]) == set(order)
    failed = read_json(failed_receipt_path)
    assert failed == master["targets"][DATA4]
    assert failed["module"] == DATA4 and failed["source_sha256"] == ORIGINAL_DATA4_SHA
    assert failed["status"] == "failed" and failed["stage"] == "strict_compile"
    assert failed["endpoints"] == [] and failed["completed_predecessors"] == order
    assert failed["build"]["status"] == "failed" and failed["build"]["exit_code"] == -9
    assert failed["build"]["wall_timeout"] is False and failed["build"]["cpu_limit_seconds"] == 1200
    assert failed["build"]["log_sha256"] == hashlib.sha256(b"").hexdigest()
    assert all(k not in failed for k in ("object_sha256","replay","audit","axiom_audit"))
    assert master["new_source_bindings"] == base["modules"]
    assert master["native_input_contract"] == base["native_input"]
    for ak,pk in (("baseline_source_plan_sha256","source_plan_sha256"),
                  ("baseline_intake_receipt_sha256","intake_receipt_sha256"),
                  ("baseline_modules_sha256","modules_sha256"),
                  ("baseline_pair_count","pairs")):
        assert artifact[ak] == base["native_input"][pk]
    previous = master["verified_import_bindings"]
    assert len(previous) == base["native_input"]["pairs"] == 516
    assert set(modules) == set(previous) | set(order) and not set(previous).intersection(order)
    assert all(modules[k] == v for k,v in previous.items())
    assert receipt["pairs"] == len(modules) == artifact["accepted_pair_count"] == 615
    assert receipt["accepted_target_count"] == len(order) == 99
    assert receipt["reused_existing_pair_count"] == len(previous) == 516
    assert receipt["parent_master_status"] == master["status"] == "failed"
    assert all(name not in modules for name in (DATA4,TREE4,D4))
    for name in order:
        item, got, target, wanted = base["modules"][name],modules[name],master["targets"][name],artifact["accepted_targets"][name]
        assert got["source_sha256"] == item["sha256"] == target["source_sha256"] == wanted["source_sha256"]
        assert got["object_sha256"] == target["object_sha256"] == wanted["object_sha256"]
        assert got["imports"] == item["imports"] and got["endpoints"] == item["endpoints"]
        assert target["status"] == "passed" and target["stage"] == "complete"
        pv = got["provenance"]
        assert pv["source_commit"] == BASE_HEAD and pv["source_tree"] == BASE_TREE
        assert pv["master_sha256"] == digest(xp) and pv["target_receipt_sha256"] == wanted["receipt_sha256"]
        assert pv["original_source_binding"] == item
    assert all(bindings.get(name) == value for name,value in modules.items())
    # Retain the original serial ancestry check. The fixed actual615 receipt is
    # the required root; no fabricated all102 result or future parent is admitted.
    root, seen, trail = intake, set(), []
    for _ in range(64):
        pp = at(root,"source_pins.json")
        rr = at(root,"intake_receipt.json")
        mm = at(root,"modules.json")
        plan_here, receipt_here = read_json(pp),read_json(rr)
        hs = (digest(pp),digest(rr),digest(mm))
        assert hs[1] not in seen
        seen.add(hs[1])
        assert plan_here["intake_sha256"] == B00_SHA and plan_here["utility_sha256"] == UTILITY_SHA
        assert receipt_here["status"] == INTAKE_STATUS and receipt_here["artifact"] == plan_here["transport_artifact"]
        assert receipt_here["source_plan_sha256"] == hs[0] and receipt_here["modules_sha256"] == hs[2]
        trail.append({"source_plan_sha256":hs[0],"receipt_sha256":hs[1],"modules_sha256":hs[2],"pairs":receipt_here["pairs"]})
        if hs[1] == digest(rp):
            assert hs == (digest(ip),digest(rp),digest(mp))
            assert plan_here == plan and receipt_here == receipt
            return {"anchor":trail[-1],"original_target_order":order,"ancestry":trail,
                "original_planned_target_order":full_order,"original_failed_target":DATA4,
                "original_blocked_targets":[TREE4,D4],"original_master_sha256":digest(xp),
                "original_gate_manifest_sha256":digest(manifest_path),
                "original_failed_target_receipt_sha256":digest(failed_receipt_path)}
        art = plan_here["transport_artifact"]
        parent = at(root,"parent_intake")
        assert parent.is_dir() and not parent.is_symlink()
        checked_file(at(parent,"source_pins.json"),art["baseline_source_plan_sha256"])
        checked_file(at(parent,"intake_receipt.json"),art["baseline_intake_receipt_sha256"])
        checked_file(at(parent,"modules.json"),art["baseline_modules_sha256"])
        assert receipt_here["parent_intake_receipt_sha256"] == art["baseline_intake_receipt_sha256"]
        parent_receipt = read_json(at(parent,"intake_receipt.json"))
        assert receipt_here["chain_length"] == parent_receipt.get("chain_length",0)+1
        root = parent
    raise ValueError("Actual native10 ancestor not reached within original64 bound")

def assembly_records(spec, listed, bindings, ancestry):
    """Consume actual bba/87ff files; never import or invoke either producer."""
    a = spec["assembly"]
    checked_file(listed[a["assembler_source"]], ASSEMBLER_SHA, 26866)
    checked_file(listed[a["manifest_builder_source"]], MANIFEST_PREPARER_SHA, 11620)
    expected_path = checked_file(listed[a["expected_leaves"]],D3_EXPECTATIONS_SHA,60079)
    expected = read_json(expected_path)
    am_path, ar_path = listed[a["input_manifest"]], listed[a["source_manifest"]]
    build_receipt_path = listed[a["manifest_build_receipt"]]
    built = read_json(build_receipt_path)
    assert built["schema"] == "e8-complete-d3-passed-manifest-preparation-v1"
    assert built["status"] == "ACTUAL80_ACCEPTED_LEAVES_BOUND_ASSEMBLER_NOT_RUN"
    assert built["producer_sha256"] == MANIFEST_PREPARER_SHA and built["assembler_sha256"] == ASSEMBLER_SHA
    assert built["manifest_sha256"] == digest(am_path) and built["manifest_bytes"] == am_path.stat().st_size
    assert built["leaf_count"] == 80 and built["expected_sources_sha256"] == D3_EXPECTATIONS_SHA
    assert all(built[k] == 0 for k in ("assembler_invocations","intake_invocations",
                                      "compiler_or_checker_calls","predicate_or_graph_queries"))
    am, ar = read_json(am_path), read_json(ar_path)
    assert am["schema"] == "e8-validrange-passed-leaves-v1"
    assert am["profile"] == "depth3_source" and am["predicate"] == D3_PREDICATE
    assert am["total"] == 78964 and am["parameter"] == PARAMETER and am["namespace"] == ASSEMBLY_NS
    accepted = am["accepted"]
    accepted_tuple = {k:accepted[k] for k in ("pairs","source_plan_sha256","receipt_sha256","modules_sha256")}
    assert accepted_tuple in ancestry
    assert built["common_intake_pairs"] == accepted["pairs"]
    assert accepted["helper"]["sha256"] == B00_SHA
    assert accepted["helper"]["path"] == spec["controls"]["intake_path"]
    assert am["predicate_source_sha256"] == bindings[D3]["source_sha256"]
    assert am["predicate_object_sha256"] == bindings[D3]["object_sha256"]
    assert ar["schema"] == "e8-validrange-grouped-assembly-source-v1"
    assert ar["status"] == "SOURCE_READY_NOT_COMPILED" and ar["generator_sha256"] == ASSEMBLER_SHA
    assert ar["input_manifest_sha256"] == digest(am_path)
    assert ar["accepted_intake_helper_sha256"] == B00_SHA
    assert all(ar[k] == am[k] for k in ("profile","predicate","parameter","total"))
    assert ar["leaf_count"] == 80 and ar["join_count"] == len(ar["join_tree"]) == 79
    assert ar["max_certificate_imports_per_module"] == 16
    assert ar["max_total_imports_per_module"] <= 18 and ar["max_local_join_depth"] <= 4
    assert ar["support_imports"] == ["P196.PackedRankData",D3]
    assert all(ar[k] == 0 for k in ("predicate_evaluations","compiler_invocations","checker_invocations","graph_queries"))
    leaves, leaf_by_module, cursor = am["leaves"], {}, 0
    assert len(leaves) == 80
    for ordinal,leaf in enumerate(leaves):
        name,lo,count = leaf["module"],leaf["start"],leaf["count"]
        assert type(lo) is int and type(count) is int and count > 0
        assert lo == cursor and lo+count <= 78964
        assert name == f"P196.NeutralNineCap.DepthChainProduction.Depth3.Source{lo:06d}Count{count:06d}"
        assert name in bindings and name not in leaf_by_module
        e = expected["leaves"][ordinal]
        assert all(leaf[k] == e[k] for k in ("module","start","count","source_sha256","endpoint","parameter"))
        b = bindings[name]
        assert leaf["source_sha256"] == b["source_sha256"] and leaf["object_sha256"] == b["object_sha256"]
        assert leaf["endpoint"] == name[5:]+".valid" and leaf["endpoint"] in b["endpoints"]
        assert leaf["predicate"] == D3_PREDICATE and leaf["parameter"] == PARAMETER
        assert leaf["receipt"]["sha256"] == b["provenance"]["target_receipt_sha256"]
        assert leaf["master"]["sha256"] == b["provenance"]["master_sha256"]
        assert b["provenance"]["definition_only"] is False
        leaf_by_module[name] = (ordinal,leaf)
        cursor += count
    assert cursor == 78964
    assert set(leaf_by_module) == {n for n in bindings if re.fullmatch(
        r"P196\.NeutralNineCap\.DepthChainProduction\.Depth3\.Source\d{6}Count\d{6}",n)}
    assert set(leaf_by_module) <= set(ar["required_pairs"])
    for name,pin in ar["required_pairs"].items():
        assert pin == {"source_sha256":bindings[name]["source_sha256"],
                       "object_sha256":bindings[name]["object_sha256"]}
    units, assembly_order = ar["generated_modules"],ar["target_order"]
    assert len(units) == len(assembly_order) == len(set(assembly_order)) == 6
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
        deps = sorted({"P196.PackedRankData",D3}|{ci["module"] for ci in ci_list})
        eps = [name[5:]+".full_range",name[5:]+".full_fin"] if u["final"] else [name[5:]+".valid"]
        assert u["imports"] == deps and u["endpoints"] == eps and len(deps) <= 18
        assert u["source"]["path"] == name.replace(".","/")+".lean"
        records.append({"module":name,"bundle_path":a["sources_prefix"]+"/"+u["source"]["path"],
            "sha256":u["source"]["sha256"],"bytes":u["source"]["bytes"],"imports":deps,"endpoints":eps,
            "options":ASSEMBLY_OPTIONS,"category":"d3_grouped_assembly",
            "extra":{"range":{"kind":"source_assembly","depth":3,"start":u["start"],"count":u["count"],"parameter":PARAMETER}},
            "source_scope":"Original87ff symbolic joins of actual80 passed D3 intervals with the same universal D2Inverse; generated predecessors require their own successful strict gates."})
        available[name] = u
    final = units[ASSEMBLY]
    assert total_joins == 79
    assert (final["start"],final["count"],final["first_leaf"],final["last_leaf_exclusive"]) == (0,78964,0,80)
    assert ar["source"] == final["source"] and ar["endpoints"] == final["endpoints"]

    assert expected["leaf_count"] == 80 and len(expected["leaves"]) == 80
    assert expected["profile"] == "depth3_source" and expected["total"] == 78964
    assert expected["predicate"] == D3_PREDICATE and expected["parameter"] == PARAMETER
    assert sum(len(x["endpoints"]) for x in records) == 7
    return records, {"input_manifest_sha256":digest(am_path),
                     "source_manifest_sha256":digest(ar_path),
                     "manifest_build_receipt_sha256":digest(build_receipt_path),
                     "accepted_tuple":accepted_tuple,"target_order":assembly_order}


def literal_records(spec, listed, base):
    """Read the exact reviewed partition packet; never import its transformer."""
    p = spec["literal_partition"]
    profile_path = checked_file(listed[p["fixed_profile"]], PROFILE_SHA, 2333)
    profile = read_json(profile_path)
    assert profile["schema"] == "e8-fixed-depth4-partitioned-literal-profile-v1"
    assert profile["literal_module_count"] == 23 and profile["mathematical_endpoint_count"] == 0
    assert profile["original_source_sha256"] == ORIGINAL_DATA4_SHA
    assert set(p["profile_evidence_files"]) == set(profile["files"])
    fixed_evidence = []
    for name, descriptor in profile["files"].items():
        assert descriptor["path"] == PARTITION_EVIDENCE_PREFIX + name
        src = checked_file(listed[p["profile_evidence_files"][name]], descriptor["sha256"], descriptor["bytes"])
        fixed_evidence.append((src, copy.deepcopy(descriptor)))
    checked_file(listed[spec["control_pair_review"]], CONTROL_REVIEW_SHA, 3530)
    candidates_path = checked_file(listed[p["profile_evidence_files"]["candidate_modules.json"]], CANDIDATES_SHA, 45004)
    candidates = read_json(candidates_path)
    assert candidates["schema"] == "e8-depth4-partitioned-literal-candidates-v1"
    assert candidates["status"] == "NOT_A_PROOF_PLAN_NOT_ALLOWLISTED_KERNEL_NOT_RUN"
    order = candidates["literal_module_order"]
    assert order == ([CHUNKS + f"Rank{i:03d}" for i in range(16)] +
                     [CHUNKS + f"Keep{i:03d}" for i in range(4)] +
                     [CHUNKS + f"Kept{i:03d}" for i in range(2)] + [DATA4])
    assert len(candidates["modules"]) == len(order) == 23 and set(order) == set(candidates["modules"])
    file_inventory = read_json(checked_file(listed[p["emitted_files"]], EMITTED_FILES_SHA, 8570))
    assert file_inventory["compiler_checker_query_or_producer_calls"] == 0
    file_rows = file_inventory["files_excluding_this_manifest"]
    rows = []
    for name in order:
        item = candidates["modules"][name]
        assert item["path"] == "source/" + name.replace(".", "/") + ".lean"
        assert file_rows[item["path"]] == {"sha256":item["sha256"],"bytes":item["bytes"]}
        assert item["classification"] == LITERAL and item["definition_only"] is True
        assert item["new_mathematical_credit"] is False and item["endpoints"] == []
        assert "literal_evidence" not in item
        assert item["original_literal_evidence"]["source_sha256"] == ORIGINAL_DATA4_SHA
        assert item["literal_partition_evidence"]["new_source_sha256"] == item["sha256"]
        assert item["literal_partition_evidence"]["inverse_byte_identical"] is True
        assert item["status"] == "NOT_ALLOWLISTED_NOT_COMPILED_NOT_REPLAYED"
        extra = {k:copy.deepcopy(item[k]) for k in ("role","original_literal_evidence","literal_partition_evidence")}
        rows.append({"module":name,"bundle_path":p["emitted_prefix"]+"/"+item["path"],
            "sha256":item["sha256"],"bytes":item["bytes"],"imports":item["imports"],
            "endpoints":[],"options":LITERAL_OPTIONS,"category":"partitioned_literal",
            "extra":extra,"source_scope":"Exact original constructor-subtree partition; transparent definitions only, zero mathematical endpoint credit, original f298 history preserved."})
    assert candidates["unchanged_dependent_module_order"] == [TREE4,D4]
    dependency_rows = {x["module"]:x for x in candidates["unchanged_dependencies"]}
    for name, expected_sha, expected_bytes in ((TREE4,TREE4_SHA,750760),(D4,D4_SHA,2808)):
        item = base["modules"][name]
        assert (item["sha256"],item["bytes"]) == (expected_sha,expected_bytes)
        dep = dependency_rows[name]
        assert (dep["sha256"],dep["bytes"],dep["imports"]) == (expected_sha,expected_bytes,item["imports"])
        assert dep["original_status"] == "BLOCKED_NOT_RUN" and dep["byte_identical_to_original_gate"] is True
        assert item["classification"] == NEW and item["definition_only"] is False and item["new_mathematical_credit"] is True
        assert len(item["endpoints"]) == (5 if name == TREE4 else 2)
        rows.append({"module":name,"bundle_path":p["emitted_prefix"]+"/"+dep["path"],
            "sha256":expected_sha,"bytes":expected_bytes,"imports":item["imports"],
            "endpoints":item["endpoints"],"options":item["options"],
            "category":"unchanged_tree4" if name == TREE4 else "unchanged_production4",
            "extra":{},"source_scope":item["source_scope"]})
    assert len(rows) == 25 and sum(len(x["endpoints"]) for x in rows) == 7
    return rows, profile, fixed_evidence

def main():
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("--repo",required=True)
    ap.add_argument("--bundle",required=True)
    ap.add_argument("--specification-sha256",required=True)
    ap.add_argument("--intake",required=True)
    ap.add_argument("--intake-receipt-relative",required=True)
    ap.add_argument("--payload-relative",required=True)
    ap.add_argument("--input-plan-sha256",required=True)
    ap.add_argument("--intake-receipt-sha256",required=True)
    ap.add_argument("--modules-sha256",required=True)
    ap.add_argument("--runner-relative",required=True)
    ap.add_argument("--out",required=True)
    args = ap.parse_args()
    if not __debug__:
        raise RuntimeError("Optimized Python is not permitted.")
    assert re.fullmatch(r"[0-9a-f]{64}",args.specification_sha256)
    repo,bundle,intake = (Path(x).resolve() for x in (args.repo,args.bundle,args.intake))
    out_argument = Path(args.out).absolute()
    assert not os.path.lexists(out_argument)
    out = out_argument.resolve()
    assert out == out_argument and repo.is_dir() and bundle.is_dir() and intake.is_dir()
    assert len({str(repo),str(bundle),str(intake),str(out)}) == 4
    for other in (bundle,intake,out):
        assert not other.is_relative_to(repo) and not repo.is_relative_to(other)
    for other in (bundle,intake):
        assert not out.is_relative_to(other) and not other.is_relative_to(out)
    spec_path = checked_file(at(bundle,"specification.json"),args.specification_sha256)
    spec = read_json(spec_path)
    assert spec["schema"] == "e8-native11-foundation-source-staging-inputs-v1"
    assert spec["stager_sha256"] == digest(Path(__file__).resolve())
    assert spec["exclusive_checkout_ownership"] is True and spec["immutable_inputs_during_staging"] is True
    assert spec["expected_repo_head"] == BASE_HEAD and spec["expected_repo_tree"] == BASE_TREE
    assert git(repo,"rev-parse","HEAD").decode().strip() == BASE_HEAD
    assert git(repo,"rev-parse","HEAD^{tree}").decode().strip() == BASE_TREE
    assert spec["batch_id"] == "native11_foundation"
    paths = spec["control_paths"]
    assert paths == {
        "stager":CI+"native11_stage_sources.py",
        "specification":CI+"native11_staging_inputs.json",
        "accepted_input":CI+"native11_accepted_input_source_pins.json"}
    assert spec["output_plan_path"] == CI+"native11_source_pins.json"
    assert spec["branch"] == "e8-native-source/e8-native-0011"
    before_status = status(repo)
    assert all(code == "??" and path == paths["accepted_input"] for code,path in before_status)
    base_item = spec["base_plan"]
    assert base_item == {"path":CI+"native10_source_pins.json","sha256":BASE_PLAN_SHA,"bytes":422261}
    base_path = checked_file(at(repo,base_item["path"]),base_item["sha256"],base_item["bytes"])
    base = read_json(base_path)
    assert base["execution_mode"] == "native" and base["scope"]["graph_query"] is False
    assert (base["runner_sha256"],base["intake_sha256"],base["utility_sha256"]) == (B9_SHA,B00_SHA,UTILITY_SHA)
    assert base["runtime"]["compiler_sha256"] == EXPECTED_COMPILER
    assert base["runtime"]["checker_sha256"] == EXPECTED_CHECKER
    assert base["runtime"]["lean_release"] == "leanprover/lean4:v4.19.0"
    old_runner = checked_file(at(repo,base["runner_path"]),B9_SHA)
    checked_file(at(repo,base["intake_path"]),B00_SHA)
    checked_file(at(repo,base["utility_path"]),UTILITY_SHA)
    controls = spec["controls"]
    assert controls["runner_path"] == args.runner_relative == NEW_GATE_PATH
    assert controls["runner_sha256"] == NEW_GATE_SHA
    assert controls["result_intake_path"] == RESULT_INTAKE_PATH
    assert controls["result_intake_sha256"] == RESULT_INTAKE_SHA
    for key in ("intake_path","intake_sha256","utility_path","utility_sha256","limits","runtime"):
        assert controls[key] == base[key]
    listed = {}
    for item in spec["files"]:
        assert set(item) == {"path","sha256","bytes"} and item["path"] not in listed
        assert type(item["bytes"]) is int and item["bytes"] >= 0
        listed[item["path"]] = checked_file(at(bundle,item["path"]),item["sha256"],item["bytes"])
    assert {q.relative_to(bundle).as_posix() for q in bundle.rglob("*") if q.is_file()} == set(listed)|{"specification.json"}
    control_packet_path = checked_file(listed[spec["control_source_packet"]],CONTROL_PACKET_SHA,14744)
    control_packet = read_json(control_packet_path)
    assert len(control_packet["files"]) == 54
    assert spec["control_source_packet"] == spec["control_packet_prefix"]+"/SOURCE_PACKET.json"
    for member in control_packet["files"]:
        checked_file(listed[spec["control_packet_prefix"]+"/"+member["path"]],member["sha256"],member["bytes"])
    assert spec["runner_source"] == spec["control_packet_prefix"]+"/source/gate_native_depth4_partition_v2.py"
    assert spec["result_intake_source"] == spec["control_packet_prefix"]+"/source/intake_native_depth4_partition_v2.py"
    new_runner = checked_file(listed[spec["runner_source"]],NEW_GATE_SHA,30776)
    result_helper = checked_file(listed[spec["result_intake_source"]],RESULT_INTAKE_SHA,55258)
    assert not os.path.lexists(at(repo,NEW_GATE_PATH)) and not os.path.lexists(at(repo,RESULT_INTAKE_PATH))
    assert args.intake_receipt_relative == "intake_receipt.json" and args.payload_relative == "payload"
    assert args.input_plan_sha256 == INPUT_PLAN_SHA
    assert args.intake_receipt_sha256 == INPUT_RECEIPT_SHA
    assert args.modules_sha256 == INPUT_MODULES_SHA
    input_plan = checked_file(at(intake,"source_pins.json"),args.input_plan_sha256,47666)
    receipt_path = checked_file(at(intake,args.intake_receipt_relative),args.intake_receipt_sha256,488785)
    map_path = checked_file(at(intake,"modules.json"),args.modules_sha256,1788830)
    input_record,receipt,bindings = (read_json(x) for x in (input_plan,receipt_path,map_path))
    pairs = len(bindings)
    input_tuple = {"pairs":pairs,"source_plan_sha256":args.input_plan_sha256,
        "intake_receipt_sha256":args.intake_receipt_sha256,"modules_sha256":args.modules_sha256}
    assert pairs == 615 and spec["accepted_input"] == input_tuple and spec["expected_reused_pairs"] == pairs
    assert receipt["pairs"] == pairs and receipt["source_plan_sha256"] == args.input_plan_sha256
    assert receipt["modules_sha256"] == args.modules_sha256 and receipt["status"] == INTAKE_STATUS
    assert all(receipt[k] == 0 for k in ("compilers_invoked","checkers_invoked","graph_queries_invoked"))
    for key in ("intake_path","intake_sha256","utility_path","utility_sha256"):
        assert input_record[key] == base[key]
    assert input_record["runtime"] == base["runtime"] and input_record["limits"] == base["limits"]
    payload = at(intake,args.payload_relative)
    assert payload.is_dir()
    for name,binding in bindings.items():
        assert re.fullmatch(r"P196(?:\.[A-Za-z0-9_]+)+",name)
        checked_file(at(payload,binding["source"]),binding["source_sha256"])
        checked_file(at(payload,binding["object"]),binding["object_sha256"])
        assert all(dep in bindings for dep in binding["imports"] if dep.startswith("P196."))
    assert bindings[D3]["source_sha256"] == D3_SHA
    assert all(name not in bindings for name in (DATA4,TREE4,D4))
    anchor = native10_anchor(spec,listed,base,bindings,intake)
    assert spec["native10_passed_inputs"] == anchor["original_target_order"]
    assert len(anchor["original_target_order"]) == 99
    for name,item in base["modules"].items():
        checked_file(at(repo,item["path"]),item["sha256"],item["bytes"])
        if name in anchor["original_target_order"]:
            assert bindings[name]["source_sha256"] == item["sha256"]
    assert spec["source_prefix"] == SOURCE_PREFIX
    assert spec["evidence_prefix"] == EVIDENCE_PREFIX+"native11_foundation"
    rows,profile,fixed_evidence = literal_records(spec,listed,base)
    assert type(spec["include_d3_assembly"]) is bool
    if spec["include_d3_assembly"]:
        assembly_rows,assembly = assembly_records(spec,listed,bindings,anchor["ancestry"])
        rows += assembly_rows
    else:
        assert spec["assembly"] is None
        assembly = None
    assert len(rows) == (31 if spec["include_d3_assembly"] else 25)
    assert sum(len(x["endpoints"]) for x in rows) == (14 if spec["include_d3_assembly"] else 7)
    assert spec["expected_target_count"] == len(rows)
    assert spec["expected_endpoint_count"] == sum(len(x["endpoints"]) for x in rows)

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

    modules,sources,order,target_relatives = {},[],[],set()
    for x in rows:
        name = x["module"]
        assert name not in modules and name not in bindings and re.fullmatch(r"P196(?:\.[A-Za-z0-9_]+)+",name)
        src = checked_file(listed[x["bundle_path"]],x["sha256"],x["bytes"])
        assert x["bundle_path"] not in target_relatives
        target_relatives.add(x["bundle_path"])
        text = src.read_text(encoding="utf-8")
        assert imports(text) == x["imports"]
        assert re.findall(r"^set_option .+$",text,re.M) == x["options"]
        assert not re.search(r"\b(sorry|admit|axiom|native_decide|implemented_by)\b",text)
        literal = x["category"] == "partitioned_literal"
        scoped_endpoints(text,x["endpoints"],literal)
        if x["category"] == "d3_grouped_assembly":
            for endpoint in x["endpoints"]:
                local = endpoint.rsplit(".",1)[1]
                assert re.search(r"theorem\s+"+re.escape(local)+r"\s*\(hI\s*:\s*"+re.escape(PARAMETER)+r"\)",text),name
        assert all(dep in bindings or dep in modules for dep in x["imports"] if dep.startswith("P196."))
        destination = SOURCE_PREFIX+"/"+name.replace(".","/")+".lean"
        if name == DATA4:
            assert destination == base["modules"][DATA4]["path"]
            checked_file(at(repo,destination),ORIGINAL_DATA4_SHA,2360740)
            sources.append((src,destination,ORIGINAL_DATA4_SHA))
        elif name in (TREE4,D4):
            checked_file(at(repo,destination),x["sha256"],x["bytes"])
            assert at(repo,destination).read_bytes() == src.read_bytes()
        else:
            assert not os.path.lexists(at(repo,destination))
            sources.append((src,destination,None))
        item = {"module":name,"path":destination,"sha256":x["sha256"],"bytes":x["bytes"],
            "imports":x["imports"],"endpoints":x["endpoints"],"classification":LITERAL if literal else NEW,
            "definition_only":literal,"new_mathematical_credit":not literal,
            "options":x["options"],"source_scope":x["source_scope"]}
        assert not set(item).intersection(x["extra"])
        item.update(copy.deepcopy(x["extra"]))
        modules[name] = item
        order.append(name)
    assert spec["target_order"] == order and len(order) == len(set(order))
    assert order[:23] == read_json(listed[spec["literal_partition"]["profile_evidence_files"]["candidate_modules.json"]])["literal_module_order"]
    assert order[23:25] == [TREE4,D4]
    if assembly is not None:
        assert order[25:] == assembly["target_order"]
    evidence = list(copy.deepcopy(base["evidence"]))
    support = list(copy.deepcopy(base["support_files"]))
    scheduled,seen = [],{}
    for item in list(modules.values())+evidence+support:
        assert item["path"] not in seen,("Duplicate existing source/evidence path",item["path"])
        seen[item["path"]] = item["sha256"]
    def add_evidence(src,destination,expected=None):
        h = digest(src)
        assert destination not in seen and not os.path.lexists(at(repo,destination))
        item = {"path":destination,"sha256":h,"bytes":src.stat().st_size}
        if expected is not None:
            assert item == expected
        evidence.append(item);seen[destination] = h
        scheduled.append((src,destination,None))
    fixed_source_paths = set()
    for src,descriptor in fixed_evidence:
        add_evidence(src,descriptor["path"],descriptor)
        fixed_source_paths.add(src)
    controls_sources = {new_runner,result_helper}
    for relative,src in listed.items():
        if relative not in target_relatives and src not in fixed_source_paths and src not in controls_sources:
            add_evidence(src,spec["evidence_prefix"]+"/"+relative)
    add_evidence(base_path,spec["evidence_prefix"]+"/original_native10_source_pins.json")
    add_evidence(receipt_path,spec["evidence_prefix"]+"/actual_accepted_input_receipt.json")
    add_evidence(map_path,spec["evidence_prefix"]+"/actual_accepted_input_modules.json")
    add_evidence(input_plan,spec["evidence_prefix"]+"/actual_accepted_input_source_pins.json")
    failed_source = checked_file(at(repo,base["modules"][DATA4]["path"]),ORIGINAL_DATA4_SHA,2360740)
    failed_backup = spec["evidence_prefix"]+"/original_failed_source/P196/NeutralNineCap/RankDataRecovered/Depth4.lean"
    add_evidence(failed_source,failed_backup)
    for src,destination in ((new_runner,NEW_GATE_PATH),(result_helper,RESULT_INTAKE_PATH),
                            (Path(__file__).resolve(),paths["stager"]),(spec_path,paths["specification"])):
        assert destination not in seen and not os.path.lexists(at(repo,destination))
        support.append({"path":destination,"sha256":digest(src),"bytes":src.stat().st_size})
        seen[destination] = digest(src);scheduled.append((src,destination,None))
    input_repo = at(repo,paths["accepted_input"])
    assert paths["accepted_input"] not in seen
    if input_repo.exists():
        checked_file(input_repo,args.input_plan_sha256)
    else:
        scheduled.append((input_plan,paths["accepted_input"],None))
    plan_path = at(repo,spec["output_plan_path"])
    assert not os.path.lexists(plan_path) and spec["output_plan_path"] not in seen
    assert spec["output_plan_path"] not in set(paths.values())
    plan = copy.deepcopy(base)
    plan["status"] = "SOURCE_READY_NOT_RUN"
    plan["runner_path"],plan["runner_sha256"] = NEW_GATE_PATH,NEW_GATE_SHA
    plan["required_result_intake"] = {"path":RESULT_INTAKE_PATH,"sha256":RESULT_INTAKE_SHA,"bytes":55258}
    plan["literal_partition_profile"] = copy.deepcopy(profile)
    plan["native_input"] = copy.deepcopy(input_tuple)
    plan["modules"],plan["target_order"] = modules,order
    endpoint_count = sum(len(x["endpoints"]) for x in modules.values())
    plan["target_counts"] = {"modules":len(order),"restoration_modules":0,
        "new_proof_modules":len(order)-23,"literal_data_modules":23,
        "printed_endpoints":endpoint_count,"restored_endpoints":0,"new_endpoints":endpoint_count}
    plan["branch"] = spec["branch"]
    plan["proposal_parent_commit"] = BASE_HEAD
    plan["source_restoration_policy"]["reused_input_pairs"] = pairs
    plan["actual_intake_control"] = {"status":receipt["status"],"pairs":pairs,
        "intake_source_sha256":B00_SHA,"source_plan_sha256":args.input_plan_sha256,
        "intake_receipt_sha256":args.intake_receipt_sha256,"modules_sha256":args.modules_sha256,
        "compiler_calls":0,"checker_calls":0,"graph_queries":0}
    plan["scope"] = {"graph_query":False,"reused_pairs":pairs,"normalization_export":False,
        "original_native10_passed_prefix_inputs":99,"original_native10_failure_preserved":True,
        "partitioned_literal_modules_pending":23,"partitioned_literal_mathematical_endpoints":0,
        "unchanged_tree4_and_production4_pending":2,"d4_source_leaf_targets":0,
        "d3_assembly_modules_pending":6 if assembly is not None else 0,
        "d3_assembly_endpoints_pending":7 if assembly is not None else 0,
        "public_parameter":PARAMETER,"accepted_sources_repeated":False,
        "same_batch_or_actual_input_dependencies_only":True,
        "full_d3_range_assembly_acceptance_claimed":False,"full_d4_range_assembly_included":False,
        "HeadRigid7_proved":False,"physical_return_exclusion_proved":False,"P196_status":"UNDECIDED"}
    plan["native11_foundation_staging"] = {
        "specification_sha256":args.specification_sha256,"base_plan_sha256":BASE_PLAN_SHA,
        "original_stager_sha256":ORIGINAL_STAGER_SHA,"native10_anchor":anchor,
        "base_plan_scope_preserved_as_history":base["scope"],
        "base_descriptive_metadata_history":{k:base[k] for k in (
            "branch","proposal_parent_commit","source_restoration_policy","actual_intake_control")},
        "inherited_prior_staging_fields_are_historical":True,
        "original_failed_source_preservation":{"path":failed_backup,"sha256":ORIGINAL_DATA4_SHA,"bytes":2360740},
        "only_replaced_source":DATA4,"replaced_source_was_never_accepted":True,
        "control_pair_review_sha256":CONTROL_REVIEW_SHA,"fixed_literal_profile_sha256":PROFILE_SHA,
        "optional_actual_d3_assembly":assembly,"all_new_targets_uncompiled":True,
        "new_acceptance_claimed":False,"same_batch_predecessors_require_successful_strict_gates":True,
        "source_commit_and_context_not_created":True,"fanin_not_in_this_gate":True}
    plan["evidence"],plan["support_files"] = evidence,support
    allowed_changes = {"status","runner_path","runner_sha256","required_result_intake","literal_partition_profile",
        "native_input","modules","target_order","target_counts","scope","native11_foundation_staging",
        "evidence","support_files","branch","proposal_parent_commit","source_restoration_policy","actual_intake_control"}
    assert all(plan.get(k)==base.get(k) for k in set(plan)|set(base) if k not in allowed_changes)
    assert plan["runtime"] == base["runtime"] and plan["limits"] == base["limits"]
    assert plan["historical_attempts"] == base["historical_attempts"]
    assert plan["intake_path"] == input_record["intake_path"] and plan["intake_sha256"] == input_record["intake_sha256"] == B00_SHA
    for item in base["evidence"]+base["support_files"]:
        checked_file(at(repo,item["path"]),item["sha256"],item["bytes"])
    assert len({destination for _,destination,_ in scheduled+sources}) == len(scheduled)+len(sources)
    assert spec["output_plan_path"] not in {destination for _,destination,_ in scheduled+sources}
    assert [destination for _,destination,old in sources if old is not None] == [base["modules"][DATA4]["path"]]
    out.mkdir(parents=True)
    review_path = out/"STAGING_REVIEW.json"
    record = {"schema":"e8-native11-foundation-source-staging-review-v1","status":"STAGING_STARTED",
        "base_head":BASE_HEAD,"base_tree":BASE_TREE,"base_plan_sha256":BASE_PLAN_SHA,
        "specification_sha256":args.specification_sha256,"helper_sha256":digest(Path(__file__).resolve()),
        "initial_git_status":before_status,"native_input":input_tuple,"native10_anchor":anchor,
        "reused_pairs_bytes_checked":pairs,"target_order":order,"target_counts":plan["target_counts"],
        "fixed_literal_profile_sha256":PROFILE_SHA,"optional_actual_d3_assembly":assembly,
        "original_failed_source_backup":failed_backup,"source_plan_output":None,"writes":[],
        "compiler_invoked":False,"checker_invoked":False,"intake_invoked":False,
        "generator_invoked":False,"predicate_evaluated":False,"catalog_invoked":False,
        "git_mutation":False,"source_commit_or_context_created":False,"all_new_targets_uncompiled":True}
    atomic_json(review_path,record)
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
                assert relative == base["modules"][DATA4]["path"] and expected_old == ORIGINAL_DATA4_SHA
                assert DATA4 not in bindings and expected_new == FACADE_SHA
                backup = checked_file(at(repo,failed_backup),ORIGINAL_DATA4_SHA,2360740)
                checked_file(dst,ORIGINAL_DATA4_SHA,2360740)
                assert backup.read_bytes() == dst.read_bytes()
                temporary = dst.with_name(dst.name+".partition-v2.new")
                assert not os.path.lexists(temporary)
                with temporary.open("xb") as stream:
                    stream.write(data)
                    stream.flush()
                    os.fsync(stream.fileno())
                checked_file(temporary,expected_new,len(data))
                checked_file(dst,ORIGINAL_DATA4_SHA,2360740)
                os.replace(temporary,dst)
                checked_file(backup,ORIGINAL_DATA4_SHA,2360740)
            checked_file(dst, expected_new, len(data))
            record["writes"].append({"path": relative, "sha256": expected_new, "bytes": len(data),
                                     "replaced_original_sha256": expected_old})
            atomic_json(review_path, record)
        for src,destination,expected_old in scheduled:
            install(src,destination,expected_old)
        checked_file(at(repo,failed_backup),ORIGINAL_DATA4_SHA,2360740)
        for src,destination,expected_old in sources:
            install(src,destination,expected_old)
        assert not os.path.lexists(plan_path)
        atomic_json(plan_path,plan)
        record["source_plan_output"] = {"path":spec["output_plan_path"],"sha256":digest(plan_path),"bytes":plan_path.stat().st_size}
        record["writes"].append(dict(record["source_plan_output"],replaced_original_sha256=None))
        atomic_json(review_path,record)
        for item in list(plan["modules"].values())+plan["evidence"]+plan["support_files"]:
            checked_file(at(repo,item["path"]),item["sha256"],item["bytes"])
        for item in spec["files"]:
            checked_file(at(bundle,item["path"]),item["sha256"],item["bytes"])
        checked_file(spec_path,args.specification_sha256)
        checked_file(input_plan,args.input_plan_sha256)
        checked_file(receipt_path,args.intake_receipt_sha256)
        checked_file(map_path,args.modules_sha256)
        checked_file(base_path,base_item["sha256"],base_item["bytes"])
        checked_file(old_runner,B9_SHA)
        assert git(repo,"rev-parse","HEAD").decode().strip() == BASE_HEAD
        assert git(repo,"rev-parse","HEAD^{tree}").decode().strip() == BASE_TREE
        allowed_paths = {x["path"] for x in record["writes"]}|{paths["accepted_input"]}
        after_status = status(repo)
        assert all(path in allowed_paths for _,path in after_status)
        assert all(code == (" M" if path == base["modules"][DATA4]["path"] else "??") for code,path in after_status)
        for name,item in base["modules"].items():
            if name == DATA4:
                checked_file(at(repo,failed_backup),item["sha256"],item["bytes"])
            else:
                checked_file(at(repo,item["path"]),item["sha256"],item["bytes"])
        record.update(status="STAGED_SOURCE_ONLY_NOT_RUN",final_git_status=after_status,
            all_accepted_source_files_preserved=True,original_failed_source_preserved=True)
    except BaseException as error:
        record.update(status="STAGING_FAILED_PRESERVED",error=repr(error),traceback=traceback.format_exc())
        raise
    finally:
        atomic_json(review_path,record)
    print(json.dumps({"status":record["status"],"source_plan":record["source_plan_output"],
        "selected_targets":len(order),"reused_pairs":pairs,"review":str(review_path),
        "review_sha256":digest(review_path)},sort_keys=True))

if __name__ == "__main__":
    main()

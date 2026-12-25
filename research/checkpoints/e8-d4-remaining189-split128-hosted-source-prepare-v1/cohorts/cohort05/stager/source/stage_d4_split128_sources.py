#!/usr/bin/env python3
"""Stage fixed remaining189 cohort05: 288 split128 D4 sources over original accepted646.
Source-only staging: no helper import, intake, assembler, predicate or proof.
Preserve exact original233 inputs, 32 original facade identities and all ancestry.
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


NEW_GATE_SHA = "12a5326f29ee58194a72b9a645ca30c71a52eb0be90715d247b8e8db3ce41664"
NEW_GATE_PATH = "research/ci/e8_prefix_certificate_recovery/gate_native_depth4_partition_v2.py"
RESULT_INTAKE_SHA = "ded8884e6c73219c715f4fd0203c4ef704f69279fe76c17ae2c4673ff852c556"
RESULT_INTAKE_PATH = "research/ci/e8_prefix_certificate_recovery/intake_native_depth4_partition_v2.py"
ORIGINAL_DATA4_SHA = "f29801e379f6037f3637261ce46ace0055018fdd730252d5dbf0e2e954912c1a"
DATA4 = "P196.NeutralNineCap.RankDataRecovered.Depth4"
TREE4 = "P196.NeutralNineCap.RetainedTreeRecovered.Depth4"
INPUT_PLAN_SHA = "becd910aacde9e42e8d50095a0ea4f68c898116790cd6d4de2e0d62292279a70"
INPUT_RECEIPT_SHA = "a5429fb6976d464acd6d594f43f53a466dbb45988b36e272b10069d09992d48e"
INPUT_MODULES_SHA = "5924819c47e00376677b0a242f183a72d2ab2a03f645a00d88ba8cbaf2b8f6ae"
NATIVE10_MASTER_SHA = "c90d510cfc54c244e3a36908902c0cf62e638ce382e589be83452e1cae2ea57a"
NATIVE10_MANIFEST_SHA = "c1faa0e4db3cc30610ef12356cc772049af81db7480224e348167a1b891aed7e"
NATIVE10_FAILED_RECEIPT_SHA = "db0d4e2cd8e1499e32713320d998834b5a4f989f88ae5f57cac42980682604dc"
CURRENT_BASE_PLAN_SHA = "21b4b8b75785e14965a6df0bd105f3ef77681fad43e371193e2a0e09125d1395"
CURRENT_BASE_HEAD = "94c171247ad921718389433438b1e8d10f993a5f"
CURRENT_BASE_TREE = "915f6129e74da27f9158ec5e6deac146a1f44fb6"
SERIAL_INTAKE_STATUS = "EXACT_PARTITIONED_DEPTH4_PASSED_TARGETS_RESTORED_NO_PROOF_EXECUTION"
ORIGINAL_INPUT_PATH = "research/ci/e8_prefix_certificate_recovery/intake_native_targets.py"
LITERAL_BASE_PLAN_SHA = "9d16ab3a08ec9b2d248d70389a6ac60a5b834402a0a0ab36db40574dde3a3520"
LITERAL_BASE_HEAD = "741334e977cc7304bdbd665e2e018a301e0b8d82"
LITERAL_BASE_TREE = "067636fc96b6ea46caa943d57412eb6baf66d801"
LITERAL_INPUT_PLAN_SHA = "88dda873ab77c02ea16e1a67bdccf552210dcabfd867cf64d40a48e7580f285a"
LITERAL_RECEIPT_SHA = "cdaa37a01ec670811f826312b3decd9f1710002e63d65d60daa6f63b3e9bff5a"
LITERAL_MODULES_SHA = "d114d6718a26f0d21a01bc65ffdf2221226f0d907f479b39ae5a9724052f1005"
CORE_TRANSPORT_SHA = "a2cf1af997767abfdf781f92f52fa02e31dd6c4425dd533808bbca145482f1ea"
CORE_INPUT_PLAN_SHA = "6399ea4083e53d412c4637b24c0874afeb6237f0dcd262c5e324f7fbdccbdaad"
ORIGINAL_TREE4_SHA = "090b257aee4ee528767279f6f1441d9721ad6e321d8979563c993517e47ac57f"
REPAIRED_TREE4_SHA = "8ec28c76deaa3b71514458aefefe8ef1b4bbf9c0f512691a0a11bff93bfdf5a4"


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
        assert plan_here["utility_sha256"] == UTILITY_SHA
        admitted = {
            (ORIGINAL_INPUT_PATH,B00_SHA):INTAKE_STATUS,
            (RESULT_INTAKE_PATH,RESULT_INTAKE_SHA):SERIAL_INTAKE_STATUS}
        helper_key = (plan_here["intake_path"],plan_here["intake_sha256"])
        assert helper_key in admitted
        assert receipt_here["status"] == admitted[helper_key]
        assert receipt_here["artifact"] == plan_here["transport_artifact"]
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
    assert accepted["helper"]["path"] == ORIGINAL_INPUT_PATH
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


def d4_records(spec, listed):
    d = spec["depth4"]
    inv_path = checked_file(listed[d["inventory"]],D4_INVENTORY_SHA,300625)
    inv = read_json(inv_path)
    assert inv["schema"] == "e8-existing233-d4-source-cohort-inventory-v1"
    assert inv["status"] == "SOURCE_METADATA_ONLY_NO_ACCEPTANCE"
    assert (inv["modules"],inv["indices"],inv["private_decisions"],inv["joins"],inv["source_bytes"]) == (233,237443,929,696,596029)
    rows, cursor, decisions, joins, byte_count = [],0,0,0,0
    assert len(inv["records"]) == 233
    for index,x in enumerate(inv["records"]):
        r = x["range"]
        start,count = r["start"],r["count"]
        assert type(start) is int and type(count) is int and 0 < count <= 1024
        assert start == cursor and start+count <= 237443 and x["index"] == index
        assert r == {"kind":"source","depth":4,"start":start,"count":count,"parameter":PARAMETER}
        name = f"P196.NeutralNineCap.DepthChainProduction.Depth4.Source{start:06d}Count{count:06d}"
        assert x["module"] == name and x["endpoint"] == name[5:]+".valid"
        assert x["source_plan_path"] == SOURCE_PREFIX+"/"+name.replace(".","/")+".lean"
        assert x["status"] == "UNCOMPILED_SOURCE_ONLY"
        parts,pos = [],start
        while pos < start+count:
            width = min(256,start+count-pos)
            parts.append({"start":pos,"count":width})
            pos += width
        assert 1 <= len(parts) <= 4 and x["private_intervals"] == parts
        assert x["joins"] == len(parts)-1
        rows.append({"module":name,"bundle_path":d["sources_prefix"]+"/"+name.replace(".","/")+".lean",
            "sha256":x["source"]["sha256"],"bytes":x["source"]["bytes"],
            "imports":[D4,RETAINED],"endpoints":[x["endpoint"]],"options":LEAF_OPTIONS,
            "category":"d4_source","extra":{"range":copy.deepcopy(r),"private_intervals":parts,
            "public_parameter":PARAMETER,
            "expanded_public_type":f"forall (hI : {PARAMETER}), P196.PackedRankData.ValidRange ({D4_PREDICATE} hI) {start} {count}"},
            "source_scope":"Exact prepared D4 source; universal D2Inverse and original closed private witness preserved. Strict gate pending."})
        cursor += count
        decisions += len(parts)
        joins += len(parts)-1
        byte_count += x["source"]["bytes"]
    assert (cursor,decisions,joins,byte_count) == (237443,929,696,596029)
    return rows


def split128_records(spec, listed, original_rows, bindings):
    expected = {
        "packet": "split128/packet/SOURCE_PACKET.json",
        "closure": "split128/EXACT_DEPENDENCY_CLOSURE.json",
        "source_review": "split128/reviews/source_review.json",
        "source_checks": "split128/reviews/source_static_checks.json"}
    assert spec["split128"] == expected
    packet_path = checked_file(listed[expected["packet"]],
        "cee9879699a16867ec64724a15e3965002b4a919d5006633f4ebb3fac506c901",250984)
    packet = read_json(packet_path)
    assert packet["schema"] == "e8-d4-remaining189-split128-cohort-source-packet-v1"
    assert packet["status"] == "SOURCE_ONLY_UNCOMPILED"
    assert packet["source_modules"] == 288 and packet["source_bytes"] == 413024
    assert packet["new_children"] == 256 and packet["original_name_facades"] == 32
    assert packet["intervals"] == [[169024,199744],[205888,207936]] and packet["original_unique_indices"] == 32768
    assert packet["cohort_id"] == "e8-d4-remaining189-split128-05" and packet["cohort_index"] == 5
    assert packet["private_decisions"] == 256 and packet["typed_joins"] == 224
    assert packet["accepted_count_added"] == 0
    assert all(packet[key] is None for key in ("native_plan","source_freeze","native_run"))
    assert len(packet["members"]) == packet["member_count"] == 295
    assert sum(x["bytes"] for x in packet["members"]) == packet["member_bytes"] == 1258419
    prefix = "split128/packet/"
    members = {}
    sources = {}
    for item in packet["members"]:
        relative = prefix + relpath(item["path"]).as_posix()
        assert relative not in members
        checked_file(listed[relative],item["sha256"],item["bytes"])
        members[relative] = item
        if item.get("kind") in ("NEW_PROOF_MODULE","REPLACEMENT_UNATTEMPTED_PROOF_MODULE"):
            assert item["module"] not in sources
            sources[item["module"]] = item
    assert len(sources) == 288 and sum(x["bytes"] for x in sources.values()) == 413024
    checked_file(listed[expected["source_review"]],
        "9bdd4a844cdda9805bd9bf5204e1884e0826d3cdf5cbc5d00ad6129eb3a7273e",3266)
    checked_file(listed[expected["source_checks"]],
        "e3e1c5bd1512824ac929237f029cdaa07d73afab929f44e83348b4438d63a1d7",734069)
    originals = {
        169024: (1024, "b987d55ec08ba23bffe7c03628480ea4df869135b827c032a75aa3cf198ad21c", 2571),
        170048: (1024, "34b8f5619ef5f23d2444dcc6d3b119442c45c1ed81b7737a7abd793923761a1a", 2571),
        171072: (1024, "3d4cd1f6cee317b0bcba169673268d1f80dae9f8ce55be73fbd127c2c6af348d", 2571),
        172096: (1024, "89666818ef25bbafb89ed1f4ac9c3ca93535a0c7d5f3fb996ab9ae857affaf56", 2571),
        173120: (1024, "10a4a6c836214e1210bd3078b3a0df225031bd15a43a245b6d0b3a0655afcb5d", 2571),
        174144: (1024, "5f2bc9a22eca404ded1853c6b9e4fea021ae62e5094150553793e3fae5e21982", 2571),
        175168: (1024, "bc65f836f337780bd6a76ac8aaa9a49e16ad1f5d76523766f214e837c6670aca", 2571),
        176192: (1024, "923a54b4a9e1447ec7ec34319bbecaa212a86b45d8e5ba048abded15b401b7f3", 2571),
        177216: (1024, "7727a6b8e89b62ee0501bf82e0a6bdeeacc0092b5809c70b189a23e630ac0692", 2571),
        178240: (1024, "ec65157f9f6ddde51b3f993f4b13d877d569c25e765b5a19af910111c86b9e31", 2571),
        179264: (1024, "af7ee196589f4710fb2cfc311127fcedf6dbb46fa51976a219dcd6114c6094c9", 2571),
        180288: (1024, "04b98026f7cb9b61bad38df0baba09729141ca452f11bc9904e5b914c969032f", 2571),
        181312: (1024, "5da323e847fd667ea4b221c87cc686c4db7f365ab84a7e9704dba9355b235a79", 2571),
        182336: (1024, "ecf7fd9ddb699c17abedd802156539cc77972d314aa5c53e652db7ebfd41e536", 2571),
        183360: (1024, "ca35ced76ee56576e5d834d4004279eb160dc56956a6572bcb46df8539f0ea7e", 2571),
        184384: (1024, "8535aae4952686a423548089d3b0b9b6c99512c97103d8ed522f089d25ceceba", 2571),
        185408: (1024, "0db1b28e486bbc263887317d8424888a58e237504b53e9ad35bc2aa683a54927", 2571),
        186432: (1024, "6de2e29d87206369dee55feb270197bf87f8e44ac468c042031bd0284994a6e2", 2571),
        187456: (1024, "6ad973a647cde4c080560e1caabdd642b35c3711bea6530565638ed92094b499", 2571),
        188480: (1024, "15c4fd46c942820f5156d886f1c1a8d7d80695b838285dd25a5612c822ddcf91", 2571),
        189504: (1024, "280e72af9e8cf31635d9c0aba5d11ec1f4749e67b13dd14404e357c4c625e895", 2571),
        190528: (1024, "83aa63b8ef706ac1c7f46b7317e556b99ee29608c1df13ed7a84a5e7ea53aa46", 2571),
        191552: (1024, "1aead6147a01fa57b49c6d614366592015d853e8a9ff168ea6abbd387209210b", 2571),
        192576: (1024, "a284438fc2395cf4a316dcca89d2397fc6b205fd68750de91cc1b5dfd1cecb95", 2571),
        193600: (1024, "174585f90895fb707974e13476ae6b16ce6e429ddc874f722ea330375c3b1bc8", 2571),
        194624: (1024, "ea02980da0ef6dff112d0cf08864caa6235db686a19b50e70cf6a3ceda6eb1b0", 2571),
        195648: (1024, "e4739eed819a29091b9eac378f69828c4029be90828b09f273dd0cdd70488bef", 2571),
        196672: (1024, "6018f63e6dc845d418e1c16131a88d650cb1ab2f648a5a1741368ba1ada1b683", 2571),
        197696: (1024, "9d9f919e6ece582f8ab1e423fe9722ee5d2d52c42877d6008fdf0e0b54acf948", 2571),
        198720: (1024, "4ae11a24136bf5a6b8798fb4dd71701067c2b46e6ac4ed906634c6f574a6d306", 2571),
        205888: (1024, "4f47f986856b32f28176a1e1d8a90f9e04e700d60b6dfc64a536af22b1c98aff", 2571),
        206912: (1024, "e9d185d22d0ec5a578496242b17f8620540ac2cdd659276c82460b2c3506852f", 2571)}
    rows, order, groups, consumed = [],[],[],set()
    for original in original_rows:
        r = original["extra"]["range"]
        start,count = r["start"],r["count"]
        if start not in originals:
            rows.append(original)
            continue
        assert (count,original["sha256"],original["bytes"]) == originals[start]
        checked_file(listed[original["bundle_path"]],original["sha256"],original["bytes"])
        child_ranges = [(start+128*j,min(128,count-128*j)) for j in range((count+127)//128)]
        children = [
            f"P196.NeutralNineCap.DepthChainProduction.Depth4.Split128V1.Source{first:06d}Count{width:06d}"
            for first,width in child_ranges]
        group = {"start":start,"count":count,"end_exclusive":start+count,
            "original_module":original["module"],"original_source_sha256":original["sha256"],
            "children":children,"facade":original["module"]}
        for index,name in enumerate(children+[original["module"]]):
            assert name in sources and name not in consumed and name not in bindings
            item = sources[name]
            child = index < len(children)
            first,width = child_ranges[index] if child else (start,count)
            role = "child" if child else "facade"
            assert item["module"] == name and item["endpoint"] == name[5:]+".valid"
            assert item["path"] == "sources/"+name.replace(".","/")+".lean"
            assert item["range"] == {"start":first,"count":width,"end_exclusive":first+width}
            assert item["source_class"] == "PROOF" and item["kernel_status"] == "NOT_RUN"
            assert item["private_decisions"] == (1 if child else 0)
            assert item["joins"] == (0 if child else len(children)-1)
            if child:
                assert item["kind"] == "NEW_PROOF_MODULE"
                assert item["original_module"] == original["module"]
            else:
                assert item["kind"] == "REPLACEMENT_UNATTEMPTED_PROOF_MODULE"
                assert item["original_source_sha256"] == original["sha256"]
            rows.append({"module":name,"bundle_path":prefix+item["path"],
                "sha256":item["sha256"],"bytes":item["bytes"],
                "imports":[D4,RETAINED]+([] if child else children),
                "endpoints":[item["endpoint"]],"options":LEAF_OPTIONS,
                "category":"d4_source","split128_role":role,
                "extra":{"range":{"kind":"source","depth":4,"start":first,"count":width,"parameter":PARAMETER},
                    "private_intervals":[{"start":first,"count":width}] if child else [],
                    "public_parameter":PARAMETER,
                    "expanded_public_type":f"forall (hI : {PARAMETER}), P196.PackedRankData.ValidRange ({D4_PREDICATE} hI) {first} {width}"},
                "source_scope":"Exact reviewed at-most128-index child of one originally unattempted D4 range; universal D2Inverse and original closed witness preserved. Strict gate pending." if child else
                    "Exact reviewed original-name D4 facade; typed joins of its same-cohort at-most128-index children preserve the original universal public statement. Strict gate pending."})
            order.append(name)
            consumed.add(name)
        groups.append(group)
    assert len(rows) == 489 and len(order) == 288 and consumed == set(sources)
    assert [g["start"] for g in groups] == [169024,170048,171072,172096,173120,174144,175168,176192,177216,178240,179264,180288,181312,182336,183360,184384,185408,186432,187456,188480,189504,190528,191552,192576,193600,194624,195648,196672,197696,198720,205888,206912]
    closure_path = checked_file(listed[expected["closure"]],
        "4d2b9414c95d2e1f72239001ad7618e3f1ac5b8838c05b1a0071529494f7801b",577578)
    closure = read_json(closure_path)
    assert closure["schema"] == "e8-d4-split128-fixed646-import-closure-v1"
    assert closure["status"] == "EXACT_SOURCE_METADATA_ONLY_NO_PROOF"
    assert closure["target_order"] == order and closure["missing_dependencies"] == []
    assert closure["accepted_targets_intersection"] == []
    assert closure["source_packet"] == {
        "sha256":digest(packet_path),"bytes":250984,
        "git_blob":"1fc79959837554d5da3394b339b502b404c72ced"}
    assert closure["accepted_input"] == dict(spec["accepted_input"],
        publication="18ca7cc527e7fcc8aae56ffacb028f653d26bbf1")
    selected_rows = {x["module"]:x for x in rows if x["module"] in consumed}
    required, walked = set(),set()
    def visit(name):
        if name in walked:
            return
        walked.add(name)
        if name in selected_rows:
            deps = selected_rows[name]["imports"]
        else:
            assert name in bindings
            required.add(name)
            deps = bindings[name]["imports"]
        for dep in deps:
            if dep.startswith("P196."):
                visit(dep)
    for name in order:
        visit(name)
    assert len(required) == 203 and sorted(required) == closure["required_accepted_modules"]
    assert closure["exact_accepted_records"] == {name:bindings[name] for name in sorted(required)}
    edges = [{"consumer":g["facade"],"prerequisite":name} for g in groups for name in g["children"]]
    assert closure["same_cohort_edges"] == edges
    assert closure["scope"] == {
        "new_children":256,"unattempted_facades":32,"public_endpoints":288,
        "private_decisions":256,"typed_joins":224,"original_unique_indices":32768,
        "external_accepted_dependency_count":203,"original_accepted_prefix_targets_scheduled":0,
        "original_suffix_prefix_dependencies":0}
    return rows,{
        "source_packet_sha256":digest(packet_path),"dependency_closure_sha256":digest(closure_path),
        "source_review_sha256":digest(listed[expected["source_review"]]),
        "source_checks_sha256":digest(listed[expected["source_checks"]]),
        "target_order":order,"groups":groups,"scope":copy.deepcopy(closure["scope"]),
        "external_required_modules":sorted(required),
        "original233_sources_preserved_as_evidence":True,
        "prior_suffix_targets_required_or_repeated":False,"new_acceptance_claimed":False}


def mixed_foundation_anchor(spec, listed, repo, base, bindings, intake, ancestry):
    """Bind original literal23 and Core8 cohorts through one actual646 ancestor."""
    a = spec["mixed_foundation"]
    assert set(a) == {"literal_source_plan","literal_input_plan","literal_receipt",
                      "literal_modules","core_transport","required_core_input"}
    lp = checked_file(listed[a["literal_source_plan"]],LITERAL_BASE_PLAN_SHA,337323)
    checked_file(at(repo,CI+"native11_source_pins.json"),LITERAL_BASE_PLAN_SHA,337323)
    ip = checked_file(listed[a["literal_input_plan"]],LITERAL_INPUT_PLAN_SHA,12829)
    rp = checked_file(listed[a["literal_receipt"]],LITERAL_RECEIPT_SHA,570994)
    mp = checked_file(listed[a["literal_modules"]],LITERAL_MODULES_SHA,1883976)
    tp = checked_file(listed[a["core_transport"]],CORE_TRANSPORT_SHA,5128)
    literal_plan,literal_input,literal_receipt,literal_modules,core_transport = (
        read_json(p) for p in (lp,ip,rp,mp,tp))
    literal_tuple = {"pairs":638,"source_plan_sha256":LITERAL_INPUT_PLAN_SHA,
        "intake_receipt_sha256":LITERAL_RECEIPT_SHA,"modules_sha256":LITERAL_MODULES_SHA}
    assert base["native_input"] == literal_tuple
    assert literal_plan["native_input"] == {"pairs":615,"source_plan_sha256":INPUT_PLAN_SHA,
        "intake_receipt_sha256":INPUT_RECEIPT_SHA,"modules_sha256":INPUT_MODULES_SHA}
    assert literal_plan["runner_sha256"] == NEW_GATE_SHA
    assert literal_plan["intake_sha256"] == B00_SHA and literal_plan["utility_sha256"] == UTILITY_SHA
    assert literal_plan["required_result_intake"] == base["required_result_intake"]
    assert literal_plan["runtime"] == base["runtime"] and literal_plan["limits"] == base["limits"]
    assert literal_plan["literal_partition_profile"] == base["literal_partition_profile"]
    assert (literal_input["intake_path"],literal_input["intake_sha256"]) == (RESULT_INTAKE_PATH,RESULT_INTAKE_SHA)
    assert literal_input["utility_sha256"] == UTILITY_SHA
    assert literal_receipt["status"] == SERIAL_INTAKE_STATUS
    assert literal_receipt["source_plan_sha256"] == digest(ip) and literal_receipt["modules_sha256"] == digest(mp)
    assert literal_receipt["pairs"] == len(literal_modules) == 638
    assert literal_receipt["reused_existing_pair_count"] == 615 and literal_receipt["accepted_target_count"] == 23
    assert literal_receipt["parent_master_status"] == "failed"
    assert all(literal_receipt[k] == 0 for k in (
        "compilers_invoked","checkers_invoked","graph_queries_invoked"))
    literal_artifact = literal_input["transport_artifact"]
    assert literal_receipt["artifact"] == literal_artifact and literal_artifact["master_status"] == "failed"
    assert literal_artifact["source_commit"] == LITERAL_BASE_HEAD
    assert literal_artifact["source_tree"] == LITERAL_BASE_TREE
    assert literal_artifact["source_plan_sha256"] == LITERAL_BASE_PLAN_SHA
    assert literal_artifact["native_run_id"] == "e8-native-depth4-partition-foundation11-51731625925"
    assert literal_artifact["baseline_pair_count"] == 615
    assert literal_artifact["baseline_source_plan_sha256"] == INPUT_PLAN_SHA
    assert literal_artifact["baseline_intake_receipt_sha256"] == INPUT_RECEIPT_SHA
    assert literal_artifact["baseline_modules_sha256"] == INPUT_MODULES_SHA
    literal_order = [
        DATA4+"LiteralChunks."+kind+f"{index:03d}"
        for kind,count in (("Rank",16),("Keep",4),("Kept",2)) for index in range(count)] + [DATA4]
    core_order = [ASSEMBLY+".Grouped.L000G"+f"{index:06d}" for index in range(5)] + [ASSEMBLY,TREE4,D4]
    assert literal_artifact["accepted_target_order"] == literal_order
    assert set(literal_artifact["accepted_targets"]) == set(literal_order)
    assert literal_artifact["accepted_pair_count"] == 638
    assert len(literal_plan["modules"]) == len(literal_plan["target_order"]) == 31
    assert literal_plan["target_order"][:23] == literal_order
    assert set(literal_plan["target_order"]) == set(literal_plan["modules"]) == set(literal_order+core_order)
    assert base["target_order"] == core_order and set(base["modules"]) == set(core_order)
    assert sum(len(x["endpoints"]) for x in base["modules"].values()) == 14
    assert core_transport["accepted_target_order"] == core_order
    assert set(core_transport["accepted_targets"]) == set(core_order)
    assert core_transport["accepted_pair_count"] == 646 and core_transport["baseline_pair_count"] == 638
    assert core_transport["master_status"] == "passed"
    assert core_transport["source_commit"] == CURRENT_BASE_HEAD
    assert core_transport["source_tree"] == CURRENT_BASE_TREE
    assert core_transport["source_plan_sha256"] == CURRENT_BASE_PLAN_SHA
    assert core_transport["native_run_id"] == "e8-native-depth4-partition-tree4core01-51761569115"
    assert core_transport["baseline_source_plan_sha256"] == LITERAL_INPUT_PLAN_SHA
    assert core_transport["baseline_intake_receipt_sha256"] == LITERAL_RECEIPT_SHA
    assert core_transport["baseline_modules_sha256"] == LITERAL_MODULES_SHA
    required = a["required_core_input"]
    assert set(required) == {"pairs","source_plan_sha256","intake_receipt_sha256","modules_sha256"}
    assert type(required["pairs"]) is int and required["pairs"] == 646
    assert required["source_plan_sha256"] == CORE_INPUT_PLAN_SHA
    assert all(isinstance(required[k],str) and re.fullmatch(r"[0-9a-f]{64}",required[k])
               for k in ("source_plan_sha256","intake_receipt_sha256","modules_sha256"))
    required_trail = {"pairs":646,"source_plan_sha256":required["source_plan_sha256"],
        "receipt_sha256":required["intake_receipt_sha256"],"modules_sha256":required["modules_sha256"]}
    assert required_trail in ancestry and 0 < len(ancestry) <= 64
    position = ancestry.index(required_trail)
    core_root = intake
    for _ in range(position):
        core_root = at(core_root,"parent_intake")
        assert core_root.is_dir() and not core_root.is_symlink()
    cp = checked_file(at(core_root,"source_pins.json"),CORE_INPUT_PLAN_SHA,6606)
    cr = checked_file(at(core_root,"intake_receipt.json"),required["intake_receipt_sha256"])
    cm = checked_file(at(core_root,"modules.json"),required["modules_sha256"])
    core_input,core_receipt,core_modules = (read_json(p) for p in (cp,cr,cm))
    assert (core_input["intake_path"],core_input["intake_sha256"]) == (RESULT_INTAKE_PATH,RESULT_INTAKE_SHA)
    assert core_input["utility_sha256"] == UTILITY_SHA
    assert core_input["runtime"] == base["runtime"] and core_input["limits"] == base["limits"]
    assert core_receipt["status"] == SERIAL_INTAKE_STATUS
    assert core_receipt["source_plan_sha256"] == digest(cp) and core_receipt["modules_sha256"] == digest(cm)
    assert core_receipt["pairs"] == len(core_modules) == 646
    assert core_receipt["reused_existing_pair_count"] == 638 and core_receipt["accepted_target_count"] == 8
    assert core_receipt["parent_master_status"] == "passed"
    assert all(core_receipt[k] == 0 for k in (
        "compilers_invoked","checkers_invoked","graph_queries_invoked"))
    core_artifact = core_input["transport_artifact"]
    assert core_receipt["artifact"] == core_artifact
    # Only the relocated original parent directory is runtime-specific.
    assert all(core_artifact[k] == value for k,value in core_transport.items()
               if k != "baseline_intake_prefix")
    core_parent = at(core_root,"parent_intake")
    assert core_parent.is_dir() and not core_parent.is_symlink()
    checked_file(at(core_parent,"source_pins.json"),LITERAL_INPUT_PLAN_SHA,12829)
    checked_file(at(core_parent,"intake_receipt.json"),LITERAL_RECEIPT_SHA,570994)
    checked_file(at(core_parent,"modules.json"),LITERAL_MODULES_SHA,1883976)
    assert core_receipt["parent_intake_receipt_sha256"] == LITERAL_RECEIPT_SHA
    assert core_receipt["chain_length"] == literal_receipt.get("chain_length",0)+1
    assert not set(core_order).intersection(literal_modules)
    assert set(core_modules) == set(literal_modules)|set(core_order)
    assert all(core_modules.get(name) == value for name,value in literal_modules.items())
    assert all(bindings.get(name) == value for name,value in core_modules.items())
    assert all(literal_plan["modules"][name] == base["modules"][name]
               for name in core_order if name != TREE4)
    assert literal_plan["modules"][TREE4]["sha256"] == ORIGINAL_TREE4_SHA
    assert base["modules"][TREE4]["sha256"] == REPAIRED_TREE4_SHA
    assert base["modules"][TREE4]["bytes"] == 752940
    assert base["modules"][D4]["sha256"] == D4_SHA and base["modules"][D4]["bytes"] == 2808
    origins,foundation_sources = {},{}
    for label,order,source_plan,accepted_map,artifact in (
            ("literal23",literal_order,literal_plan,literal_modules,literal_artifact),
            ("core8",core_order,base,core_modules,core_artifact)):
        shared = None
        for name in order:
            item,binding,wanted = source_plan["modules"][name],accepted_map[name],artifact["accepted_targets"][name]
            checked_file(at(repo,item["path"]),item["sha256"],item["bytes"])
            assert item["module"] == name and item["path"] == SOURCE_PREFIX+"/"+name.replace(".","/")+".lean"
            assert binding["source_sha256"] == item["sha256"] == wanted["source_sha256"]
            assert binding["object_sha256"] == wanted["object_sha256"]
            assert binding["imports"] == item["imports"] and binding["endpoints"] == item["endpoints"]
            pv = binding["provenance"]
            assert pv["kind"] == "INDIVIDUAL_PASSED_TARGET_FROM_PINNED_NATIVE_BATCH"
            assert pv["definition_only"] is item["definition_only"] is (label == "literal23")
            assert pv["classification"] == item["classification"]
            assert pv["new_mathematical_credit_in_original_batch"] is item["new_mathematical_credit"]
            assert pv["original_source_binding"] == item
            assert pv["source_commit"] == artifact["source_commit"] and pv["source_tree"] == artifact["source_tree"]
            assert pv["native_run_id"] == artifact["native_run_id"]
            assert pv["master_sha256"] == artifact["execution_sha256"]
            assert pv["native_context_sha256"] == artifact["native_context_sha256"]
            assert pv["target_receipt_sha256"] == wanted["receipt_sha256"]
            assert pv["original_input_map_sha256"] == artifact["baseline_modules_sha256"]
            assert pv["native_source_commit_is_not_publication_identity"] is True
            ns,packet = pv["native_source_binding"],artifact["native_source_packet"]
            assert ns == {"base_commit":"d788998ed6ac44d7ec5c3549ab48990e47ec417d",
                "packet_manifest_sha256":packet["manifest_sha256"],
                "bundle_sha256":packet["bundle_sha256"],"delta_sha256":packet["delta_sha256"]}
            for digest_value in (binding["source_sha256"],binding["object_sha256"],
                                 pv["master_sha256"],pv["native_context_sha256"],
                                 pv["target_receipt_sha256"],ns["packet_manifest_sha256"],ns["delta_sha256"]):
                assert re.fullmatch(r"[0-9a-f]{64}",digest_value)
            origin = {k:copy.deepcopy(pv[k]) for k in ("source_commit","source_tree","native_run_id",
                "master_sha256","native_context_sha256","original_input_map_sha256",
                "native_source_binding","publication_commit")}
            if shared is None:
                shared = origin
            else:
                assert origin == shared
            foundation_sources[name] = copy.deepcopy(item)
        assert shared is not None
        origins[label] = {"original_origin":shared,"source_plan_sha256":artifact["source_plan_sha256"],
            "original_master_status":artifact["master_status"],"accepted_target_order":order}
    assert len(foundation_sources) == 31 and origins["literal23"] != origins["core8"]
    result = {"schema":"e8-literal23-core8-mixed-foundation-origin-v1",
        "literal638_input":literal_tuple,"required_actual646_input":copy.deepcopy(required),
        "cohorts":origins,"all_original638_records_preserved":True,
        "all_actual646_records_preserved":True,"original_receipts_rewritten":False,
        "accepted_d3_summary_modules":core_order[:6],"new_proof_acceptance_claimed":False}
    assert spec["accepted_foundation_origins"] == result
    return result,foundation_sources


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
    assert not os.path.lexists(out)
    spec_path = checked_file(at(bundle,"specification.json"),args.specification_sha256)
    spec = read_json(spec_path)
    assert spec["schema"] == "e8-d4-remaining189-split128-cohort-source-staging-inputs-v1"
    assert spec["stager_sha256"] == digest(Path(__file__).resolve())
    assert spec["exclusive_checkout_ownership"] is True and spec["immutable_inputs_during_staging"] is True
    assert spec["expected_repo_head"] == CURRENT_BASE_HEAD and spec["expected_repo_tree"] == CURRENT_BASE_TREE
    assert git(repo,"rev-parse","HEAD").decode().strip() == CURRENT_BASE_HEAD
    assert git(repo,"rev-parse","HEAD^{tree}").decode().strip() == CURRENT_BASE_TREE
    batch_id = spec["batch_id"]
    assert re.fullmatch(r"[a-z0-9][a-z0-9_-]{0,63}",batch_id)
    paths = spec["control_paths"]
    assert paths == {
        "stager":CI+batch_id+"_stage_sources.py",
        "specification":CI+batch_id+"_staging_inputs.json",
        "accepted_input":CI+batch_id+"_accepted_input_source_pins.json"}
    before_status = status(repo)
    assert all(code == "??" and path == paths["accepted_input"] for code,path in before_status)
    base_item = spec["base_plan"]
    assert base_item == {"path":CI+"tree4_core01_source_pins.json","sha256":CURRENT_BASE_PLAN_SHA,"bytes":310906}
    base_path = checked_file(at(repo,base_item["path"]),base_item["sha256"],base_item["bytes"])
    base = read_json(base_path)
    assert base["execution_mode"] == "native" and base["scope"]["graph_query"] is False
    controls = spec["controls"]
    assert controls["runner_path"] == args.runner_relative
    for key in ("runner_sha256","utility_sha256","utility_path","limits","runtime"):
        assert base[key] == controls[key]
    assert (base["runner_sha256"],base["intake_sha256"],base["utility_sha256"]) == (NEW_GATE_SHA,RESULT_INTAKE_SHA,UTILITY_SHA)
    assert base["required_result_intake"] == {"path":RESULT_INTAKE_PATH,"sha256":RESULT_INTAKE_SHA,"bytes":55258}
    assert (controls["runner_path"],controls["intake_path"],controls["intake_sha256"]) == (NEW_GATE_PATH,RESULT_INTAKE_PATH,RESULT_INTAKE_SHA)
    assert base["runtime"]["compiler_sha256"] == EXPECTED_COMPILER
    assert base["runtime"]["checker_sha256"] == EXPECTED_CHECKER
    assert base["runtime"]["lean_release"] == "leanprover/lean4:v4.19.0"
    runner = checked_file(at(repo,args.runner_relative),NEW_GATE_SHA)
    checked_file(at(repo,base["intake_path"]),RESULT_INTAKE_SHA,55258)
    checked_file(at(repo,ORIGINAL_INPUT_PATH),B00_SHA)
    checked_file(at(repo,controls["intake_path"]),RESULT_INTAKE_SHA,55258)
    checked_file(at(repo,base["utility_path"]),UTILITY_SHA)
    if "runner_path" in base:
        assert base["runner_path"] == args.runner_relative
    listed = {}
    for item in spec["files"]:
        assert set(item) == {"path","sha256","bytes"} and item["path"] not in listed
        assert type(item["bytes"]) is int and item["bytes"] >= 0
        listed[item["path"]] = checked_file(at(bundle,item["path"]),item["sha256"],item["bytes"])
    assert {q.relative_to(bundle).as_posix() for q in bundle.rglob("*") if q.is_file()} == set(listed)|{"specification.json"}
    assert args.intake_receipt_relative == "intake_receipt.json" and args.payload_relative == "payload"
    input_plan = checked_file(at(intake,"source_pins.json"),args.input_plan_sha256)
    receipt_path = checked_file(at(intake,args.intake_receipt_relative),args.intake_receipt_sha256)
    map_path = checked_file(at(intake,"modules.json"),args.modules_sha256)
    input_record,receipt,bindings = (read_json(x) for x in (input_plan,receipt_path,map_path))
    pairs = len(bindings)
    input_tuple = {"pairs":pairs,"source_plan_sha256":args.input_plan_sha256,
        "intake_receipt_sha256":args.intake_receipt_sha256,"modules_sha256":args.modules_sha256}
    assert pairs == 646 and spec["accepted_input"] == input_tuple and spec["expected_reused_pairs"] == pairs
    assert receipt["pairs"] == pairs and receipt["source_plan_sha256"] == args.input_plan_sha256
    assert receipt["modules_sha256"] == args.modules_sha256 and receipt["status"] == SERIAL_INTAKE_STATUS
    assert all(receipt[k] == 0 for k in ("compilers_invoked","checkers_invoked","graph_queries_invoked"))
    for key in ("intake_path","intake_sha256","utility_path","utility_sha256"):
        assert input_record[key] == controls[key]
    assert input_record["runtime"] == base["runtime"] and input_record["limits"] == base["limits"]
    payload = at(intake,args.payload_relative)
    assert payload.is_dir()
    for name,binding in bindings.items():
        assert re.fullmatch(r"P196(?:\.[A-Za-z0-9_]+)+",name)
        checked_file(at(payload,binding["source"]),binding["source_sha256"])
        checked_file(at(payload,binding["object"]),binding["object_sha256"])
        assert all(dep in bindings for dep in binding["imports"] if dep.startswith("P196."))
    assert bindings[D3]["source_sha256"] == D3_SHA and bindings[D4]["source_sha256"] == D4_SHA
    original_base = read_json(checked_file(at(repo,CI+"native10_source_pins.json"),BASE_PLAN_SHA,422261))
    anchor = native10_anchor(spec,listed,original_base,bindings,intake)
    assert spec["native10_passed_inputs"] == anchor["original_target_order"]
    foundation_origins,foundation_sources = mixed_foundation_anchor(
        spec,listed,repo,base,bindings,intake,anchor["ancestry"])
    assert spec["source_prefix"] == SOURCE_PREFIX
    assert spec["evidence_prefix"] == EVIDENCE_PREFIX+batch_id
    rows,assembly = assembly_records(spec,listed,bindings,anchor["ancestry"])
    split_rows,split128 = split128_records(spec,listed,d4_records(spec,listed),bindings)
    rows += split_rows
    assert len(rows) == 495 and sum(len(x["endpoints"]) for x in rows) == 496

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

    by_name,source_bindings,universe_targets = {},{},[]
    for x in rows:
        name = x["module"]
        assert name not in by_name and re.fullmatch(r"P196(?:\.[A-Za-z0-9_]+)+",name)
        src = checked_file(listed[x["bundle_path"]],x["sha256"],x["bytes"])
        text = src.read_text(encoding="utf-8")
        assert imports(text) == x["imports"]
        assert re.findall(r"^set_option .+$",text,re.M) == x["options"]
        assert not re.search(r"\b(sorry|admit|axiom|native_decide|implemented_by)\b",text)
        if x["category"] == "d4_source":
            assert printed_endpoints(text) == x["endpoints"]
            r = x["extra"]["range"]
            pattern = (r"theorem\s+valid\s*\(hI\s*:\s*D2Inverse\)\s*:\s*ValidRange\s*"
                       r"\(sourceCheck4\s+hI\)\s*"+str(r["start"])+r"\s+"+str(r["count"])+r"\b")
            assert re.search(pattern,text), name
        else:
            scoped_endpoints(text,x["endpoints"])
            for endpoint in x["endpoints"]:
                local = endpoint.rsplit(".",1)[1]
                assert re.search(r"theorem\s+"+re.escape(local)+r"\s*\(hI\s*:\s*"+re.escape(PARAMETER)+r"\)",text),name
        item = {"module":name,"path":SOURCE_PREFIX+"/"+name.replace(".","/")+".lean",
            "sha256":x["sha256"],"bytes":x["bytes"],"imports":x["imports"],
            "endpoints":x["endpoints"],"classification":NEW,"definition_only":False,
            "new_mathematical_credit":True,"options":x["options"],"source_scope":x["source_scope"]}
        assert not set(item).intersection(x["extra"])
        item.update(copy.deepcopy(x["extra"]))
        source_bindings[name] = item
        r = item["range"]
        role = ("d4_split128_"+x["split128_role"] if "split128_role" in x else
            ("d4_leaf" if x["category"] == "d4_source" else ("d3_full" if name == ASSEMBLY else "d3_group")))
        universe_targets.append({"role":role,"start":r["start"],"count":r["count"],
            "parameter":PARAMETER,"source_binding":copy.deepcopy(item)})
        by_name[name] = x
    expected_universe = {
        "schema":"e8-reviewed-d3-d4-split128-target-universe-v1",
        "status":"SOURCE_UNIVERSE_ONLY_NO_PROOF_ACCEPTANCE",
        "common_parent":copy.deepcopy(input_tuple),
        "parameter":PARAMETER,"d3_namespace":ASSEMBLY_NS,
        "d4_inventory_sha256":D4_INVENTORY_SHA,"assembly_generator_sha256":ASSEMBLER_SHA,
        "d3_input_manifest_sha256":assembly["input_manifest_sha256"],
        "d3_assembly_manifest_sha256":assembly["source_manifest_sha256"],
        "split128_source_packet_sha256":split128["source_packet_sha256"],
        "targets":universe_targets}
    # Equality to this exact schema excludes future commit/tree/context/plan
    # hashes. Actual shared freeze and per-child plan pins belong to later fan-in.
    universe_path = listed[spec["target_universe"]]
    universe = read_json(universe_path)
    assert universe == expected_universe
    universe_review_path = listed[spec["target_universe_review"]]
    universe_review = read_json(universe_review_path)
    assert universe_review["schema"] == "e8-d3-d4-split128-target-universe-review-v1"
    assert universe_review["status"] == "PASS_SOURCE_AND_COHORT_SCOPE_REVIEW_ONLY"
    assert universe_review["universe_sha256"] == digest(universe_path)
    assert universe_review["universe_bytes"] == universe_path.stat().st_size
    assert universe_review["d3_input_manifest_sha256"] == assembly["input_manifest_sha256"]
    assert universe_review["d3_assembly_manifest_sha256"] == assembly["source_manifest_sha256"]
    assert universe_review["d4_inventory_sha256"] == D4_INVENTORY_SHA
    assert universe_review["assembly_generator_sha256"] == ASSEMBLER_SHA
    assert universe_review["parameter"] == PARAMETER
    assert universe_review["approved_role_counts"] == {
        "d3_group":5,"d3_full":1,"d4_leaf":201,"d4_split128_child":256,"d4_split128_facade":32}
    assert universe_review["split128_source_packet_sha256"] == split128["source_packet_sha256"]
    assert universe_review["source_only"] is True and universe_review["acceptance_claimed"] is False
    assert isinstance(universe_review["reviewer"],str) and universe_review["reviewer"]
    already = []
    for name in source_bindings:
        if name in bindings:
            x,b = by_name[name],bindings[name]
            assert (b["source_sha256"],b["imports"],b["endpoints"]) == (x["sha256"],x["imports"],x["endpoints"])
            assert b["provenance"]["definition_only"] is False
            already.append(name)
    assert assembly["target_order"] == foundation_origins["accepted_d3_summary_modules"]
    assert all(name in already for name in assembly["target_order"])
    assert all(source_bindings[name] == base["modules"][name] for name in assembly["target_order"])
    cohorts = spec["cohorts"]
    assert isinstance(cohorts,list) and len(cohorts) == 1
    assert cohorts[0]["target_order"] == split128["target_order"] and len(split128["target_order"]) == 288
    ids,branches,plan_paths,selected = set(),set(),set(),set()
    orders,selected_d4,selected_d4_facades,endpoint_total = {},[],[],0
    d3_order = assembly["target_order"]
    d4_order = [x["module"] for x in rows if x["category"] == "d4_source"]
    for c in cohorts:
        assert set(c) == {"id","branch","output_plan_path","d3_modules","d4_modules",
                         "target_order","expected_endpoint_count"}
        cid = c["id"]
        assert cid == "e8-d4-remaining189-split128-05"
        assert re.fullmatch(r"[a-z0-9][a-z0-9_-]{0,63}",cid) and cid not in ids
        assert c["branch"] == "e8-native-source/"+cid and c["branch"] not in branches
        assert c["output_plan_path"] == CI+cid+"_source_pins.json"
        assert c["output_plan_path"] not in plan_paths
        assert c["d3_modules"] == []
        assert c["d3_modules"] == [n for n in d3_order if n in set(c["d3_modules"])]
        assert c["d4_modules"] == [n for n in d4_order if n in set(c["d4_modules"])]
        order = c["d3_modules"]+c["d4_modules"]
        assert order == c["target_order"] and 0 < len(order) == len(set(order))
        assert not set(order).intersection(selected) and not set(order).intersection(bindings)
        ready = set(bindings)
        for name in order:
            x = by_name[name]
            assert all(dep in ready for dep in x["imports"] if dep.startswith("P196.")),(
                "Original cohort cannot import a sibling's future result",cid,name)
            ready.add(name)
            if x["category"] == "d4_source":
                r = x["extra"]["range"]
                assert x["split128_role"] in ("child","facade")
                ledger = selected_d4 if x["split128_role"] == "child" else selected_d4_facades
                ledger.append((r["start"],r["start"]+r["count"],name,cid))
        eps = sum(len(by_name[n]["endpoints"]) for n in order)
        assert type(c["expected_endpoint_count"]) is int and c["expected_endpoint_count"] == eps
        assert not os.path.lexists(at(repo,c["output_plan_path"]))
        ids.add(cid);branches.add(c["branch"]);plan_paths.add(c["output_plan_path"])
        selected.update(order);orders[cid] = order;endpoint_total += eps
    for left,right in zip(sorted(selected_d4),sorted(selected_d4)[1:]):
        assert left[1] <= right[0],("D4 sibling interval overlap",left,right)
    assert len(selected_d4) == 256 and len(selected_d4_facades) == 32
    assert sum(right-left for left,right,_,_ in selected_d4) == 32768
    for group in split128["groups"]:
        children = [(left,right,name) for left,right,name,_ in selected_d4 if name in group["children"]]
        assert sorted(children) == [
            (group["start"]+128*j,min(group["end_exclusive"],group["start"]+128*(j+1)),name)
            for j,name in enumerate(group["children"])]
        assert (group["start"],group["end_exclusive"],group["facade"],cohorts[0]["id"]) in selected_d4_facades
    assert spec["expected_target_count"] == len(selected) == 288
    assert spec["expected_endpoint_count"] == endpoint_total == 288
    assert spec["selected_complete_universe"] is ((selected|set(already)) == set(by_name))
    # All original D3 imports are checked above. In particular, final summary
    # groups must be original earlier targets of THIS cohort, or actual inputs.
    selected_order = [n for c in cohorts for n in orders[c["id"]]]
    sources,modules_by_cohort = [],{}
    for c in cohorts:
        modules = {}
        for name in orders[c["id"]]:
            x = by_name[name]
            destination = SOURCE_PREFIX+"/"+name.replace(".","/")+".lean"
            assert not os.path.lexists(at(repo,destination))
            item = copy.deepcopy(source_bindings[name])
            assert item["path"] == destination
            modules[name] = item
            sources.append((listed[x["bundle_path"]],destination,None))
        modules_by_cohort[c["id"]] = modules

    evidence = list(copy.deepcopy(base["evidence"]))
    support = list(copy.deepcopy(base["support_files"]))
    scheduled,seen = [],{}
    for item in [x for m in modules_by_cohort.values() for x in m.values()]+evidence+support:
        assert item["path"] not in seen,("Duplicate existing source/evidence path",item["path"])
        seen[item["path"]] = item["sha256"]
    def add_evidence(src,destination):
        h = digest(src)
        assert destination not in seen and not os.path.lexists(at(repo,destination))
        item = {"path":destination,"sha256":h,"bytes":src.stat().st_size}
        evidence.append(item);seen[destination] = h
        scheduled.append((src,destination,None))
    target_source_relatives = {by_name[n]["bundle_path"] for n in selected}
    for relative,src in listed.items():
        if relative not in target_source_relatives:
            add_evidence(src,spec["evidence_prefix"]+"/"+relative)
    add_evidence(base_path,spec["evidence_prefix"]+"/original_core8_source_pins.json")
    add_evidence(receipt_path,spec["evidence_prefix"]+"/actual_accepted_input_receipt.json")
    add_evidence(map_path,spec["evidence_prefix"]+"/actual_accepted_input_modules.json")
    add_evidence(input_plan,spec["evidence_prefix"]+"/actual_accepted_input_source_pins.json")
    for src,destination in ((Path(__file__).resolve(),paths["stager"]),(spec_path,paths["specification"])):
        assert destination not in seen and not os.path.lexists(at(repo,destination))
        support.append({"path":destination,"sha256":digest(src),"bytes":src.stat().st_size})
        seen[destination] = digest(src);scheduled.append((src,destination,None))
    input_repo = at(repo,paths["accepted_input"])
    assert paths["accepted_input"] not in seen
    if input_repo.exists():
        checked_file(input_repo,args.input_plan_sha256)
    else:
        scheduled.append((input_plan,paths["accepted_input"],None))
    for path in plan_paths:
        assert path not in seen and path not in set(paths.values())
        assert not os.path.lexists(at(repo,path))
    def descriptor(relative):
        src = listed[relative]
        return {"path":spec["evidence_prefix"]+"/"+relative,"sha256":digest(src),"bytes":src.stat().st_size}
    shared_evidence = {
        "target_universe":descriptor(spec["target_universe"]),
        "target_universe_review":descriptor(spec["target_universe_review"]),
        "d4_source_inventory":descriptor(spec["depth4"]["inventory"]),
        "d3_input_manifest":descriptor(spec["assembly"]["input_manifest"]),
        "d3_source_manifest":descriptor(spec["assembly"]["source_manifest"]),
        "d3_manifest_build_receipt":descriptor(spec["assembly"]["manifest_build_receipt"])}
    plans = {}
    allowed_changes = {
        "status","native_input","modules","target_order","target_counts","scope",
        "native_d4_cohort_staging","evidence","support_files","branch","proposal_parent_commit",
        "source_restoration_policy","actual_intake_control","intake_path","intake_sha256"}
    for c in cohorts:
        cid,order = c["id"],orders[c["id"]]
        modules = modules_by_cohort[cid]
        plan = copy.deepcopy(base)
        plan["status"] = "SOURCE_READY_NOT_RUN"
        plan["native_input"] = copy.deepcopy(input_tuple)
        plan["intake_path"],plan["intake_sha256"] = RESULT_INTAKE_PATH,RESULT_INTAKE_SHA
        plan["modules"],plan["target_order"] = modules,order
        plan["target_counts"] = {
            "modules":len(order),"restoration_modules":0,"new_proof_modules":len(order),
            "literal_data_modules":0,"printed_endpoints":c["expected_endpoint_count"],
            "restored_endpoints":0,"new_endpoints":c["expected_endpoint_count"]}
        plan["branch"] = c["branch"]
        plan["proposal_parent_commit"] = CURRENT_BASE_HEAD
        plan["source_restoration_policy"]["reused_input_pairs"] = pairs
        plan["actual_intake_control"] = {
            "status":receipt["status"],"pairs":pairs,"intake_source_sha256":RESULT_INTAKE_SHA,
            "source_plan_sha256":args.input_plan_sha256,
            "intake_receipt_sha256":args.intake_receipt_sha256,
            "modules_sha256":args.modules_sha256,
            "compiler_calls":0,"checker_calls":0,"graph_queries":0}
        d4_selected = [by_name[n] for n in c["d4_modules"]]
        plan["scope"] = {
            "graph_query":False,"reused_pairs":pairs,"cohort_id":cid,
            "d3_source_domain":78964,"d4_source_domain":237443,
            "d3_assembly_modules_pending":len(c["d3_modules"]),
            "d3_assembly_endpoints_pending":sum(len(by_name[n]["endpoints"]) for n in c["d3_modules"]),
            "d4_source_modules_pending":len(d4_selected),
            "d4_source_indices_pending":sum(x["extra"]["range"]["count"] for x in d4_selected
                if x["split128_role"] == "child"),
            "d4_facade_modules_pending":32,"d4_typed_joins_pending":224,
            "d4_module_range_indices_including_facades":65536,
            "d4_private_decisions_pending":sum(len(x["extra"]["private_intervals"]) for x in d4_selected),
            "maximum_private_decision_indices":128,"maximum_private_decisions_per_module":1,
            "maximum_d4_module_indices":1024,"public_parameter":PARAMETER,
            "native10_original_passed_prefix_is_input":True,
            "native11_original23_literal_prefix_is_input":True,
            "core8_original_eight_target_result_is_input":True,
            "actual646_foundation_ancestor_required":True,
            "d3_assembly_modules_reused":6,"d3_assembly_endpoints_reused":7,
            "full_d3_range_assembly_is_actual_input":True,
            "same_cohort_or_actual_input_dependencies_only":True,
            "normalization_export":False,"accepted_sources_repeated":False,
            "pending_full_d3_range_assembly_included":ASSEMBLY in order,
            "full_d3_range_assembly_acceptance_claimed":False,
            "full_d4_range_assembly_included":False,"HeadRigid7_proved":False,
            "physical_return_exclusion_proved":False,"P196_status":"UNDECIDED"}
        plan["native_d4_cohort_staging"] = {
            "specification_sha256":args.specification_sha256,"base_plan_sha256":CURRENT_BASE_PLAN_SHA,
            "original_stager_sha256":ORIGINAL_STAGER_SHA,"cohort_id":cid,
            "base_plan_scope_preserved_as_history":base["scope"],
            "base_descriptive_metadata_history":{k:base[k] for k in (
                "branch","proposal_parent_commit","source_restoration_policy","actual_intake_control")},
            "inherited_prior_staging_fields_are_historical":True,
            "native10_anchor":anchor,"mixed_foundation_origins":foundation_origins,
            "shared_evidence":shared_evidence,"split128_repair":copy.deepcopy(split128),
            "approved_target_universe_modules":495,"approved_target_universe_endpoints":496,
            "universe_currently_accepted_modules":already,
            "explicit_selected_cohorts":copy.deepcopy(cohorts),
            "selected_complete_universe":spec["selected_complete_universe"],
            "all_new_targets_uncompiled":True,"new_acceptance_claimed":False,
            "same_batch_predecessors_require_successful_strict_gates":True,
            "future_common_freeze_and_child_contexts_not_created":True,
            "fanin_adapter_is_not_an_input_or_control":True}
        plan["evidence"],plan["support_files"] = copy.deepcopy(evidence),copy.deepcopy(support)
        assert plan["runtime"] == base["runtime"] and plan["limits"] == base["limits"]
        assert plan["historical_attempts"] == base["historical_attempts"]
        assert all(plan.get(k)==base.get(k) for k in set(plan)|set(base) if k not in allowed_changes)
        plans[cid] = plan
    # Every inherited control/evidence member still matches before any write.
    for item in base["evidence"]+base["support_files"]:
        checked_file(at(repo,item["path"]),item["sha256"],item["bytes"])
    assert len({destination for _,destination,_ in scheduled+sources}) == len(scheduled)+len(sources)
    assert not plan_paths.intersection(destination for _,destination,_ in scheduled+sources)
    out.mkdir(parents=True)
    review_path = out/"STAGING_REVIEW.json"
    record = {
        "schema":"e8-d4-remaining189-split128-cohort-source-staging-review-v1","status":"STAGING_STARTED",
        "base_head":CURRENT_BASE_HEAD,"base_tree":CURRENT_BASE_TREE,"base_plan_sha256":CURRENT_BASE_PLAN_SHA,
        "specification_sha256":args.specification_sha256,"helper_sha256":digest(Path(__file__).resolve()),
        "initial_git_status":before_status,"native_input":input_tuple,
        "native10_anchor":anchor,"mixed_foundation_origins":foundation_origins,
        "reused_pairs_bytes_checked":pairs,
        "shared_evidence":shared_evidence,"cohort_selections":cohorts,
        "selected_target_count":len(selected),"selected_endpoint_count":endpoint_total,
        "universe_currently_accepted_modules":already,"selected_d4_intervals":sorted(selected_d4),
        "selected_d4_facades":sorted(selected_d4_facades),"split128_repair":copy.deepcopy(split128),
        "facades_cover_their_children_exactly":True,
        "source_interval_overlap":False,"import_closure_pass":True,
        "same_original_cohort_dependency_order":True,
        "source_plan_outputs":{},"writes":[],
        "compiler_invoked":False,"checker_invoked":False,"intake_invoked":False,
        "generator_invoked":False,"predicate_evaluated":False,"catalog_invoked":False,
        "git_mutation":False,"source_commit_or_context_created":False,
        "fanin_invoked":False,"all_new_targets_uncompiled":True}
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
        for src,destination,expected_old in scheduled:
            install(src,destination,expected_old)
        for src,destination,expected_old in sources:
            install(src,destination,expected_old)
        for c in cohorts:
            path = at(repo,c["output_plan_path"])
            assert not os.path.lexists(path)
            atomic_json(path,plans[c["id"]])
            pin = {"path":c["output_plan_path"],"sha256":digest(path),"bytes":path.stat().st_size}
            record["writes"].append(dict(pin,replaced_original_sha256=None))
            record["source_plan_outputs"][c["id"]] = pin
            atomic_json(review_path,record)
        for plan in plans.values():
            for item in list(plan["modules"].values())+plan["evidence"]+plan["support_files"]:
                checked_file(at(repo,item["path"]),item["sha256"],item["bytes"])
        for item in spec["files"]:
            checked_file(at(bundle,item["path"]),item["sha256"],item["bytes"])
        checked_file(spec_path,args.specification_sha256)
        checked_file(input_plan,args.input_plan_sha256)
        checked_file(receipt_path,args.intake_receipt_sha256)
        checked_file(map_path,args.modules_sha256)
        checked_file(base_path,base_item["sha256"],base_item["bytes"])
        checked_file(runner,NEW_GATE_SHA)
        assert git(repo,"rev-parse","HEAD").decode().strip() == CURRENT_BASE_HEAD
        assert git(repo,"rev-parse","HEAD^{tree}").decode().strip() == CURRENT_BASE_TREE
        allowed_paths = {x["path"] for x in record["writes"]}|{paths["accepted_input"]}
        after_status = status(repo)
        assert all(path in allowed_paths for _,path in after_status)
        assert all(code=="??" for code,path in after_status)
        for item in foundation_sources.values():
            checked_file(at(repo,item["path"]),item["sha256"],item["bytes"])
        record.update(status="STAGED_SOURCE_ONLY_NOT_RUN",final_git_status=after_status,
                      all_accepted_source_files_preserved=True)
    except BaseException as error:
        record.update(status="STAGING_FAILED_PRESERVED",error=repr(error),traceback=traceback.format_exc())
        raise
    finally:
        atomic_json(review_path,record)
    print(json.dumps({"status":record["status"],"source_plans":record["source_plan_outputs"],
                      "selected_targets":len(selected),"reused_pairs":pairs,
                      "review":str(review_path),"review_sha256":digest(review_path)},sort_keys=True))


if __name__ == "__main__":
    main()

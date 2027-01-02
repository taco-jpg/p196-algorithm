#!/usr/bin/env python3
"""Owned public-runner refusal fixtures. No Lean or historical artifact is used."""
from pathlib import Path
import copy
import importlib.util
import json
import os
import sys
import tempfile
import unittest

def module(name):
    path=Path(__file__).with_name(name+".py")
    spec=importlib.util.spec_from_file_location(name,path)
    value=importlib.util.module_from_spec(spec);spec.loader.exec_module(value);return value
C=module("public_common");P=module("public_products");R=module("public_report")
CAPS={"max_files":65536,"max_file_bytes":2147483648,"max_total_bytes":68719476736}
def success():
    return {"status":"PASSED","returncode":0,"complete_streams":True,"overflow":False,
            "interrupted_signal":None,"cleanup":{"killed":[],"remaining":{}}}
def plan_model():
    modules={"P196.A","P196.B","P196.C","P196.D"}
    graph={"P196.A":[],"P196.B":["P196.A"],"P196.C":["P196.A"],"P196.D":["P196.C"]}
    return P.plan(modules,graph,{n:1 for n in modules})
def payload(path,names):
    for module in names:
        for extension in (".olean",".trace"):
            p=path/("lib/lean/"+module.replace(".","/")+extension)
            p.parent.mkdir(parents=True,exist_ok=True);p.write_bytes((module+extension).encode())
def products(root):
    selection=plan_model();base=root/"products";base.mkdir()
    provider={"GITHUB_REPOSITORY":"fixture/repo","GITHUB_SHA":"a"*40,"GITHUB_RUN_ID":"1",
              "GITHUB_RUN_ATTEMPT":"1","GITHUB_WORKFLOW":"fixture","GITHUB_JOB":"verify"}
    source={"fixture":True};runtime={"fixture":True}
    for i,part in enumerate(selection["partitions"]):
        build=root/("build"+str(i));build.mkdir();payload(build,part["closure"])
        phase=success();phase["argv"]=["lake","build",*part["targets"]]
        P.emit(build,base/str(i),selection,i,source,runtime,{**provider,"GITHUB_JOB":"compile"+str(i)},phase,CAPS)
    evidence=root/"evidence";evidence.mkdir()
    return base,root/"merged",selection,source,runtime,provider,CAPS,evidence
def alter_manifest(arguments,index,change):
    path=arguments[0]/str(index)/"manifest.json";value=C.strict(path.read_bytes());change(value);path.write_bytes(C.encoded(value))
def report_model():
    module="P196.A";h="a"*64;native=C.pin(b"owned-native-fixture");context=C.pin(b"owned-context-fixture")
    source={"modules_sha256":{module:h},"registry":{"allowed_axioms":sorted(C.ALLOWED_AXIOMS),"projects":{"test":{"endpoints":["T.result"]}}},
            "registry_sha256":"b"*64,"source_tree_sha256":"c"*64}
    config={"snapshot":{"commit":"d"*40},"toolchain":"leanprover/lean4:v4.19.0","expected_modules":1,
            "native_files":{name:{"sha256":"e"*64} for name in ("tools/verify.py","tools/lean_source.py","tools/registry_fragments.py")}}
    runtime={"compiler_version":"owned fixture only","context":context,"checker_native":native}
    obj={"module":module,"olean":C.pin(b"owned-olean"),"trace":C.pin(b"owned-trace"),"replay_key":"f"*64}
    call=success();call["metadata"]={"kind":"checker","original_arguments":[module],"effective_arguments":[module],
            "context":context,"native":native,"object_before":obj,"object_after":copy.deepcopy(obj),
            "per_module_wall_seconds":1200,"per_module_address_space":8589934592}
    report={"status":"passed","mode":"full","base":None,"source_commit":"d"*40,"toolchain":config["toolchain"],
            "compiler_version":runtime["compiler_version"],"registry_sha256":source["registry_sha256"],
            "source_tree_sha256":source["source_tree_sha256"],"source_modules_sha256":source["modules_sha256"],
            "verification_script_sha256":"e"*64,"verification_support_sha256":{"lean_source.py":"e"*64,"registry_fragments.py":"e"*64},
            "allowed_axioms":sorted(C.ALLOWED_AXIOMS),"registered_projects":1,"registered_endpoint_entries":1,
            "kernel_replay_batch_size":1,"requested_build_modules":[module],"requested_audit_projects":["test"],"errors":[],
            "phases":{"rules":{"status":"passed","errors":[]},"build":{"status":"passed","returncode":0,"selected_module_count":1,
                       "complete_streams":{"schema":"p196.native-build.complete-streams.v1","complete":True,"overflow":False,"errors":[],
                                           "argv":["lake","build"],"process_started":True,"returncode":0}},
                      "kernel_replay":{"status":"passed","module_count":1,"requested_replay_count":1,"accepted_unchanged_count":0,
                          "incomplete_count":0,"batch_size":1,"errors":[],"accepted_module_keys":{module:"f"*64}},
                      "axioms":{"status":"passed","errors":[],"endpoint_entries_checked":1}},
            "endpoint_audits":{"test":{"requested":["T.result"],"observed_axioms":{"T.result":[]}}}}
    return [report,source,config,{module:[call]},runtime]

class PublicFullTests(unittest.TestCase):
    def test01_complete_disjoint_dependency_closures(self):
        p=plan_model();self.assertEqual(sum(len(r["targets"]) for r in p["partitions"]),4)
        for row in p["partitions"]:
            if "P196.D" in row["closure"]:self.assertTrue({"P196.A","P196.C"}<=set(row["closure"]))
    def test02_cycle_rejected(self):
        with self.assertRaises(ValueError):P.plan({"P196.A"},{"P196.A":["P196.A"]},{"P196.A":1})
    def test03_missing_dependency_rejected(self):
        with self.assertRaises(ValueError):P.plan({"P196.A"},{"P196.A":["P196.Missing"]},{"P196.A":1})
    def test04_boolean_weight_rejected(self):
        with self.assertRaises(ValueError):P.plan({"P196.A"},{"P196.A":[]},{"P196.A":True})
    def test05_parent_path_rejected(self):
        with self.assertRaises(ValueError):P.output_module("../lib/lean/P196/A.olean",{"P196.A"})
    def test06_protected_ledger_rejected(self):
        with self.assertRaises(ValueError):P.output_module("kernel-replay-ok.json",{"P196.A"})
    def test07_symlink_payload_rejected(self):
        with tempfile.TemporaryDirectory() as d:
            base=Path(d);payload(base,{"P196.A"});(base/"link").symlink_to(base/"lib")
            with self.assertRaises(ValueError):P.census(base,{"P196.A"},CAPS)
    def test08_missing_trace_rejected(self):
        with tempfile.TemporaryDirectory() as d:
            base=Path(d);payload(base,{"P196.A"});(base/"lib/lean/P196/A.trace").unlink()
            with self.assertRaises(ValueError):P.census(base,{"P196.A"},CAPS)
    def test09_complete_same_run_union_and_inverse(self):
        with tempfile.TemporaryDirectory() as d:
            args=products(Path(d));before=[]
            for i in range(4):before.append(C.strict((args[0]/str(i)/"manifest.json").read_bytes()))
            result=P.merge(*args);self.assertEqual(len(result["modules"]),4)
            for i,manifest in enumerate(before):
                for name,row in manifest["files"].items():
                    self.assertEqual(result["files"][name],row);self.assertIn(i,result["original_part_owners"][name])
    def test10_prior_run_rejected(self):
        with tempfile.TemporaryDirectory() as d:
            args=products(Path(d));alter_manifest(args,0,lambda x:x["provider"].update(GITHUB_RUN_ID="2"))
            with self.assertRaises(ValueError):P.merge(*args)
    def test11_missing_partition_rejected(self):
        with tempfile.TemporaryDirectory() as d:
            args=products(Path(d));(args[0]/"3").rename(args[0]/"missing")
            with self.assertRaises(ValueError):P.merge(*args)
    def test12_corrupt_payload_rejected(self):
        with tempfile.TemporaryDirectory() as d:
            args=products(Path(d));p=next((args[0]/"0"/"payload").rglob("*.olean"));p.write_bytes(b"corrupt")
            with self.assertRaises(ValueError):P.merge(*args)
    def test13_duplicate_object_difference_rejected(self):
        with tempfile.TemporaryDirectory() as d:
            args=products(Path(d))
            for i in range(1,4):
                p=args[0]/str(i)/"payload/lib/lean/P196/A.olean"
                if p.exists():
                    p.write_bytes(b"different")
                    def change(x):x["files"]["lib/lean/P196/A.olean"]["identity"]=C.pin(b"different");x["total_bytes"]=sum(r["identity"]["bytes"] for r in x["files"].values())
                    alter_manifest(args,i,change);break
            with self.assertRaises(ValueError):P.merge(*args)
    def test14_closure_omission_rejected(self):
        with tempfile.TemporaryDirectory() as d:
            args=products(Path(d));alter_manifest(args,0,lambda x:x.update(closure=[]))
            with self.assertRaises(ValueError):P.merge(*args)
    def test15_inherited_replay_credit_rejected(self):
        with tempfile.TemporaryDirectory() as d:
            args=products(Path(d));alter_manifest(args,0,lambda x:x.update(inherited_replay_keys=1))
            with self.assertRaises(ValueError):P.merge(*args)
    def test16_changed_public_source_rejected(self):
        with tempfile.TemporaryDirectory() as d:
            args=products(Path(d));alter_manifest(args,0,lambda x:x.update(source={"fixture":False}))
            with self.assertRaises(ValueError):P.merge(*args)
    def test17_exact_literal_j1_effective_flags(self):
        root=Path("/owned");row={"command":["lake","env","lean",*C.FIXED_FLAGS,"-DautoImplicit=false","$ROOT/Audit.lean"]}
        args=[*C.FIXED_FLAGS,"-DautoImplicit=false","/owned/Audit.lean"]
        self.assertEqual(C.audit_arguments(row,root,args),args)
    def test18_literal_j2_substitution_rejected(self):
        root=Path("/owned");row={"command":["lake","env","lean","-j1","$ROOT/Audit.lean"]}
        with self.assertRaises(ValueError):C.audit_arguments(row,root,["-j2","/owned/Audit.lean"])
    def test19_complete_full_report_model(self):
        result=R.accept(*report_model());self.assertEqual(result["fresh_same_object_replays"],1)
        self.assertFalse(result["final_repository_acceptance"])
        args=report_model();args[1]["registry"]["projects"]["empty"]={"endpoints":[]}
        args[0]["registered_projects"]=2;args[0]["requested_audit_projects"]=["empty","test"]
        self.assertEqual(R.accept(*args)["projects"],2)
        args[0]["endpoint_audits"].clear()
        with self.assertRaises(ValueError):R.accept(*args)
    def test20_unchanged_replay_credit_refused(self):
        args=report_model();args[0]["phases"]["kernel_replay"]["accepted_unchanged_count"]=1
        with self.assertRaises(ValueError):R.accept(*args)
    def test21_boolean_exit_zero_refused(self):
        args=report_model();args[0]["phases"]["build"]["returncode"]=False
        with self.assertRaises(ValueError):R.accept(*args)
    def test22_missing_current_module_replay_refused(self):
        args=report_model();args[3].clear()
        with self.assertRaises(ValueError):R.accept(*args)
    def test23_changed_same_object_refused(self):
        args=report_model();args[3]["P196.A"][0]["metadata"]["object_after"]["replay_key"]="0"*64
        with self.assertRaises(ValueError):R.accept(*args)
    def test24_real_owned_process_complete_streams(self):
        with tempfile.TemporaryDirectory() as d:
            root=Path(d);C.enable_reaping()
            env=C.clean_environment(root,root,"/usr/bin:/bin")
            record=C.run([sys.executable,"-I","-B","-c","import sys;print('out');print('err',file=sys.stderr)"],root,env,root/"call",10,cpu=10)
            C.successful(record);self.assertEqual((root/"call/stdout.log").read_bytes(),b"out\n")
            self.assertEqual((root/"call/stderr.log").read_bytes(),b"err\n")
            probe="import resource;resource.setrlimit(resource.RLIMIT_CPU,(1200,1200));print(resource.getrlimit(resource.RLIMIT_CPU))"
            nested=C.run([sys.executable,"-I","-B","-c",probe],root,env,root/"nested-limit",10,cpu=1200)
            C.successful(nested)
            self.assertEqual((root/"nested-limit/stdout.log").read_bytes(),b"(1200, 1200)\n")


    def test25_partial_public_progress_preserved_but_refused(self):
        with tempfile.TemporaryDirectory() as d:
            root=Path(d);args=products(root)
            partial=root/"partial-build";partial.mkdir();(partial/"unfinished.tmp").write_bytes(b"all original partial bytes")
            received=P.preserve_partial(partial,root/"partial-data",args[2],0,args[3],args[4],args[5],CAPS)
            self.assertEqual(received["files"]["unfinished.tmp"]["identity"],C.pin(b"all original partial bytes"))
            self.assertFalse(received["kernel_replay_acceptance"])
            old=args[0]/"0";old.rename(root/"complete-old")
            (root/"partial-data").rename(old)
            with self.assertRaises(ValueError):P.merge(*args)

if __name__=="__main__":
    if len(sys.argv)!=3 or sys.argv[1]!="--out":raise SystemExit("Exact --out required")
    suite=unittest.defaultTestLoader.loadTestsFromTestCase(PublicFullTests)
    names=sorted(name for name in dir(PublicFullTests) if name.startswith("test"))
    result=unittest.TextTestRunner(verbosity=2).run(suite)
    record={"schema":"p196.public-full.owned-fixtures.v1","expected":25,"ran":result.testsRun,
            "methods":names,"failures":[{"case":str(a),"traceback":b} for a,b in result.failures],
            "errors":[{"case":str(a),"traceback":b} for a,b in result.errors],"skipped":result.skipped,
            "status":"PASSED" if result.wasSuccessful() and result.testsRun==25 and not result.skipped else "FAILED",
            "native_execution":False,"production_authority":None}
    Path(sys.argv[2]).write_bytes(C.encoded(record))
    raise SystemExit(0 if record["status"]=="PASSED" else 1)

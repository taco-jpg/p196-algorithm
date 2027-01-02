#!/usr/bin/env python3
"""Owned closed-prefix product and scheduling fixtures; no Lean execution."""
from pathlib import Path
import copy
import importlib.util
import os
import sys
import tempfile
import unittest
from unittest.mock import patch

def module(name):
    path=Path(__file__).with_name(name+".py")
    spec=importlib.util.spec_from_file_location(name,path)
    result=importlib.util.module_from_spec(spec);spec.loader.exec_module(result);return result
S=module("public_schedule");C=S.C;P=S.P;N=module("public_native_call")
CAPS={"max_files":65536,"max_file_bytes":2147483648,"max_total_bytes":68719476736}
def success():
    return {"status":"PASSED","returncode":0,"complete_streams":True,"overflow":False,
            "interrupted_signal":None,"cleanup":{"killed":[],"remaining":{}}}
def graph_model():
    graph={"P196.A":[],"P196.B":["P196.A"],"P196.C":["P196.A"],
           "P196.D":["P196.B"],"P196.E":["P196.B"],"P196.F":["P196.C"]}
    return graph,{n:1 for n in graph}
def payload(path,names):
    for name in names:
        for suffix in (".olean",".trace"):
            target=path/("lib/lean/"+name.replace(".","/")+suffix)
            target.parent.mkdir(parents=True,exist_ok=True);target.write_bytes((name+suffix).encode())
def setup(root):
    graph,weights=graph_model();selection=S.plan(set(graph),graph,weights)
    source={"snapshot":{"commit":"a"*40},"source_tree_sha256":"b"*64,"module_count":len(graph)}
    runtime={"compiler_native":C.pin(b"owned compiler fixture"),"compiler_flags":list(C.FIXED_FLAGS)}
    provider={"GITHUB_REPOSITORY":"fixture/repo","GITHUB_SHA":"c"*40,"GITHUB_RUN_ID":"42",
              "GITHUB_RUN_ATTEMPT":"1","GITHUB_WORKFLOW":"fixture","GITHUB_JOB":"verify"}
    pins={n:C.pin(("source:"+n).encode()) for n in graph}
    products=root/"products";products.mkdir();manifests={};rows={};values={}
    for index in range(S.BATCHES):
        part=S.part(selection,index);prior=S.prefix_rows(rows,part["predecessors"])
        prior_modules=sorted(set().union(*(set(S.part(selection,j)["targets"]) for j in part["predecessors"]))) if part["predecessors"] else []
        build=root/("build-%02d"%index);build.mkdir();payload(build,set(prior_modules)|set(part["targets"]))
        context={"schema":"p196.public-full.native-context.v1","private_restore":False,"inherited_replay_credit":0,
                 "lean":{"native_identity":runtime["compiler_native"]},"compilation_domain":S.domain(selection,index,source)}
        calls=[]
        for name in part["targets"]:
            call=success();call["metadata"]={"kind":"lean","compilation_module":name,"context":C.pin(C.encoded(context)),
                 "native":runtime["compiler_native"],"compilation_source_before":pins[name],
                 "compilation_source_after":pins[name],"per_module_wall_seconds":1200,"per_module_address_space":8589934592}
            calls.append(call)
        phase=success();phase["argv"]=S.command(selection,index)
        prefix={"modules":prior_modules,"files":prior,"manifests":{str(i):manifests[i] for i in part["predecessors"]}}
        destination=products/S.artifact_name(provider,index)
        value=S.emit(build,destination,selection,index,source,runtime,{**provider,"GITHUB_JOB":S.job(index)},
                     phase,CAPS,prefix,calls,context,pins)
        values[index]=value;rows[index]=value["files"];manifests[index]=C.file_pin(destination/"manifest.json")
    evidence=root/"evidence";evidence.mkdir()
    return {"root":root,"selection":selection,"source":source,"runtime":runtime,"provider":provider,
            "pins":pins,"products":products,"evidence":evidence,"values":values}
def delivery(f,index=S.BATCHES):
    return {"schema":"p196.public-full.shared-artifact-delivery.v1","repository":f["provider"]["GITHUB_REPOSITORY"],
            "head":f["provider"]["GITHUB_SHA"],"run_id":"42","attempt":"1","parts":[
             {"partition":i,"producer_job":S.job(i),"artifact_id":str(1000+i),"artifact_digest":"d"*64,
              "artifact_name":S.artifact_name(f["provider"],i)} for i in S.predecessors(index)]}
def restore(f,index=S.BATCHES,delivered=None):
    if index!=S.BATCHES:
        selected=set(S.predecessors(index))
        for i in range(S.BATCHES):
            if i not in selected:
                (f["products"]/S.artifact_name(f["provider"],i)).rename(f["root"]/("unused-%02d"%i))
    return S.restore(f["products"],f["root"]/"restored",f["selection"],index,f["source"],f["runtime"],
                     f["provider"],CAPS,f["evidence"],delivery(f,index) if delivered is None else delivered,f["pins"])
def change(f,index,fn):
    path=f["products"]/S.artifact_name(f["provider"],index)/"manifest.json"
    value=C.strict(path.read_bytes());fn(value);path.write_bytes(C.encoded(value))
def first_owned(f):
    return next(i for i,p in enumerate(f["selection"]["parts"]) if p["targets"])
class SharedScheduleTests(unittest.TestCase):
    def test01_common_set_is_closed_and_all_compilation_is_disjoint(self):
        graph,weights=graph_model();p=S.plan(set(graph),graph,weights)
        common=set(p["common_topological_order"])
        self.assertTrue(all(set(graph[n])<=common for n in common))
        self.assertEqual(set(p["module_owners"]),set(graph))
        self.assertEqual(sum(len(x["targets"]) for x in p["parts"]),len(graph))
        self.assertEqual(p["duplicated_compilation_memberships"],0)
    def test02_cycle_refused(self):
        with self.assertRaises(ValueError):S.plan({"P196.A"},{"P196.A":["P196.A"]},{"P196.A":1})
    def test03_missing_supplier_refused(self):
        with self.assertRaises(ValueError):S.plan({"P196.A"},{"P196.A":["P196.B"]},{"P196.A":1})
    def test04_boolean_and_negative_weights_refused(self):
        for weight in (True,-1):
            with self.subTest(weight=weight),self.assertRaises(ValueError):
                S.plan({"P196.A"},{"P196.A":[]},{"P196.A":weight})
    def test05_noncanonical_module_refused(self):
        with self.assertRaises(ValueError):S.plan({"../A"},{"../A":[]},{"../A":1})
    def test06_common_order_is_topological_and_every_prefix_closed(self):
        graph,weights=graph_model();p=S.plan(set(graph),graph,weights);done=set()
        for row in p["parts"][:S.COMMON_BATCHES]:
            for n in row["topological_targets"]:
                self.assertTrue(set(graph[n])<=done);done.add(n)
        for row in p["parts"][S.COMMON_BATCHES:]:
            self.assertTrue(all(set(graph[n])<=done|set(row["targets"]) for n in row["targets"]))
    def test07_deterministic_plan_ignores_dictionary_insertion_order(self):
        graph,weights=graph_model()
        self.assertEqual(S.plan(set(graph),graph,weights),
                         S.plan(set(graph),dict(reversed(list(graph.items()))),dict(reversed(list(weights.items())))))
    def test08_zero_weights_and_empty_batches_still_cover_every_source(self):
        graph,weights=graph_model();p=S.plan(set(graph),graph,{n:0 for n in graph})
        self.assertEqual(p["module_count"],6)
        self.assertTrue(any(not r["targets"] for r in p["parts"]))
        for i,r in enumerate(p["parts"]):
            self.assertEqual(S.command(p,i),["lake","build",*r["targets"]] if r["targets"] else ["/usr/bin/true"])
    def test09_full_same_run_delta_union_is_exact_and_has_no_replay_credit(self):
        with tempfile.TemporaryDirectory() as d:
            f=setup(Path(d));result=restore(f)
            self.assertEqual(set(result["modules"]),set(f["pins"]))
            self.assertEqual(result["compilation_owners"],f["selection"]["module_owners"])
            self.assertEqual(result["inherited_replay_keys"],0);self.assertFalse(result["kernel_replay_acceptance"])
            for i,value in f["values"].items():
                for name,row in value["files"].items():self.assertEqual(result["files"][name],row)
    def test10_strict_prerequisite_prefix_is_restored_before_downstream(self):
        with tempfile.TemporaryDirectory() as d:
            f=setup(Path(d));result=restore(f,S.COMMON_BATCHES)
            self.assertEqual(result["modules"],sorted(f["selection"]["common_topological_order"]))
            self.assertEqual(len(result["received"]),S.COMMON_BATCHES)
    def test11_prior_run_product_refused(self):
        with tempfile.TemporaryDirectory() as d:
            f=setup(Path(d));change(f,0,lambda x:x["provider"].update(GITHUB_RUN_ID="41"))
            with self.assertRaises(ValueError):restore(f)
    def test12_prior_attempt_product_refused(self):
        with tempfile.TemporaryDirectory() as d:
            f=setup(Path(d));change(f,0,lambda x:x["provider"].update(GITHUB_RUN_ATTEMPT="2"))
            with self.assertRaises(ValueError):restore(f)
    def test13_wrong_repository_head_or_workflow_refused(self):
        for field in ("GITHUB_REPOSITORY","GITHUB_SHA","GITHUB_WORKFLOW"):
            with tempfile.TemporaryDirectory() as d,self.subTest(field=field):
                f=setup(Path(d));change(f,0,lambda x:x["provider"].update({field:"wrong"}))
                with self.assertRaises(ValueError):restore(f)
    def test14_wrong_producer_job_refused(self):
        with tempfile.TemporaryDirectory() as d:
            f=setup(Path(d));change(f,0,lambda x:x["provider"].update(GITHUB_JOB="compile0"))
            with self.assertRaises(ValueError):restore(f)
    def test15_other_source_and_runtime_refused(self):
        for field in ("source","runtime_key"):
            with tempfile.TemporaryDirectory() as d,self.subTest(field=field):
                f=setup(Path(d));change(f,0,lambda x:x.update({field:{"wrong":True}}))
                with self.assertRaises(ValueError):restore(f)
    def test16_different_schedule_refused(self):
        with tempfile.TemporaryDirectory() as d:
            f=setup(Path(d));change(f,0,lambda x:x["selection"].update(sha256="e"*64))
            with self.assertRaises(ValueError):restore(f)
    def test17_missing_or_additional_artifact_folder_refused(self):
        for extra in (False,True):
            with tempfile.TemporaryDirectory() as d,self.subTest(extra=extra):
                f=setup(Path(d))
                if extra:(f["products"]/"unexpected").mkdir()
                else:(f["products"]/S.artifact_name(f["provider"],0)).rename(Path(d)/"missing")
                with self.assertRaises(ValueError):restore(f)
    def test18_symlink_product_refused(self):
        with tempfile.TemporaryDirectory() as d:
            f=setup(Path(d));p=f["products"]/S.artifact_name(f["provider"],0)
            p.rename(Path(d)/"elsewhere");p.symlink_to(Path(d)/"elsewhere",target_is_directory=True)
            with self.assertRaises(ValueError):restore(f)
    def test19_wrong_complete_target_domain_refused(self):
        with tempfile.TemporaryDirectory() as d:
            f=setup(Path(d));i=first_owned(f);change(f,i,lambda x:x.update(targets=[]))
            with self.assertRaises(ValueError):restore(f)
    def test20_missing_trace_refused(self):
        with tempfile.TemporaryDirectory() as d:
            f=setup(Path(d));p=f["products"]/S.artifact_name(f["provider"],first_owned(f))/"payload"
            next(p.rglob("*.trace")).unlink()
            with self.assertRaises(ValueError):restore(f)
    def test21_tampered_product_byte_refused(self):
        with tempfile.TemporaryDirectory() as d:
            f=setup(Path(d));p=f["products"]/S.artifact_name(f["provider"],first_owned(f))/"payload"
            next(p.rglob("*.olean")).write_bytes(b"corrupt")
            with self.assertRaises(ValueError):restore(f)
    def test22_wrong_predecessor_manifest_lineage_refused(self):
        with tempfile.TemporaryDirectory() as d:
            f=setup(Path(d));change(f,1,lambda x:x["predecessor_manifests"]["0"].update(git_blob="e"*40))
            with self.assertRaises(ValueError):restore(f)
    def test23_changed_prerequisite_inventory_refused(self):
        with tempfile.TemporaryDirectory() as d:
            f=setup(Path(d));change(f,1,lambda x:x["prerequisite_inventory"].update(sha256="e"*64))
            with self.assertRaises(ValueError):restore(f)
    def test24_wrong_or_float_current_source_pin_refused(self):
        for kind in ("hash","float"):
            with tempfile.TemporaryDirectory() as d,self.subTest(kind=kind):
                f=setup(Path(d));i=first_owned(f)
                def corrupt(x):
                    pin=x["compiled_calls"][0]["metadata"]["compilation_source_before"]
                    pin.update(sha256="e"*64) if kind=="hash" else pin.update(bytes=float(pin["bytes"]))
                change(f,i,corrupt)
                with self.assertRaises(ValueError):restore(f)
    def test25_missing_duplicate_or_wrong_compilation_call_refused(self):
        for fault in ("missing","duplicate","wrong"):
            with tempfile.TemporaryDirectory() as d,self.subTest(fault=fault):
                f=setup(Path(d));i=first_owned(f)
                def corrupt(x):
                    if fault=="missing":x["compiled_calls"].clear()
                    elif fault=="duplicate":x["compiled_calls"].append(copy.deepcopy(x["compiled_calls"][0]))
                    else:x["compiled_calls"][0]["metadata"]["compilation_module"]="P196.Unknown"
                change(f,i,corrupt)
                with self.assertRaises(ValueError):restore(f)
    def test26_nonzero_boolean_replay_credit_and_false_exit_refused(self):
        for fault in ("credit","boolean","exit"):
            with tempfile.TemporaryDirectory() as d,self.subTest(fault=fault):
                f=setup(Path(d))
                def corrupt(x):
                    if fault=="exit":x["compile_command"]["returncode"]=False
                    else:x["inherited_replay_keys"]=1 if fault=="credit" else False
                change(f,0,corrupt)
                with self.assertRaises(ValueError):restore(f)
    def test27_partial_product_schema_is_never_admitted(self):
        with tempfile.TemporaryDirectory() as d:
            f=setup(Path(d));change(f,0,lambda x:x.update(schema="p196.public-full.unaccepted-shared-partial.v1"))
            with self.assertRaises(ValueError):restore(f)
    def test28_changed_imported_prefix_cannot_be_emitted(self):
        with tempfile.TemporaryDirectory() as d:
            f=setup(Path(d));i=next(i for i,p in enumerate(f["selection"]["parts"]) if p["predecessors"] and p["targets"])
            p=S.part(f["selection"],i);prior_modules=set().union(*(set(S.part(f["selection"],n)["targets"]) for n in p["predecessors"]))
            if not prior_modules:
                i=S.COMMON_BATCHES;p=S.part(f["selection"],i);prior_modules=set(f["selection"]["common_topological_order"])
            old=f["values"][i];build=Path(d)/("build-%02d"%i)
            prefix_files={n:r for n,r in P.census(build,prior_modules|set(p["targets"]),CAPS).items() if P.output_module(n,prior_modules|set(p["targets"])) in prior_modules}
            prefix={"modules":sorted(prior_modules),"files":prefix_files,"manifests":old["predecessor_manifests"]}
            name=next(iter(prefix_files));(build/name).write_bytes(b"changed prior object")
            with self.assertRaisesRegex(ValueError,"Imported prerequisite"):
                S.emit(build,Path(d)/"bad-emit",f["selection"],i,f["source"],f["runtime"],f["provider"],
                       old["compile_command"],CAPS,prefix,old["compiled_calls"],old["native_context"],f["pins"])
    def test29_unknown_control_or_ledger_is_not_a_compilation_product(self):
        with tempfile.TemporaryDirectory() as d:
            f=setup(Path(d));p=f["products"]/S.artifact_name(f["provider"],0)/"payload"
            (p/"kernel-replay-ok.json").write_bytes(b"{}")
            with self.assertRaises(ValueError):restore(f)
    def test30_artifact_provider_selection_is_exact_and_typed(self):
        graph,weights=graph_model();sel=S.plan(set(graph),graph,weights)
        provider={"GITHUB_REPOSITORY":"fixture/repo","GITHUB_SHA":"c"*40,"GITHUB_RUN_ID":"42","GITHUB_RUN_ATTEMPT":"1"}
        value={"schema":"p196.public-full.shared-artifact-delivery.v1","repository":"fixture/repo","head":"c"*40,"run_id":"42","attempt":"1","parts":[]}
        self.assertEqual(S.delivery(C.encoded(value),sel,0,provider),value)
        for field,bad in (("run_id",42),("attempt","2"),("head","d"*40)):
            copy_value=copy.deepcopy(value);copy_value[field]=bad
            with self.assertRaises(ValueError):S.delivery(C.encoded(copy_value),sel,0,provider)
    def test31_duplicate_ids_and_wrong_artifact_name_refused(self):
        with tempfile.TemporaryDirectory() as d:
            f=setup(Path(d));v=delivery(f)
            for fault in ("id","name","index"):
                bad=copy.deepcopy(v)
                if fault=="id":bad["parts"][1]["artifact_id"]=bad["parts"][0]["artifact_id"]
                elif fault=="name":bad["parts"][0]["artifact_name"]="old-run"
                else:bad["parts"][0]["partition"]=False
                with self.assertRaises(ValueError):S.delivery(C.encoded(bad),f["selection"],S.BATCHES,f["provider"])
    def test32_current_source_domain_recognizes_exact_regular_module(self):
        with tempfile.TemporaryDirectory() as d:
            repo=Path(d);p=repo/"lean/P196/A.lean";p.parent.mkdir(parents=True);p.write_bytes(b"namespace P196.A\nend P196.A\n")
            context={"compilation_domain":{"schema":"p196.public-full.fresh-compilation-domain.v1","selection":{},"source":{},"partition":0,"modules":["P196.A"]}}
            result=N.selected_compilation(context,[str(p)],repo)
            self.assertEqual(result["module"],"P196.A");self.assertEqual(result["identity"],C.file_pin(p))
    def test33_prior_or_unknown_module_is_refused_before_native_execution(self):
        with tempfile.TemporaryDirectory() as d:
            repo=Path(d);p=repo/"lean/P196/A.lean";p.parent.mkdir(parents=True);p.write_bytes(b"")
            context={"compilation_domain":{"schema":"p196.public-full.fresh-compilation-domain.v1","selection":{},"source":{},"partition":0,"modules":["P196.B"]}}
            with self.assertRaisesRegex(ValueError,"cannot be rebuilt"):N.selected_compilation(context,[str(p)],repo)
    def test34_symlink_source_substitution_refused(self):
        with tempfile.TemporaryDirectory() as d:
            repo=Path(d);p=repo/"lean/P196/A.lean";p.parent.mkdir(parents=True);other=repo/"owned.lean";other.write_bytes(b"");p.symlink_to(other)
            context={"compilation_domain":{"schema":"p196.public-full.fresh-compilation-domain.v1","selection":{},"source":{},"partition":0,"modules":["P196.A"]}}
            with self.assertRaisesRegex(ValueError,"substituted"):N.selected_compilation(context,[str(p)],repo)
    def test35_final_full_verifier_domain_cannot_recompile_current_modules(self):
        graph,weights=graph_model();sel=S.plan(set(graph),graph,weights);ctx={"compilation_domain":S.domain(sel,S.BATCHES,{})}
        self.assertEqual(ctx["compilation_domain"]["modules"],[])
        with tempfile.TemporaryDirectory() as d:
            repo=Path(d);p=repo/"lean/P196/A.lean";p.parent.mkdir(parents=True);p.write_bytes(b"")
            with self.assertRaises(ValueError):N.selected_compilation(ctx,[str(p)],repo)
    def test36_setup_version_and_nonmodule_audits_keep_their_original_routes(self):
        self.assertIsNone(N.selected_compilation({},["--version"],Path("/owned")))
        context={"compilation_domain":{"schema":"p196.public-full.fresh-compilation-domain.v1","selection":{},"source":{},"partition":None,"modules":[]}}
        self.assertIsNone(N.selected_compilation(context,["--version"],Path("/owned")))
        self.assertIsNone(N.selected_compilation(context,["/owned/temporary-audit.lean"],Path("/owned")))
    def test37_multiple_current_source_arguments_are_refused(self):
        with tempfile.TemporaryDirectory() as d:
            repo=Path(d);files=[]
            for n in ("A","B"):
                p=repo/("lean/P196/"+n+".lean");p.parent.mkdir(parents=True,exist_ok=True);p.write_bytes(b"");files.append(str(p))
            ctx={"compilation_domain":{"schema":"p196.public-full.fresh-compilation-domain.v1","selection":{},"source":{},"partition":0,"modules":["P196.A","P196.B"]}}
            with self.assertRaisesRegex(ValueError,"One exact current"):N.selected_compilation(ctx,files,repo)
    def test38_partial_preservation_keeps_incomplete_bytes_without_acceptance(self):
        with tempfile.TemporaryDirectory() as d:
            root=Path(d);build=root/"build";build.mkdir();(build/"unfinished.tmp").write_bytes(b"exact original partial bytes")
            graph,weights=graph_model();sel=S.plan(set(graph),graph,weights)
            value=S.preserve_partial(build,root/"out",sel,35,{}, {},{},CAPS)
            self.assertEqual(value["files"]["unfinished.tmp"]["identity"],C.pin(b"exact original partial bytes"))
            self.assertFalse(value["kernel_replay_acceptance"]);self.assertEqual(value["status"],"PARTIAL_DATA_ONLY_NO_NATIVE_ACCEPTANCE")
    def test39_original_per_module_and_product_caps_remain_literal(self):
        self.assertEqual(C.FIXED_FLAGS,["-j1","-s65536","-DElab.async=false","-DwarningAsError=true"])
        self.assertIn(b"ulimit -v 8388608",C.wrapper_bytes(Path("/owned/native")))
        self.assertIn(b"ulimit -t 1200",C.wrapper_bytes(Path("/owned/native")))
        self.assertIn(b"1200s",C.wrapper_bytes(Path("/owned/native")))
        self.assertEqual(CAPS,{"max_files":65536,"max_file_bytes":2147483648,"max_total_bytes":68719476736})
    def test40_invalid_stage_indices_and_missing_current_source_domain_refused(self):
        graph,weights=graph_model();sel=S.plan(set(graph),graph,weights)
        for index in (-1,36,True,1.0):
            with self.subTest(index=index),self.assertRaises(ValueError):S.part(sel,index)
        ctx={"compilation_domain":{"schema":"wrong","selection":{},"source":{},"partition":0,"modules":[]}}
        with self.assertRaises(ValueError):N.selected_compilation(ctx,[],Path("/owned"))

if __name__=="__main__":
    if len(sys.argv)!=3 or sys.argv[1]!="--out":raise SystemExit("Exact --out required")
    suite=unittest.defaultTestLoader.loadTestsFromTestCase(SharedScheduleTests)
    names=sorted(n for n in dir(SharedScheduleTests) if n.startswith("test"))
    result=unittest.TextTestRunner(verbosity=2).run(suite)
    record={"schema":"p196.public-full.shared-owned-fixtures.v1","expected":40,"ran":result.testsRun,"methods":names,
            "failures":[{"case":str(a),"traceback":b} for a,b in result.failures],
            "errors":[{"case":str(a),"traceback":b} for a,b in result.errors],"skipped":result.skipped,
            "status":"PASSED" if result.wasSuccessful() and result.testsRun==40 and not result.skipped else "FAILED",
            "native_execution":False,"production_authority":None}
    Path(sys.argv[2]).write_bytes(C.encoded(record))
    raise SystemExit(0 if record["status"]=="PASSED" else 1)

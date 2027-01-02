#!/usr/bin/env python3
"""Real filesystem/import refusal cases; synthetic objects never receive Lean credit."""
from pathlib import Path
import argparse
import copy
import importlib.util
import io
import json
import os
import sys
import tempfile
import unittest
from unittest.mock import patch

PACKAGE=Path(__file__).resolve().parent
def load(name):
    spec=importlib.util.spec_from_file_location("clean_test_"+name,PACKAGE/(name+".py"))
    value=importlib.util.module_from_spec(spec);spec.loader.exec_module(value);return value
K=load("clean_core");C,P,S=K.C,K.P,K.S
CONFIG=C.strict((PACKAGE/"configuration.json").read_bytes())
FILES=C.strict((PACKAGE/"current-inventory.json").read_bytes())
QUERIES=C.strict((PACKAGE/"queries.json").read_bytes())
ORIGINAL=C.strict((PACKAGE.parent/"public-p196-shared/public_input.json").read_bytes())

def success():
    return {"status":"PASSED","returncode":0,"complete_streams":True,"overflow":False,
            "interrupted_signal":None,"cleanup":{"killed":[],"remaining":{}}}

def put(path,value):
    path=Path(path);path.parent.mkdir(parents=True,exist_ok=True);path.write_bytes(C.encoded(value));return C.file_pin(path)

def receipt(path,argv,stdout=b"",metadata=None):
    row={**success(),"argv":argv,"streams":{"stdout":C.pin(stdout),"stderr":C.pin(b"")}}
    if metadata is not None:row["metadata"]=metadata
    put(path,row);Path(path).with_name("stdout.log").write_bytes(stdout);Path(path).with_name("stderr.log").write_bytes(b"")
    return row

def root_model():
    manifest=C.pin(b"synthetic controls, no authority");configuration=C.pin(C.encoded(CONFIG))
    provider={"GITHUB_REPOSITORY":CONFIG["repository"],"GITHUB_REF":"refs/heads/"+CONFIG["branch"],
              "GITHUB_WORKFLOW":"Clean fixture","GITHUB_EVENT_NAME":"push"}
    root={"schema":"p196.clean7768.Root-input.v1","mode":"CLEAN_ALL_CURRENT_MODULES","repository":CONFIG["repository"],
      "branch":CONFIG["branch"],"workflow":"Clean fixture","workflow_path":".github/workflows/p196-clean-current7768.yml",
      "run_number":1,"attempt":1,"ci_parent":"a"*40,"ci_tree":"b"*40,"ci_files":1000,"source":CONFIG["source"],"configuration":configuration,
      "controls":manifest,"fresh_compilations":7768,"fresh_replays":7768,"public_queries":1031,"literal_audits":5,
      "historical_endpoint_requests":0,"historical_object_reuse":0,"inherited_replay_credit":0,"final_repository_acceptance":False}
    return root,CONFIG,manifest,configuration,provider

def product_fixture(root,required=1):
    graph={"P196.M%03d"%i:[] if i==0 else ["P196.M%03d"%(i-1)] for i in range(64)}
    schedule=S.plan(set(graph),graph,{m:1 for m in graph});assert schedule["parts"][0]["targets"]
    files={"lean/"+m.replace(".","/")+".lean":{"mode":"100644","identity":C.pin(("synthetic source "+m).encode())} for m in graph}
    source={"snapshot":{"commit":"a"*40,"tree":"b"*40,"lean_tree":"c"*40},
            "source_tree_sha256":"d"*64,"input_inventory":C.pin(C.encoded(files)),"module_count":64}
    provider={"GITHUB_REPOSITORY":"fixture/repository","GITHUB_SHA":"e"*40,"GITHUB_REF":"refs/heads/fixture",
              "GITHUB_RUN_ID":"42","GITHUB_RUN_ATTEMPT":"1","GITHUB_WORKFLOW":"fixture",
              "GITHUB_JOB":S.job(required),"GITHUB_EVENT_NAME":"push"}
    native=C.pin(b"synthetic compiler, never executed")
    runtime_key={"compiler_native":native,"compiler_flags":C.FIXED_FLAGS,"toolchain":"leanprover/lean4:v4.19.0"}
    controls_files={"fixture.py":C.pin(b"synthetic control")}
    controls=C.pin(C.encoded({"schema":"p196.clean7768.control-files.v1","files":controls_files}))
    rootpin=C.pin(b"synthetic Root, never selected");cfgpin=C.pin(b"synthetic config")
    selected=schedule["parts"][0]["targets"][0]
    queries=[{"module":selected,"path":"lean/"+selected.replace(".","/")+".lean",
              "source":S.module_pins(files)[selected],"public_declarations":["Fixture.result"]}]
    products=root/"products";products.mkdir();manifests={};rows_by_part={}
    for index in range(required):
        own=S.part(schedule,index)["targets"];prior=S.prefix_rows(rows_by_part,S.predecessors(index))
        prior_modules=[m for i in S.predecessors(index) for m in S.part(schedule,i)["targets"]]
        build=root/("build%02d"%index);build.mkdir()
        for module in prior_modules+own:
            for suffix in (".olean",".trace"):
                p=build/("lib/lean/"+module.replace(".","/")+suffix);p.parent.mkdir(parents=True,exist_ok=True)
                p.write_bytes(("synthetic opaque "+module+suffix).encode())
        evidence=root/("proof%02d"%index);evidence.mkdir();(evidence/"calls").mkdir();(evidence/"query-sources").mkdir()
        context={"schema":"p196.public-full.native-context.v1","private_restore":False,"inherited_replay_credit":0,
                 "lean":{"native_identity":native},"compilation_domain":S.domain(schedule,index,source)}
        runtime={"runtime_key":runtime_key,"context_body":context,"context":C.pin(C.encoded(context))}
        compiled=[];call_index=[];stream_bytes=0;number=0
        def call(argv,compilation=None,stdout=b""):
            nonlocal number,stream_bytes
            number+=1;path=evidence/"calls"/("call-%05d"%number)/"receipt.json"
            metadata={"kind":"lean","original_arguments":argv,"effective_arguments":argv,"native":native,
              "context":runtime["context"],"object_before":None,"object_after":None,"compilation_module":compilation,
              "compilation_source_before":None if compilation is None else S.module_pins(files)[compilation],
              "compilation_source_after":None if compilation is None else S.module_pins(files)[compilation],
              "per_module_wall_seconds":1200,"per_module_address_space":8589934592}
            value=receipt(path,argv,stdout,metadata);stream_bytes+=len(stdout)
            call_index.append({"path":path.relative_to(evidence).as_posix(),"identity":C.file_pin(path),"kind":"lean","returncode":0})
            return value
        for module in own:compiled.append(call([module.replace(".","/")+".lean"],module))
        phase_path=evidence/"phases/001-public-shared-compile/receipt.json"
        phase=receipt(phase_path,S.command(schedule,index));phases=[{"name":"public-shared-compile","receipt":phase_path.relative_to(evidence).as_posix(),"identity":C.file_pin(phase_path),"status":"PASSED"}]
        records=[]
        for ordinal,row in K.query_rows(queries,schedule,index):
            q=evidence/"query-sources"/("Types%03d.lean"%ordinal);q.write_bytes(K.type_audit(row))
            stdout=b"'Fixture.result' does not depend on any axioms\n";query_native=str(root/("Types%03d.lean"%ordinal))
            call([query_native],stdout=stdout)
            path=evidence/("phases/%03d-public-types-%03d/receipt.json"%(len(phases)+1,ordinal))
            observed=receipt(path,["lake","env","lean",query_native],stdout)
            phases.append({"name":"public-types-%03d"%ordinal,"receipt":path.relative_to(evidence).as_posix(),"identity":C.file_pin(path),"status":"PASSED"})
            records.append({"index":ordinal,"module":row["module"],"source":row["source"],"query":C.pin(K.type_audit(row)),
              "public_names":row["public_declarations"],"phase":observed,"observed_axioms":{"Fixture.result":[]}})
        put(evidence/"calls.json",{"count":number,"bytes":stream_bytes,"reserved":0})
        put(evidence/"native-call-index.json",{"calls":call_index,"count":number,"stream_bytes":stream_bytes})
        put(evidence/"runtime-preparation.json",runtime)
        put(evidence/"inputs-before.json",{"source":source,"files":files})
        put(evidence/"inputs-after.json",{"source":source,"files":files,"unchanged":True})
        for when in ("before","after"):put(evidence/("clean-controls-"+when+".json"),{"controls":controls,"Root_input":rootpin,"files":controls_files})
        rulespin=put(evidence/"source-rules.json",{"status":"passed","mode":"rules-only","errors":[],
          "source_tree_sha256":source["source_tree_sha256"],"source_modules_sha256":{m:p["sha256"] for m,p in S.module_pins(files).items()},
          "phases":{k:{"status":"not-run"} for k in ("build","kernel_replay","axioms")}})
        querypin=put(evidence/"public-types-and-axioms.json",{"schema":"p196.clean7768.public-queries.v1","partition":index,
          "records":records,"modules":len(records),"public_queries":len(records)})
        objects=K.payload_objects(build,own,runtime_key["toolchain"]);put(evidence/"current-owned-objects.json",objects)
        execution={"schema":"p196.clean7768.execution.v1","status":"PASSED_CLEAN_BATCH_ONLY","mode":"compile","partition":index,
          "provider":{**provider,"GITHUB_JOB":S.job(index)},"final_cleanup":{"killed":[],"remaining":{}},"elapsed_seconds":1,
          "source":source,"Root_input":rootpin,"clean_controls":controls,"historical_endpoint_requests":0,"historical_object_reuse":0,
          "inherited_replay_credit":0,"fresh_compiled_modules":len(own),"phases":phases,"source_rules":rulespin,
          "public_type_and_axiom_queries":querypin}
        put(evidence/"execution.json",execution)
        product=products/S.artifact_name(provider,index)
        value=S.emit(build,product,schedule,index,source,runtime_key,{**provider,"GITHUB_JOB":S.job(index)},phase,K.CAPS,
          {"modules":prior_modules,"files":prior,"manifests":{str(i):manifests[i] for i in S.predecessors(index)}},compiled,context,S.module_pins(files))
        K.seal_product(product,evidence,rootpin,controls,cfgpin,objects)
        manifests[index]=C.file_pin(product/"manifest.json");rows_by_part[index]=value["files"]
    delivery={"schema":"p196.public-full.shared-artifact-delivery.v1","repository":provider["GITHUB_REPOSITORY"],"head":provider["GITHUB_SHA"],
      "run_id":"42","attempt":"1","parts":[{"partition":i,"producer_job":S.job(i),"artifact_id":str(1000+i),
        "artifact_digest":"f"*64,"artifact_name":S.artifact_name(provider,i)} for i in range(required)]}
    out=root/"consumer-evidence";out.mkdir()
    return {"root":root,"products":products,"schedule":schedule,"index":required,"source":source,"runtime":runtime_key,"provider":provider,
      "controls":controls,"Root":rootpin,"configuration":cfgpin,"files":files,"queries":queries,"delivery":delivery,"evidence":out}

def restore(f):
    return K.restore(f["products"],f["root"]/"destination",f["root"]/"view",f["schedule"],f["index"],f["source"],f["runtime"],
      f["provider"],K.CAPS,f["evidence"],f["delivery"],f["Root"],f["controls"],f["configuration"],f["files"],f["queries"],f["runtime"]["toolchain"])

def edit_evidence(f,index,name,change):
    product=f["products"]/S.artifact_name(f["provider"],index);path=product/"evidence"/name
    body=C.strict(path.read_bytes());change(body);put(path,body)
    manifest=C.strict((product/"manifest.json").read_bytes());manifest["clean_proof"]["evidence"]=K.ordinary_census(product/"evidence")
    put(product/"manifest.json",manifest)

def edit_manifest(f,index,change):
    path=f["products"]/S.artifact_name(f["provider"],index)/"manifest.json";body=C.strict(path.read_bytes());change(body);put(path,body)

class CleanCases(unittest.TestCase):
    def source(self,config=None,files=None,queries=None):
        return K.source_selection(CONFIG if config is None else config,FILES if files is None else files,
                                  QUERIES if queries is None else queries,ORIGINAL)
    def root(self,args):
        with patch.dict(os.environ,{"GITHUB_RUN_NUMBER":"1","GITHUB_RUN_ATTEMPT":"1"}):return K.root_authority(*args)
    def refusal(self,change,parts=1):
        with tempfile.TemporaryDirectory() as d:
            f=product_fixture(Path(d),parts);change(f)
            with self.assertRaises((ValueError,FileNotFoundError,KeyError)):restore(f)
            self.assertFalse((Path(d)/"destination").exists());self.assertFalse((Path(d)/"view").exists())

    def test01_exact_current103_full_source_projection(self):
        result=self.source();self.assertEqual(len(result["modules"]),7768);self.assertEqual(result["public_queries"],1031)
    def test02_changed_complete_inventory_refused(self):
        files=copy.deepcopy(FILES);next(iter(files.values()))["identity"]["sha256"]="0"*64
        with self.assertRaises(ValueError):self.source(files=files)
    def test03_executable_or_symlink_source_mode_refused(self):
        for mode in ("100755","120000"):
            files=copy.deepcopy(FILES);next(iter(files.values()))["mode"]=mode;config=copy.deepcopy(CONFIG);config["current_inventory"]=C.pin(C.encoded(files))
            with self.subTest(mode=mode),self.assertRaises(ValueError):self.source(config,files)
    def test04_boolean_module_count_refused(self):
        config=copy.deepcopy(CONFIG);config["counts"]["modules"]=True
        with self.assertRaises(ValueError):self.source(config)
    def test05_duplicate_public_declaration_refused(self):
        q=copy.deepcopy(QUERIES);q[0]["public_declarations"].append(q[0]["public_declarations"][0]);config=copy.deepcopy(CONFIG);config["queries"]=C.pin(C.encoded(q))
        with self.assertRaises(ValueError):self.source(config,queries=q)
    def test06_old_query_source_version_refused(self):
        q=copy.deepcopy(QUERIES);q[0]["source"]["git_blob"]="0"*40;config=copy.deepcopy(CONFIG);config["queries"]=C.pin(C.encoded(q))
        with self.assertRaises(ValueError):self.source(config,queries=q)
    def test07_historical_credit_and_endpoint_flags_refused(self):
        for key in ("historical_endpoint_requests","historical_object_reuse","inherited_replay_credit"):
            config=copy.deepcopy(CONFIG);config[key]=1
            with self.subTest(key=key),self.assertRaises(ValueError):self.source(config)
    def test08_every_original_process_limit_preserved(self):
        for key in K.RESOURCE:
            config=copy.deepcopy(CONFIG);config["resource_policy"][key]+=1
            with self.subTest(key=key),self.assertRaises(ValueError):self.source(config)
    def test09_complete_typed_synthetic_Root_interface(self):
        self.assertEqual(self.root(root_model())["fresh_replays"],7768)
    def test10_missing_or_extra_Root_field_refused(self):
        for extra in (False,True):
            a=list(root_model());a[0]=copy.deepcopy(a[0])
            if extra:a[0]["old_archive_id"]="closed"
            else:del a[0]["controls"]
            with self.subTest(extra=extra),self.assertRaises(ValueError):self.root(a)
    def test11_previous_source_Root_refused(self):
        a=list(root_model());a[0]=copy.deepcopy(a[0]);a[0]["source"]["commit"]="0"*40
        with self.assertRaises(ValueError):self.root(a)
    def test12_partial_compilation_Root_refused(self):
        a=list(root_model());a[0]["fresh_compilations"]=6287
        with self.assertRaises(ValueError):self.root(a)
    def test13_inherited_replay_Root_refused(self):
        a=list(root_model());a[0]["inherited_replay_credit"]=1
        with self.assertRaises(ValueError):self.root(a)
    def test14_wrong_run_attempt_and_workflow_refused(self):
        for key,value in (("run_number",2),("attempt",2),("workflow","historical")):
            a=list(root_model());a[0][key]=value
            with self.subTest(key=key),self.assertRaises(ValueError):self.root(a)
    def test15_boolean_Root_counts_refused(self):
        for key in ("attempt","historical_endpoint_requests","fresh_replays"):
            a=list(root_model());a[0][key]=False if key=="historical_endpoint_requests" else True
            with self.subTest(key=key),self.assertRaises(ValueError):self.root(a)
    def test16_literal_complete_public_query_text(self):
        total=0
        for row in QUERIES:
            raw=K.type_audit(row);self.assertTrue(raw.startswith(("import "+row["module"]+"\n").encode()))
            for name in row["public_declarations"]:self.assertIn(("#check @"+name+"\n#print axioms "+name+"\n").encode(),raw)
            total+=len(row["public_declarations"])
        self.assertEqual(total,1031)
    def test17_all_query_owners_are_unique_in_full_clean_schedule(self):
        modules=set(S.module_pins(FILES));schedule=S.plan(modules,{m:[] for m in modules},{m:1 for m in modules})
        owners=[i for index in range(36) for i,_ in K.query_rows(QUERIES,schedule,index)]
        self.assertEqual(sorted(owners),list(range(242)));self.assertEqual(schedule["scheduled_compilation_memberships"],7768)
    def test18_evidence_symlink_refused(self):
        with tempfile.TemporaryDirectory() as d:
            p=Path(d);(p/"body").write_bytes(b"x");(p/"link").symlink_to(p/"body")
            with self.assertRaises(ValueError):K.ordinary_census(p)
    def test19_duplicate_JSON_keys_and_noncanonical_bytes_refused(self):
        for raw in (b'{"a":1,"a":2}',b'{"a": 1}'):
            with tempfile.TemporaryDirectory() as d:
                p=Path(d)/"body.json";p.write_bytes(raw)
                with self.assertRaises(ValueError):K.bounded_json(p)
    def test20_payload_keys_equal_literal_replay_object_recipe(self):
        with tempfile.TemporaryDirectory() as d:
            repo=Path(d);payload=repo/"lean/.lake/build";stem=payload/"lib/lean/P196/A";stem.parent.mkdir(parents=True)
            stem.with_suffix(".olean").write_bytes(b"opaque fixture");stem.with_suffix(".trace").write_bytes(b"trace fixture")
            self.assertEqual(K.payload_objects(payload,["P196.A"],ORIGINAL["toolchain"])["P196.A"],C.replay_object(repo,"P196.A",ORIGINAL["toolchain"]))
    def test21_empty_first_prefix_has_no_inherited_objects(self):
        with tempfile.TemporaryDirectory() as d:
            f=product_fixture(Path(d),0);prefix,barrier=restore(f)
            self.assertEqual(prefix["modules"],[]);self.assertEqual(barrier["objects"],{})
    def test22_complete_product_journal_query_and_restore(self):
        with tempfile.TemporaryDirectory() as d:
            f=product_fixture(Path(d));prefix,barrier=restore(f)
            self.assertEqual(prefix["modules"],S.part(f["schedule"],0)["targets"])
            self.assertEqual(barrier["public_queries"],1);self.assertEqual(barrier["historical_object_reuse"],0)
            self.assertTrue((Path(d)/"consumer-evidence/clean-prerequisite-barrier.json").is_file())
    def test23_failed_execution_refused_before_restore(self):
        self.refusal(lambda f:edit_evidence(f,0,"execution.json",lambda e:e.update(status="FAILED_OR_INCOMPLETE")))
    def test24_other_run_product_refused_before_restore(self):
        self.refusal(lambda f:edit_manifest(f,0,lambda m:m["provider"].update(GITHUB_RUN_ID="41")))
    def test25_unfinished_child_refused_before_restore(self):
        self.refusal(lambda f:edit_evidence(f,0,"execution.json",lambda e:e.update(final_cleanup={"killed":[1],"remaining":{}})))
    def test26_unclosed_native_reservation_refused(self):
        self.refusal(lambda f:edit_evidence(f,0,"calls.json",lambda e:e.update(reserved=1)))
    def test27_missing_native_stream_refused(self):
        def change(f):
            p=f["products"]/S.artifact_name(f["provider"],0)/"evidence/calls/call-00001/stdout.log";p.unlink()
        self.refusal(change)
    def test28_wrong_compilation_source_tuple_refused(self):
        self.refusal(lambda f:edit_manifest(f,0,lambda m:m["compiled_calls"][0]["metadata"]["compilation_source_after"].update(git_blob="0"*40)))
    def test29_missing_public_query_record_refused(self):
        self.refusal(lambda f:edit_evidence(f,0,"public-types-and-axioms.json",lambda e:e.update(records=[])))
    def test30_missing_current_query_native_receipt_refused(self):
        def change(f):
            p=f["products"]/S.artifact_name(f["provider"],0)/"evidence/calls";last=sorted(p.iterdir())[-1]
            (last/"receipt.json").unlink()
        self.refusal(change)
    def test31_unapproved_axiom_stream_refused(self):
        def change(f):
            p=f["products"]/S.artifact_name(f["provider"],0)/"evidence";q=p/"phases/002-public-types-000/stdout.log"
            q.write_bytes(b"'Fixture.result' depends on axioms: [sorryAx]\n")
        self.refusal(change)
    def test32_wrong_product_replay_key_refused(self):
        def change(f):
            def edit(m):next(iter(m["clean_proof"]["objects"].values()))["replay_key"]="0"*64
            edit_manifest(f,0,edit)
        self.refusal(change)
    def test33_trace_tamper_refused_before_restore(self):
        def change(f):
            p=f["products"]/S.artifact_name(f["provider"],0)/"payload";next(p.rglob("*.trace")).write_bytes(b"different")
        self.refusal(change)
    def test34_historical_manifest_lineage_refused(self):
        self.refusal(lambda f:edit_manifest(f,0,lambda m:m.update(predecessor_manifests={"old":C.pin(b"closed archive")})))
    def test35_existing_destination_is_never_overwritten(self):
        with tempfile.TemporaryDirectory() as d:
            f=product_fixture(Path(d));p=Path(d)/"destination";p.mkdir();(p/"keep").write_bytes(b"existing")
            with self.assertRaises(ValueError):restore(f)
            self.assertEqual((p/"keep").read_bytes(),b"existing");self.assertFalse((Path(d)/"view").exists())
    def test36_payload_symlink_refused_before_restore(self):
        def change(f):
            p=f["products"]/S.artifact_name(f["provider"],0)/"payload";t=next(p.rglob("*.olean"));t.unlink();t.symlink_to("/dev/null")
        self.refusal(change)
    def test37_boolean_credit_metadata_refused(self):
        self.refusal(lambda f:edit_manifest(f,0,lambda m:m["clean_proof"].update(inherited_replay_credit=False)))
    def test38_extra_unselected_artifact_refused(self):
        self.refusal(lambda f:(f["products"]/"historical-unselected").mkdir())
    def test39_late_second_product_failure_leaves_destination_absent(self):
        self.refusal(lambda f:edit_evidence(f,1,"execution.json",lambda e:e.update(status="FAILED_OR_INCOMPLETE")),parts=2)
    def test40_direct_import_has_no_historical_fixture_chain(self):
        before=set(sys.modules);module=load("clean_native");added=set(sys.modules)-before
        self.assertFalse(any("existence" in n or "nexttrim" in n or "moving" in n for n in added))
        self.assertIs(module.Runtime.prepare,module.D.Runtime.prepare)
        self.assertIs(module.Runtime.call_evidence,module.D.Runtime.call_evidence)
        raw=b"tree "+b"b"*40+b"\nparent "+b"a"*40+b"\n\nparent "+b"c"*40+b"\n"
        self.assertEqual(K.commit_parents(raw),["a"*40])
        with self.assertRaises(ValueError):K.commit_parents(b"tree x\nparent invalid\n\nmessage\n")

def main():
    p=argparse.ArgumentParser();p.add_argument("--out",required=True);args=p.parse_args()
    paths=sorted([*PACKAGE.glob("*.py"),*PACKAGE.glob("*.json"),*K.SHARED.glob("*.py"),*K.SHARED.glob("*.json")])
    before={str(p):C.file_pin(p,16777216) for p in paths if p.name!="Root-INPUT.json"}
    suite=unittest.defaultTestLoader.loadTestsFromTestCase(CleanCases)
    methods=[case.id().rsplit(".",1)[-1] for case in suite];C.need(len(methods)==40,"Exactly40 unfiltered current methods")
    result=unittest.TextTestRunner(verbosity=2).run(suite)
    after={str(p):C.file_pin(p,16777216) for p in paths if p.name!="Root-INPUT.json"}
    C.need(before==after,"Every selected test/control source unchanged")
    record={"schema":"p196.clean7768.owned-cases.v1","status":"PASSED" if result.wasSuccessful() and not result.skipped else "FAILED",
      "ran":result.testsRun,"expected":40,"methods":methods,"errors":[[c.id(),m] for c,m in result.errors],
      "failures":[[c.id(),m] for c,m in result.failures],"skipped":[[c.id(),m] for c,m in result.skipped],
      "source_before":before,"source_after":after,"interpreter":sys.version,"native_compilation_executed":False,
      "qualification":"Actual Python/filesystem/import tests. Synthetic object bytes never receive Lean or Root acceptance."}
    C.atomic(Path(args.out),record,initial=True);return 0 if record["status"]=="PASSED" and result.testsRun==40 else 1
if __name__=="__main__":raise SystemExit(main())

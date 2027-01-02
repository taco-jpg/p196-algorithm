#!/usr/bin/env python3
"""Forty actual Python file/refusal cases; synthetic bytes supply no Lean credit."""
from pathlib import Path
import argparse,ast,copy,importlib.util,json,os,signal,socket,tempfile,time,types,unittest
PACKAGE=Path(__file__).resolve().parent
spec=importlib.util.spec_from_file_location("owned_coherent_core",PACKAGE/"coherent_core.py")
K=importlib.util.module_from_spec(spec);spec.loader.exec_module(K);C=K.C
SELECTION=K.bounded_json(PACKAGE/"selection.json")[1]
CURRENT=K.bounded_json(PACKAGE/"current-inventory.json")[1]
OLD=K.bounded_json(PACKAGE/"old-inventory.json")[1]
PROVIDER={"GITHUB_REPOSITORY":"fixture/fixture","GITHUB_SHA":"0"*40,"GITHUB_REF":"refs/heads/fixture",
 "GITHUB_RUN_ID":"100","GITHUB_RUN_ATTEMPT":"1","GITHUB_WORKFLOW":"fixture-no-native-execution",
 "GITHUB_EVENT_NAME":"push","GITHUB_JOB":"coherent_compile"}
PIN=C.pin(b"fixture authority is not a Root grant");SOURCE={"fixture_source":True}
RUNTIME={"compiler_native":C.pin(b"fixture compiler, not an executable"),"toolchain":"fixture-not-Lean"}
def success(argv=None):
    return {"status":"PASSED","returncode":0,"complete_streams":True,"overflow":False,
      "interrupted_signal":None,"cleanup":{"killed":[],"remaining":{}},"argv":argv or []}
def fixture_calls():
    context={"compilation_domain":K.compilation_domain(SELECTION,SOURCE,"compile"),
      "lean":{"native_identity":RUNTIME["compiler_native"]},"private_restore":False,"inherited_replay_credit":0}
    rows=[]
    for item in SELECTION["new_sources"]:
        row=success();row["metadata"]={"compilation_module":item["module"],"kind":"lean",
          "context":C.pin(C.encoded(context)),"native":RUNTIME["compiler_native"],
          "compilation_source_before":item["source"],"compilation_source_after":item["source"],
          "per_module_wall_seconds":1200,"per_module_address_space":8589934592,"object_before":None,"object_after":None};rows.append(row)
    return rows,context,{r["module"]:r["source"] for r in SELECTION["new_sources"]}
def fixture_delivery(mode="verify"):
    row={"schema":"p196.coherent7768.same-run-delivery.v1","stage":mode,"provider":{**PROVIDER,"GITHUB_JOB":"coherent_"+mode},
      "Root_input":PIN,"old_Root_input":PIN,"original_endpoint_requests":0,
      "old_evidence":{"artifact_id":"1","artifact_digest":"a"*64,"artifact_name":"p196-completed-evidence-100-1-verify"}}
    if mode=="compile":row["old_products"]={"fixture":"delegated unchanged old delivery predicate"}
    else:
        row["coherent_products"]={"artifact_id":"2","artifact_digest":"b"*64,"artifact_name":"p196-coherent7768-100-1"}
        row["compile_evidence"]={"artifact_id":"3","artifact_digest":"c"*64,"artifact_name":"p196-coherent-evidence-100-1-compile"}
    return row
def write(path,raw):
    path=Path(path);path.parent.mkdir(parents=True,exist_ok=True);path.write_bytes(raw);return C.pin(raw)
def fixture_capture(directory):
    streams={name:{"path":"native-build."+name,**write(directory/("native-build."+name),raw)}
             for name,raw in (("stdout",b"fixture stdout\n"),("stderr",b""))}
    row={"complete":True,"overflow":False,"errors":[],"argv_exact":True,"argv":["lake","build"],"cwd":"/fixture/repo/lean",
      "process_started":True,"returncode":0,"streams":streams,"retained_bytes":sum(r["bytes"] for r in streams.values()),"maximum_combined_bytes":16777216}
    C.atomic(directory/"native-build-capture.json",row,initial=True);return {"phases":{"build":{"complete_streams":row}}}
def fixture_native_calls(root):
    directory=root/"calls/call-00001";directory.mkdir(parents=True);row=success()
    row["streams"]={name:write(directory/(name+".log"),raw) for name,raw in (("stdout",b"version fixture"),("stderr",b""))}
    row["metadata"]={"kind":"lean","native":RUNTIME["compiler_native"],"original_arguments":["--version"]}
    C.atomic(directory/"receipt.json",row,initial=True);C.atomic(root/"calls.json",{"count":1,"bytes":15,"reserved":0},initial=True)
    C.atomic(root/"native-call-index.json",{"calls":[{"path":"calls/call-00001/receipt.json","identity":C.file_pin(directory/"receipt.json"),
       "kind":"lean","returncode":0}],"count":1,"stream_bytes":15},initial=True);return row
class Cases(unittest.TestCase):
    def setUp(self):self.temporary=tempfile.TemporaryDirectory(prefix="coherent-owned-");self.root=Path(self.temporary.name)
    def tearDown(self):self.temporary.cleanup()
    def refuse(self,fn,*args):
        with self.assertRaises((ValueError,KeyError,TypeError,OSError)):fn(*args)
    def calls(self,rows,context,pins):return K.validate_calls(rows,context,SELECTION,SOURCE,RUNTIME,pins)
    def test01_actual_selected_native_cover(self):
        self.assertTrue(K.selection_check(SELECTION,CURRENT,OLD));self.assertEqual(len(SELECTION["old_modules"])+len(SELECTION["mandatory_fresh_modules"]),7768)
    def test02_changed_old_source_is_refused(self):
        row=copy.deepcopy(CURRENT);name=next(iter(OLD));row[name]["identity"]["sha256"]="0"*64;self.refuse(K.selection_check,SELECTION,row,OLD)
    def test03_missing_or_surplus_new_source_is_refused(self):
        row=dict(CURRENT);del row[SELECTION["new_sources"][0]["path"]];self.refuse(K.selection_check,SELECTION,row,OLD)
        row=dict(CURRENT);row["lean/P196/Unselected.lean"]=row[next(iter(row))];self.refuse(K.selection_check,SELECTION,row,OLD)
    def test04_duplicate_public_endpoint_is_refused(self):
        row=copy.deepcopy(SELECTION);names=row["new_sources"][0]["public_declarations"];names.append(names[0]);self.refuse(K.selection_check,row,CURRENT,OLD)
    def test05_supplier_membership_cannot_inflate_module_count(self):
        row=copy.deepcopy(SELECTION);row["dependency_memberships"].append(row["dependency_memberships"][0]);self.refuse(K.selection_check,row,CURRENT,OLD)
        self.assertEqual(len({r["module"] for r in SELECTION["dependency_memberships"]}),137)
    def test06_source_selection_cannot_supply_authority(self):
        for key,value in (("Root_input",{}),("native_acceptance",True),("old_replay_credit",1),("original_endpoint_requests",1)):
            row=copy.deepcopy(SELECTION);row[key]=value;self.refuse(K.selection_check,row,CURRENT,OLD)
    def test07_compile_and_verify_domains_are_disjoint(self):
        a=K.compilation_domain(SELECTION,SOURCE,"compile");b=K.compilation_domain(SELECTION,SOURCE,"verify")
        self.assertEqual(a["modules"],SELECTION["mandatory_fresh_modules"]);self.assertEqual(b["modules"],[])
        self.assertEqual((a["partition"],b["partition"]),(36,37));self.refuse(K.compilation_domain,SELECTION,SOURCE,"restore")
    def test08_complete242_compiler_receipts_pass(self):
        rows,context,pins=fixture_calls();self.assertTrue(self.calls(rows,context,pins))
    def test09_duplicate_or_missing_compile_owner_is_refused(self):
        rows,context,pins=fixture_calls();self.refuse(self.calls,rows[:-1],context,pins);rows[-1]=copy.deepcopy(rows[0]);self.refuse(self.calls,rows,context,pins)
    def test10_old_supplier_recompilation_is_refused(self):
        rows,context,pins=fixture_calls();rows[0]["metadata"]["compilation_module"]=SELECTION["old_modules"][0];self.refuse(self.calls,rows,context,pins)
    def test11_source_changed_during_compilation_is_refused(self):
        rows,context,pins=fixture_calls();rows[0]["metadata"]["compilation_source_after"]=C.pin(b"changed");self.refuse(self.calls,rows,context,pins)
    def test12_compiler_or_context_mismatch_is_refused(self):
        for field in ("native","context"):
            rows,context,pins=fixture_calls();rows[0]["metadata"][field]=C.pin(b"another runtime");self.refuse(self.calls,rows,context,pins)
    def test13_compile_resource_or_replay_promotion_is_refused(self):
        for field,value in (("per_module_wall_seconds",1201),("per_module_address_space",8589934593),("object_before",{}),("object_after",{})):
            rows,context,pins=fixture_calls();rows[0]["metadata"][field]=value;self.refuse(self.calls,rows,context,pins)
        rows,context,pins=fixture_calls();context["inherited_replay_credit"]=True;self.refuse(self.calls,rows,context,pins)
    def test14_incomplete_or_failed_compiler_stream_is_refused(self):
        for field,value in (("returncode",1),("returncode",False),("complete_streams",False),("overflow",True),("interrupted_signal",15),("cleanup",{"killed":[1],"remaining":{}})):
            rows,context,pins=fixture_calls();rows[0][field]=value;self.refuse(self.calls,rows,context,pins)
    def test15_json_and_identity_types_are_strict(self):
        path=self.root/"x.json";path.write_bytes(b'{"x":1,"x":2}');self.refuse(K.bounded_json,path);path.write_bytes(b'{}');self.refuse(K.bounded_json,path,1)
        for value in (True,-1,1.0):
            p=dict(PIN);p["bytes"]=value;self.refuse(K.identity,p,"strict pin")
        self.refuse(K.same,{"count":True},{"count":1},"No Boolean integer alias")
    def test16_real_ordered_parts_reconstruct_the_whole(self):
        rows={"row-%04d"%i:{"value":i} for i in range(2051)};K.write_parts(self.root,"records",rows)
        self.assertEqual(K.read_parts(self.root/"records"),rows);d=K.bounded_json(self.root/"records/index.json")[1]
        self.assertEqual(len(d["parts"]),3);self.assertIs(d["whole_file_materialized"],False)
    def test17_missing_part_is_refused(self):
        K.write_parts(self.root,"records",{"x":1});(self.root/"records/part-000.json").unlink();self.refuse(K.read_parts,self.root/"records")
    def test18_surplus_part_or_wrong_directory_is_refused(self):
        K.write_parts(self.root,"records",{"x":1});write(self.root/"records/extra.json",b"{}");self.refuse(K.read_parts,self.root/"records")
        (self.root/"records/extra.json").unlink();(self.root/"records").rename(self.root/"renamed");self.refuse(K.read_parts,self.root/"renamed")
    def test19_whole_part_tampering_is_refused(self):
        K.write_parts(self.root,"records",{"x":1});write(self.root/"records/part-000.json",b'{"x":2}\n');self.refuse(K.read_parts,self.root/"records")
    def test20_part_ordinal_and_count_types_are_strict(self):
        K.write_parts(self.root,"records",{"x":1});path=self.root/"records/index.json";original=K.bounded_json(path)[1]
        for field,value in (("index",False),("index",1),("entries",True)):
            row=copy.deepcopy(original);row["parts"][0][field]=value;C.atomic(path,row);self.refuse(K.read_parts,path.parent)
    def test21_logical_whole_identity_is_recomputed(self):
        K.write_parts(self.root,"records",{"x":1});path=self.root/"records/index.json";row=K.bounded_json(path)[1]
        row["whole_logical_identity"]=C.pin(b"other whole");C.atomic(path,row);self.refuse(K.read_parts,path.parent)
    def test22_part_links_and_nonregular_files_are_refused(self):
        K.write_parts(self.root,"records",{"x":1});path=self.root/"records/part-000.json";raw=path.read_bytes();path.unlink()
        write(self.root/"target",raw);path.symlink_to(self.root/"target");self.refuse(K.read_parts,path.parent)
        path.unlink();path.mkdir();self.refuse(K.read_parts,path.parent)
    def test23_complete_evidence_census_and_caps(self):
        write(self.root/"evidence/a",b"abc");write(self.root/"evidence/b",b"de")
        rows=K.ordinary_census(self.root/"evidence",5,3,2);self.assertEqual(sum(v["bytes"] for v in rows.values()),5)
        for caps in ((4,3,2),(5,2,2),(5,3,1)):self.refuse(K.ordinary_census,self.root/"evidence",*caps)
    def test24_evidence_symlink_or_special_file_is_refused(self):
        (self.root/"evidence").mkdir();write(self.root/"other",b"x");(self.root/"evidence/link").symlink_to(self.root/"other")
        self.refuse(K.ordinary_census,self.root/"evidence");(self.root/"evidence/link").unlink()
        os.mkfifo(self.root/"evidence/fifo");self.refuse(K.ordinary_census,self.root/"evidence")
    def test25_generated_census_requires_object_and_trace(self):
        build=self.root/"build";write(build/"lib/lean/P196/F.olean",b"object");write(build/"lib/lean/P196/F.trace",b"trace")
        self.assertEqual(len(K.P.census(build,{"P196.F"},K.CAPS)),2)
        (build/"lib/lean/P196/F.trace").unlink();self.refuse(K.P.census,build,{"P196.F"},K.CAPS)
    def test26_equal_olean_does_not_hide_trace_or_replay_key_mismatch(self):
        base=self.root/"lean/.lake/build/lib/lean/P196";write(base/"F.olean",b"synthetic object");write(base/"F.trace",b"one")
        before=C.replay_object(self.root,"P196.F","fixture");write(base/"F.trace",b"two");after=C.replay_object(self.root,"P196.F","fixture")
        self.assertEqual(before["olean"],after["olean"]);self.assertNotEqual(before["trace"],after["trace"])
        self.assertNotEqual(before["replay_key"],after["replay_key"]);self.refuse(K.same,before,after,"strict object family")
    def test27_old_generated_bytes_remain_literal(self):
        s={"old_modules":["P196.Old"],"mandatory_fresh_modules":["P196.New"]}
        old={"lib/lean/P196/Old.olean":{"mode":"100644","identity":PIN}}
        after={**old,"lib/lean/P196/New.olean":{"mode":"100644","identity":PIN}}
        self.assertTrue(K.retain_old_unchanged(old,after,s));after["lib/lean/P196/Old.olean"]={"mode":"100644","identity":C.pin(b"changed")}
        self.refuse(K.retain_old_unchanged,old,after,s)
    def test28_same_run_checks_every_provider_field(self):
        K.same_provider(PROVIDER,PROVIDER,"coherent_compile")
        for key in (*K.PROVIDER_KEYS,"GITHUB_JOB"):
            row=dict(PROVIDER);row[key]="different";self.refuse(K.same_provider,row,PROVIDER,"coherent_compile")
    def test29_exact_compile_and_verify_artifact_roles(self):
        for mode in ("compile","verify"):
            row=fixture_delivery(mode);self.assertIs(K.delivery_check(row,row["provider"],mode,PIN,PIN),row)
    def test30_prior_run_artifact_scope_is_refused(self):
        row=fixture_delivery();provider=dict(row["provider"]);row["provider"]["GITHUB_RUN_ID"]="99";self.refuse(K.delivery_check,row,provider,"verify",PIN,PIN)
    def test31_duplicate_same_run_artifact_id_is_refused(self):
        row=fixture_delivery();row["compile_evidence"]["artifact_id"]=row["old_evidence"]["artifact_id"];self.refuse(K.delivery_check,row,row["provider"],"verify",PIN,PIN)
    def test32_wrong_role_digest_name_or_acquisition_count_is_refused(self):
        for field,value in (("artifact_id","0"),("artifact_digest","b"*63),("artifact_name","prior-run")):
            row=fixture_delivery();row["coherent_products"][field]=value;self.refuse(K.delivery_check,row,row["provider"],"verify",PIN,PIN)
        for value in (True,1):
            row=fixture_delivery();row["original_endpoint_requests"]=value;self.refuse(K.delivery_check,row,row["provider"],"verify",PIN,PIN)
    def test33_every_public_query_keeps_types_and_axiom_gates(self):
        total=0
        for row in SELECTION["new_sources"]:
            text=K.type_audit(row).decode();self.assertTrue(text.startswith("import "+row["module"]+"\n"))
            for name in row["public_declarations"]:self.assertIn("#check @"+name+"\n#print axioms "+name+"\n",text)
            total+=len(row["public_declarations"])
        self.assertEqual(total,1031)
        good=b"'Example.a' does not depend on any axioms\n";self.assertEqual(C.observe_axioms(good,["Example.a"]),{"Example.a":[]})
        self.refuse(C.observe_axioms,good+b"warning: fixture\n",["Example.a"])
        self.refuse(C.observe_axioms,b"'Example.a' depends on axioms: [sorryAx]\n",["Example.a"])
    def test34_resource_and_source_counts_cannot_expand(self):
        for field,key,value in (("resource_policy","address_space_bytes",8589934593),("object_bounds","max_total_bytes",68719476737),("counts","modules",7769)):
            row=copy.deepcopy(SELECTION);row[field][key]=value;self.refuse(K.selection_check,row,CURRENT,OLD)
    def test35_real_build_capture_bytes_and_exact_command(self):
        report=fixture_capture(self.root);K.validate_capture(self.root,report,Path("/fixture/repo"))
        row=copy.deepcopy(report);row["phases"]["build"]["complete_streams"]["argv"]=["lake","build","P196.F"]
        C.atomic(self.root/"native-build-capture.json",row["phases"]["build"]["complete_streams"]);self.refuse(K.validate_capture,self.root,row,Path("/fixture/repo"))
        write(self.root/"native-build.stdout",b"altered");self.refuse(K.validate_capture,self.root,report,Path("/fixture/repo"))
    def test36_complete_real_call_files_and_budget(self):
        fixture_native_calls(self.root);self.assertEqual(K.read_call_evidence(self.root,{"runtime_key":RUNTIME},self.root,"fixture",[]),({},[]))
    def test37_missing_call_stream_or_wrong_index_is_refused(self):
        fixture_native_calls(self.root);path=self.root/"calls/call-00001/stdout.log";path.write_bytes(b"altered")
        self.refuse(K.read_call_evidence,self.root,{"runtime_key":RUNTIME},self.root,"fixture",[])
        path.write_bytes(b"version fixture");C.atomic(self.root/"native-call-index.json",{"calls":[],"count":0,"stream_bytes":0})
        self.refuse(K.read_call_evidence,self.root,{"runtime_key":RUNTIME},self.root,"fixture",[])
    def test38_complete_four_journal_records_are_copied_before_restore(self):
        product=self.root/"products/current";config={"original":{"artifacts":[{"kind":"product","name":"original"}]}}
        mapping={"proof/completed-custody.json":{"current":1},"proof/diagnostic-first.json":{"first":1},
          "run8_products/original/proof/completed-custody.json":{"original":1},"proof/diagnostics/prefix/p196-public-evidence/execution.json":{"execution":1}}
        for path,row in mapping.items():write(product/path,C.encoded(row))
        evidence=self.root/"evidence";evidence.mkdir();target=K.retain_journal_copy(self.root/"products",{"bridge":{"artifact_name":"current"}},evidence,config)
        self.assertEqual(set(p.name for p in target.iterdir()),{"completed-custody.json","diagnostic-first.json","original-journal.json","execution.json"})
        self.assertEqual((target/"original-journal.json").read_bytes(),C.encoded({"original":1}))
        self.refuse(K.retain_journal_copy,self.root/"products",{"bridge":{"artifact_name":"current"}},evidence,config)
    def test39_journal_delegation_uses_complete_original_bytes_and_old_authority(self):
        rows={"completed-custody.json":{"Root_input":PIN},"diagnostic-first.json":{"fixture_first":True},
          "original-journal.json":{"fixture_original":True},"execution.json":{"fixture_execution":True}}
        for name,row in rows.items():write(self.root/name,C.encoded(row))
        cfg={"execution_pins":{"prefix":C.pin(C.encoded(rows["execution.json"]))}};seen=[];expected={"fixture_barrier":True}
        class Delegate:
            @staticmethod
            def journal_closure(custody,first,raw,journal,execution,configuration,held):
                if [custody,first,journal,execution]!=[rows[n] for n in ("completed-custody.json","diagnostic-first.json","original-journal.json","execution.json")]:raise ValueError("Incomplete delegate inputs")
                if raw!=C.encoded(journal) or configuration!=cfg or held!="fixture":raise ValueError("Wrong whole original bytes")
                seen.append(True);return expected
        value=K.validate_journal_copy(self.root,cfg,"fixture",Delegate,expected,PIN)
        self.assertEqual(seen,[True]);self.assertEqual(value["original_endpoint_requests_by_this_consumer"],0)
        self.refuse(K.validate_journal_copy,self.root,cfg,"fixture",Delegate,{"fixture_barrier":False},PIN)
        self.refuse(K.validate_journal_copy,self.root,cfg,"fixture",Delegate,expected,C.pin(b"different old authority"))
        # Execute the selected Runtime.verify body, with real product restoration.
        # Only producer/runtime fixtures are synthetic; no bootstrap, Lean or network runs.
        runtime=next(n for n in ast.parse((PACKAGE/"coherent_native.py").read_bytes()).body
                     if isinstance(n,ast.ClassDef) and n.name=="Runtime")
        method=copy.deepcopy(next(n for n in runtime.body if isinstance(n,ast.FunctionDef) and n.name=="verify"))
        modules=sorted(SELECTION["old_modules"]+SELECTION["mandatory_fresh_modules"])
        producer_repo=self.root/"ordering-producer";build=producer_repo/"lean/.lake/build"
        for module in modules:
            base=build/"lib/lean"/Path(*module.split("."))
            write(base.with_suffix(".olean"),("ordering fixture object "+module).encode())
            write(base.with_suffix(".trace"),("ordering fixture trace "+module).encode())
        files=K.P.census(build,set(modules),K.CAPS);old_files=K.retained_old_files(files,SELECTION)
        objects=K.object_rows(producer_repo,SELECTION,RUNTIME["toolchain"])
        calls,context,pins=fixture_calls();product=self.root/"ordering-product"
        controls=C.file_pin(PACKAGE/"controls.json")
        K.emit_product(build,product,SELECTION,SOURCE,{"runtime_key":RUNTIME,"context_body":context},
          PROVIDER,success(K.compile_command(SELECTION)),calls,objects,old_files,
          {"complete_runtime_journal_barrier":expected},PIN,controls,{})
        manifest_raw,manifest=K.bounded_json(product/"manifest.json")
        compile_evidence=self.root/"ordering-compile-evidence"
        journal_dir=compile_evidence/"p196-public-evidence/original-prefix-journal"
        fixture_rows=copy.deepcopy(rows)
        fixture_rows["original-journal.json"]["requests"]={"previously_closed":1,"forbidden_retries":0}
        consumer=self.root/"ordering-consumer";destination=consumer/"lean/.lake/build"
        evidence=self.root/"ordering-consumer-evidence";evidence.mkdir()
        restored=[];proof_calls=[];failure=[None]
        class JournalDelegate:
            @staticmethod
            def journal_closure(custody,first,raw,journal,execution,configuration,held):
                if [custody,first,journal,execution]!=[fixture_rows[n] for n in
                   ("completed-custody.json","diagnostic-first.json","original-journal.json","execution.json")]:
                    raise ValueError("Incomplete original fixture counters or records")
                if raw!=C.encoded(journal) or configuration!=cfg or held!="fixture":
                    raise ValueError("Different complete original fixture journal")
                return expected
        class RestorationReached(RuntimeError):pass
        def producer_proof(root,observed,selection,source,provider,root_pin,control_pin):
            self.assertEqual((Path(root),observed,selection,source,provider,root_pin,control_pin),
              (compile_evidence,manifest,SELECTION,SOURCE,PROVIDER,PIN,controls))
            proof_calls.append(True)
            if failure[0]=="compile-proof":raise ValueError("Synthetic failed producer proof")
            return {"fixture_producer":True},{"fixture_query_scope":True}
        def actual_restore(*args):
            result=K.restore_product(*args);restored.append(result)
            raise RestorationReached("Actual complete product restored after the journal barrier")
        proxy=types.SimpleNamespace(bounded_json=K.bounded_json,same=K.same,
          validate_compile_evidence=producer_proof,validate_journal_copy=K.validate_journal_copy,
          restore_product=actual_restore)
        namespace={"K":proxy,"C":C,"R":JournalDelegate,"Path":Path,"PACKAGE":PACKAGE}
        exec(compile(ast.fix_missing_locations(ast.Module(body=[method],type_ignores=[])),
                     "<selected literal Runtime.verify>","exec"),namespace)
        consumer_fixture=types.SimpleNamespace(prepare=lambda value:None,delivery=lambda:{},
          args=types.SimpleNamespace(products=str(product),compile_evidence=str(compile_evidence)),
          repo=consumer,selection=SELECTION,source_key=lambda:SOURCE,runtime_key=RUNTIME,
          provider=PROVIDER,coherent_Root_pin=PIN,evidence=evidence,
          old_configuration=cfg,held="fixture",old_Root_pin=PIN)
        for label in ("missing-journal","malformed-journal","missing-counter","wrong-old-authority",
                      "noncanonical-manifest","compile-proof"):
            with self.subTest(pre_restore_refusal=label):
                for name,row in fixture_rows.items():write(journal_dir/name,C.encoded(row))
                write(product/"manifest.json",manifest_raw);failure[0]=label;proof_calls.clear()
                if label=="missing-journal":(journal_dir/"original-journal.json").unlink()
                elif label=="malformed-journal":write(journal_dir/"original-journal.json",b"{")
                elif label=="missing-counter":write(journal_dir/"original-journal.json",C.encoded({"fixture_original":True}))
                elif label=="wrong-old-authority":write(journal_dir/"completed-custody.json",C.encoded({"Root_input":C.pin(b"wrong Root")}))
                elif label=="noncanonical-manifest":write(product/"manifest.json",manifest_raw+b" ")
                self.refuse(namespace["verify"],consumer_fixture)
                self.assertEqual(restored,[]);self.assertFalse(destination.exists());self.assertFalse(destination.is_symlink())
                self.assertEqual(proof_calls,[] if label=="noncanonical-manifest" else [True])
        self.assertEqual(K.P.census(product/"payload",set(modules),K.CAPS),files)
        for name,row in fixture_rows.items():write(journal_dir/name,C.encoded(row))
        write(product/"manifest.json",manifest_raw);failure[0]=None;proof_calls.clear()
        with self.assertRaises(RestorationReached):namespace["verify"](consumer_fixture)
        self.assertEqual(proof_calls,[True]);self.assertEqual(len(restored),1)
        self.assertEqual(restored[0],(manifest,files,objects));self.assertEqual(len(restored[0][2]),7768)
        self.assertEqual(K.P.census(destination,set(modules),K.CAPS),files)
    def test40_full7768_synthetic_object_family_roundtrip_and_tamper_refusal(self):
        repo=self.root/"producer";build=repo/"lean/.lake/build";modules=sorted(SELECTION["old_modules"]+SELECTION["mandatory_fresh_modules"])
        for module in modules:
            base=build/"lib/lean"/Path(*module.split("."))
            write(base.with_suffix(".olean"),("fixture object "+module).encode());write(base.with_suffix(".trace"),("fixture trace "+module).encode())
        files=K.P.census(build,set(modules),K.CAPS);old=K.retained_old_files(files,SELECTION)
        objects=K.object_rows(repo,SELECTION,RUNTIME["toolchain"]);calls,context,pins=fixture_calls()
        product=self.root/"product";phase=success(K.compile_command(SELECTION));runtime={"runtime_key":RUNTIME,"context_body":context}
        K.emit_product(build,product,SELECTION,SOURCE,runtime,PROVIDER,phase,calls,objects,old,{"fixture_only":True},PIN,PIN,{})
        manifest=K.bounded_json(product/"manifest.json")[1];wrong=copy.deepcopy(manifest);wrong["provider"]["GITHUB_RUN_ID"]="99"
        C.atomic(product/"manifest.json",wrong);destination=self.root/"consumer/lean/.lake/build";evidence=self.root/"consumer-evidence";evidence.mkdir()
        self.refuse(K.restore_product,product,destination,self.root/"consumer",SELECTION,SOURCE,RUNTIME,PROVIDER,PIN,PIN,evidence)
        self.assertFalse(destination.exists());C.atomic(product/"manifest.json",manifest)
        restored,observed,actual=K.restore_product(product,destination,self.root/"consumer",SELECTION,SOURCE,RUNTIME,PROVIDER,PIN,PIN,evidence)
        self.assertEqual(observed,files);self.assertEqual(actual,objects);self.assertEqual(len(actual),7768);self.assertIs(restored["kernel_replay_acceptance"],False)

EXPECTED=[name for name in Cases.__dict__ if name.startswith("test")]
if len(EXPECTED)!=40 or EXPECTED!=sorted(EXPECTED):raise ValueError("Exact ordered40 case domain")
class OwnedResult(unittest.TextTestResult):
    def __init__(self,*args,**kwargs):super().__init__(*args,**kwargs);self.started_ids=[];self.passed_ids=[]
    def startTest(self,test):self.started_ids.append(test._testMethodName);super().startTest(test)
    def addSuccess(self,test):self.passed_ids.append(test._testMethodName);super().addSuccess(test)
def main():
    p=argparse.ArgumentParser();p.add_argument("--evidence",required=True);args=p.parse_args();path=Path(args.evidence)
    C.need(path.is_absolute() and not path.is_relative_to(PACKAGE) and not path.exists() and not path.is_symlink(),"New external owned case receipt")
    path.parent.mkdir(parents=True,exist_ok=True)
    def deadline(signum,frame):raise TimeoutError("Bounded300-second owned Python cases")
    signal.signal(signal.SIGALRM,deadline);signal.alarm(300);C.limits(cpu=300,address=8589934592)()
    before={name:C.file_pin(PACKAGE/name) for name in ("coherent_core.py","coherent_native.py","test_coherent.py","selection.json","current-inventory.json","old-inventory.json")}
    def blocked(*args,**kwargs):raise RuntimeError("No network or original endpoint in owned Python cases")
    old_socket,old_connection=socket.socket,socket.create_connection;socket.socket=blocked;socket.create_connection=blocked;start=time.monotonic()
    try:result=unittest.TextTestRunner(verbosity=2,resultclass=OwnedResult).run(unittest.TestSuite(Cases(name) for name in EXPECTED))
    finally:socket.socket=old_socket;socket.create_connection=old_connection
    after={name:C.file_pin(PACKAGE/name) for name in before};C.need(before==after,"All selected case/source bytes unchanged")
    row={"schema":"p196.coherent7768.owned-cases.v1","qualification":"Actual Python file/I/O and refusal cases; synthetic object bytes; no Lean, native replay, Root grant or original endpoint acquisition.",
      "expected_ids":EXPECTED,"started_ids":result.started_ids,"passed_ids":result.passed_ids,"tests_run":result.testsRun,
      "failures":[[t._testMethodName,s] for t,s in result.failures],"errors":[[t._testMethodName,s] for t,s in result.errors],"skips":result.skipped,
      "expected_failures":result.expectedFailures,"unexpected_successes":[t._testMethodName for t in result.unexpectedSuccesses],
      "source_before":before,"source_after":after,"elapsed_seconds":round(time.monotonic()-start,6),"original_endpoint_requests":0,"native_acceptance":False}
    passed=result.wasSuccessful() and row["expected_ids"]==row["started_ids"]==row["passed_ids"] and result.testsRun==40 and all(not row[k] for k in ("failures","errors","skips","expected_failures","unexpected_successes"))
    row["status"]="PASSED_EXACT_40_PYTHON_CASES" if passed else "FAILED_OWNED_CASES"
    C.atomic(path,row,initial=True);signal.alarm(0);print("COHERENT7768_ACTUAL_CASES "+json.dumps({"status":row["status"],"report":C.file_pin(path),"count":40},sort_keys=True));return 0 if passed else 1
if __name__=="__main__":raise SystemExit(main())

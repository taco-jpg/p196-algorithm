function checkCase36Only(bundle,H) {
 const records=[],eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
 const check=(id,pass,evidence)=>records.push({id,pass:!!pass,evidence});
 const pin=(id,x)=>check(id,eq(H.pin(x.text),x.pin),x.pin);
 for(const [k,x]of Object.entries(bundle.documents))pin("pin:"+k,x);
 const base=bundle.documents.baseline.text,now=bundle.documents.source.text;
 const inv=bundle.inverse,api=bundle.api,oldApi=bundle.old_api;
 check("whole-forward",base.slice(0,inv.start_char)+inv.after+base.slice(inv.start_char+inv.before.length)===now,inv.current);
 check("whole-reverse",now.slice(0,inv.start_char)+inv.before+now.slice(inv.start_char+inv.after.length)===base,inv.baseline);
 check("whole-prefix",eq(H.pin(base.slice(0,inv.start_char)),inv.prefix_pin),inv.prefix_pin);
 check("whole-suffix",eq(H.pin(base.slice(inv.start_char+inv.before.length)),inv.suffix_pin),inv.suffix_pin);
 let editText=inv.before;
 for(const [i,e]of inv.internal_edits.entries()){
  check("internal-before:"+i,editText.slice(e.start_in_current,e.start_in_current+e.before.length)===e.before,e.label);
  check("internal-before-pin:"+i,eq(H.pin(e.before),e.before_pin),e.label);
  check("internal-after-pin:"+i,eq(H.pin(e.after),e.after_pin),e.label);
  editText=editText.slice(0,e.start_in_current)+e.after+editText.slice(e.start_in_current+e.before.length);
 }
 check("all-internal-forward",editText===inv.after,inv.internal_edits.length);
 for(const [i,e]of inv.internal_edits.map((e,i)=>[i,e]).reverse()){
  check("internal-reverse:"+i,editText.slice(e.start_in_current,e.start_in_current+e.after.length)===e.after,e.label);
  editText=editText.slice(0,e.start_in_current)+e.before+editText.slice(e.start_in_current+e.after.length);
 }
 check("all-internal-reverse",editText===inv.before,inv.internal_edits.length);
 const own=api.own,called=api.called;
 check("whole-fixture-assembly",api.header+own.map(r=>r.full).join("")+api.tail===now,own.length);
 check("own-count",own.length===46,own.length);
 const cases=own.filter(r=>/^test_\d\d_/.test(r.name));
 check("case-count",cases.length===38,cases.map(r=>r.name));
 check("case-id-sequence",cases.every((r,i)=>Number(r.name.slice(5,7))===i+1),38);
 for(const r of own){
  const prior=oldApi.own.find(x=>x.name===r.name),p=now.indexOf(r.full);
  check("own-reconstruction:"+r.name,r.signature+r.separator+r.body===r.full,r.signature);
  check("own-full:"+r.name,eq(H.pin(r.full),r.full_pin),r.full_pin);
  check("own-signature:"+r.name,eq(H.pin(r.signature),r.signature_pin),r.signature_pin);
  check("own-body:"+r.name,eq(H.pin(r.body),r.body_pin),r.body_pin);
  check("own-span:"+r.name,p>=0&&eq(r.span,{start_byte:H.utf8(now.slice(0,p)).length,end_byte:H.utf8(now.slice(0,p+r.full.length)).length}),r.span);
  check("own-source:"+r.name,eq(r.source,bundle.documents.source.pin),r.source);
  check("only-case36-changed:"+r.name,r.name==="test_36_exact_late_original_metadata_authentication"?r.full!==prior.full:r.full===prior.full,{changed:r.full!==prior.full});
 }
 const ctl=bundle.documents.controller.text,ci=bundle.controller_inverse,ctlOld=bundle.documents.old_controller.text;
 check("controller-one-function-inverse",ctlOld.slice(0,ci.start_char)+ci.after+ctlOld.slice(ci.start_char+ci.before.length)===ctl,ci.function_name);
 check("called-count",called.length===34,called.length);
 for(const r of called){
  const p=ctl.indexOf(r.full),prior=oldApi.called.find(x=>x.name===r.name);
  check("called-reconstruction:"+r.name,r.signature+r.separator+r.body===r.full,r.signature);
  check("called-full:"+r.name,eq(H.pin(r.full),r.full_pin),r.full_pin);
  check("called-signature:"+r.name,eq(H.pin(r.signature),r.signature_pin),r.signature_pin);
  check("called-body:"+r.name,eq(H.pin(r.body),r.body_pin),r.body_pin);
  check("called-span:"+r.name,p>=0&&eq(r.span,{start_byte:H.utf8(ctl.slice(0,p)).length,end_byte:H.utf8(ctl.slice(0,p+r.full.length)).length}),r.span);
  check("called-source:"+r.name,eq(r.source,bundle.documents.controller.pin),r.source);
  check("only-late-helper-changed:"+r.name,r.name==="authenticate_late_original"?r.full===ci.after:r.full===prior.full,r.name);
 }
 const body=cases[35].full,oldBody=oldApi.own.find(r=>r.name===cases[35].name).full;
 check("old-negative-dictionary-exact",body.slice(body.indexOf("            document_changes = {"),body.indexOf("            if change in document_changes:"))===oldBody.slice(oldBody.indexOf("            document_changes = {"),oldBody.indexOf("            if change in document_changes:")),true);
 check("old-negative-loop-exact",body.slice(body.indexOf("        for number, change in enumerate(changes):"),body.indexOf("        # Exercise the actual staged"))===oldBody.slice(oldBody.indexOf("        for number, change in enumerate(changes):"))+"\n",true);
 check("old-process-negatives-exact",body.slice(body.indexOf("        process_changes = {"),body.indexOf("        def prepared"))===oldBody.slice(oldBody.indexOf("        process_changes = {"),oldBody.indexOf("        def prepared")),true);
 check("synthetic-historical23",body.includes('for i in range(23)]}'),23);
 check("synthetic-current37",body.includes('for i in range(23, 37))'),37);
 check("actual-staged-pins",body.includes('C.verify_bytes(data, C.LATE_METADATA_BINDINGS[name], "fixture exact staged Late " + name)'),true);
 check("actual-positive",body.includes('staged_receipt = invoke(staged_values(), "actual-valid",')&&body.includes('historical_forward=C.HISTORICAL_FORWARD_ROW'),true);
 check("historical-full-row-membership",body.includes("self.assertIn(item, current_foundations)"),true);
 for(const label of ["missing-historical-row","duplicate-historical-row","changed-historical-source","changed-historical-object","changed-historical-path","changed-historical-qualification","current-count-short","current-count-long","changed-bundle-metadata"])check("new-rejection:"+label,body.includes('"'+label+'"'),label);
 for(const name of ["git_blob","api_json","urlopen","run_process","Popen","run","download_toolchain","decode_object","bounded_gzip","decompress","open","ZipFile","copy_original","restore_foundation"])check("denied-helper:"+name,body.includes('"'+name+'", side_effect=denied)'),name);
 check("not-called-postcondition",body.includes("operation.assert_not_called()"),true);
 check("unexpected-assertion-not-swallowed",body.includes("with self.assertRaises(error):")&&!body.includes("except Exception")&&!body.includes("except BaseException"),true);
 check("raw-pending-positive",body.includes('self.assertEqual(staged_receipt["raw_decode_and_identity_verification"], "REQUIRED_BEFORE_INSTALL")'),true);
 check("no-output-object",body.includes('self.assertEqual(list(output.rglob("*.olean")), [])')&&body.includes('self.assertEqual(list(output.rglob("*.gz")), [])'),true);
 const m=bundle.manifest,old=bundle.metadata["LATE_SOURCE_RESTORATION.json"].value,selected=m.foundation_bundle.selected,historical=old.foundation_bundle.selected;
 check("actual-old23",historical.length===23&&new Set(historical.map(r=>r.module)).size===23,23);
 check("actual-current37",selected.length===37&&new Set(selected.map(r=>r.module)).size===37,37);
 const rest=o=>Object.fromEntries(Object.entries(o).filter(([k])=>k!=="selected"));
 check("actual-other-bundle-fields",eq(rest(old.foundation_bundle),rest(m.foundation_bundle)),Object.keys(rest(old.foundation_bundle)));
 for(const r of historical)check("actual-full-historical-row:"+r.module,selected.some(x=>eq(x,r)),r);
 for(const [name,x]of Object.entries(bundle.metadata)){
  pin("metadata:"+name,x);check("metadata-manifest-pin:"+name,eq(x.pin,m.late_metadata_bindings[name]),x.pin);
 }
 function constant(name){const tag=name+" = json.loads(r'''",a=ctl.indexOf(tag);if(a<0)throw Error("CONSTANT:"+name);const b=ctl.indexOf("''')",a+tag.length);return JSON.parse(ctl.slice(a+tag.length,b));}
 check("actual-late-bindings",eq(constant("LATE_METADATA_BINDINGS"),m.late_metadata_bindings),8);
 check("actual-late-prior",eq(constant("LATE_ORIGINAL_VERIFICATION"),m.prior_late_verification),true);
 check("actual-late-row",eq(m.original_objects.filter(r=>r.module==="P196.W20ScalarT240.LatePrefixTransport"),[constant("LATE_ORIGINAL_ROW")]),true);
 check("actual-historical-forward",eq(old.original_objects,[constant("HISTORICAL_FORWARD_ROW")]),true);
 check("historical-forward-not-current-first",m.original_objects[0].module!==constant("HISTORICAL_FORWARD_ROW").module,m.original_objects[0].module);
 check("no-fixture-execution",bundle.fixture_invocations===0,0);
 const failures=records.filter(r=>!r.pass);
 return {schema:"p196-core97-case36-source-static-comparison-v1",status:failures.length?"SOURCE_STATIC_BLOCKED":"PASS_SOURCE_ONLY_NOT_INVOKED",checks:records.length,failures:failures.length,records,scope:{cases:38,changed_cases:1,unchanged_cases:37,historical_foundations:23,current_foundations:37,metadata_files:8},actions:{python_ast:0,fixture:0,controller:0,native:0,payload_acquisition:0},qualification:"Independent execution is still required; only source bytes, whole inverses, complete APIs and already retained metadata were compared."};
}

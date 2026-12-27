function reviewColumnFixture(S, H) {
  const checks=[], apiRecords=[], inverseMaps=[];
  const stable=v=>Array.isArray(v)?"["+v.map(stable).join(",")+"]":v&&typeof v==="object"?"{"+Object.keys(v).sort().map(k=>JSON.stringify(k)+":"+stable(v[k])).join(",")+"}":JSON.stringify(v);
  const same=(a,b)=>stable(a)===stable(b);
  const check=(id,ok,detail)=>{checks.push({id,pass:!!ok,...(detail===undefined?{}:{detail})});};
  const pinCheck=(id,text,pin)=>{const actual=H.pin(text);for(const k of ["git_blob","bytes","sha256"])check(id+"."+k,actual[k]===pin[k],{expected:pin[k],actual:actual[k]});return actual;};
  const full=s=>S[s].text, obj=s=>S[s].value;
  const count=(s,t)=>s.split(t).length-1;
  for(const [key,v] of Object.entries(S)) if(v&&typeof v.text==="string"&&v.pin) pinCheck("input."+key,v.text,v.pin);
  const src=full("fixture"), old=full("baseline_fixture"), controller=full("controller"), inv=obj("fixture_inverse"), api=obj("fixture_api");
  check("fixture.ASCII_offsets",H.utf8(src).length===src.length&&H.utf8(old).length===old.length);
  check("fixture.operations.six",inv.operations.length===6);
  check("fixture.changed_ids",same(inv.changed_case_ids,[9,10,21,32,34,35]));
  let projected=old, delta=0;
  for(const op of inv.operations){
    check("fixture.inverse."+op.name+".old_unique",count(old,op.before)===1);
    check("fixture.inverse."+op.name+".old_position",old.slice(op.start,op.start+op.before.length)===op.before);
    const currentStart=op.start+delta;
    check("fixture.inverse."+op.name+".current_position",src.slice(currentStart,currentStart+op.after.length)===op.after);
    check("fixture.inverse."+op.name+".function_name",op.before.startsWith("    def "+op.name+"(")&&op.after.startsWith("    def "+op.name+"("));
    inverseMaps.push({name:op.name,old_start:op.start,current_start:currentStart,old_pin:H.pin(op.before),current_pin:H.pin(op.after)});
    delta+=op.after.length-op.before.length;
  }
  for(const op of [...inv.operations].sort((a,b)=>b.start-a.start))projected=projected.slice(0,op.start)+op.after+projected.slice(op.start+op.before.length);
  check("fixture.whole.forward",projected===src);
  let back=src;
  for(const m of [...inverseMaps].sort((a,b)=>b.current_start-a.current_start)){
    const op=inv.operations.find(x=>x.name===m.name);
    back=back.slice(0,m.current_start)+op.before+back.slice(m.current_start+op.after.length);
  }
  check("fixture.whole.reverse",back===old);
  const pyBlocks=(s,methods)=>{
    const re=methods?/^(?: {4})?def ([A-Za-z_]\w*)\(/gm:/^def ([A-Za-z_]\w*)\(/gm, found=[...s.matchAll(re)];
    return found.map((m,i)=>{let end=i+1<found.length?found[i+1].index:s.length;const classBoundary=s.slice(m.index,end).search(/^class /m);if(classBoundary>=0)end=m.index+classBoundary;return {name:m[1],start:m.index,end,full:s.slice(m.index,end)};});
  };
  const own=pyBlocks(src,true), prior=pyBlocks(old,true), called=pyBlocks(controller,false);
  check("fixture.own_count",own.length===43&&api.own.length===43);
  check("fixture.called_count",api.called.length===22);
  check("fixture.own_names_complete",same(own.map(x=>x.name),api.own.map(x=>x.name)));
  const cases=own.filter(x=>/^test_\d\d_/.test(x.name));
  check("fixture.case_ids_exact",same(cases.map(x=>Number(x.name.slice(5,7))),Array.from({length:35},(_,i)=>i+1)));
  const changed=[], unchanged=[];
  for(const row of api.own){
    const block=own.find(x=>x.name===row.name), was=prior.find(x=>x.name===row.name);
    check("own."+row.name+".whole",!!block&&block.full===row.full);
    pinCheck("own."+row.name+".pin",row.full,row.pin);
    check("own."+row.name+".baseline",!!was&&same(H.pin(was.full),row.baseline));
    check("own."+row.name+".unchanged_flag",row.unchanged===(block.full===was.full));
    if(/^test_/.test(row.name))(block.full===was.full?unchanged:changed).push(Number(row.name.slice(5,7)));
    let functionFull=block.full, entrypoint="";
    if(row.name==="main"){
      const cut=functionFull.indexOf('if __name__ == "__main__":');
      check("fixture.main.explicit_entrypoint",cut>=0);
      if(cut>=0){entrypoint=functionFull.slice(cut);functionFull=functionFull.slice(0,cut);}
    }
    const nl=functionFull.indexOf("\n"), signature=functionFull.slice(0,nl),body=functionFull.slice(nl+1);
    check("own."+row.name+".signature",signature.trimStart().startsWith("def "+row.name+"(")&&signature.endsWith(":"));
    apiRecords.push({kind:"fixture",name:row.name,source:S.fixture.pin,source_file:"source/tests.py",span_utf8:[H.utf8(src.slice(0,block.start)).length,H.utf8(src.slice(0,block.end)).length],full_block:block.full,full_block_pin:H.pin(block.full),function_full:functionFull,function_pin:H.pin(functionFull),signature,signature_pin:H.pin(signature),separator:"\n",body,body_pin:H.pin(body),entrypoint_suffix:entrypoint,entrypoint_pin:entrypoint?H.pin(entrypoint):null,baseline_pin:row.baseline,unchanged:row.unchanged});
  }
  check("fixture.only_six_changes",same(changed,[9,10,21,32,34,35]));
  check("fixture.unchanged_29",unchanged.length===29&&same(unchanged,inv.unchanged_case_ids));
  for(const row of api.called){
    const block=called.find(x=>x.name===row.name);
    check("called."+row.name+".complete",!!block&&block.full===row.full);
    pinCheck("called."+row.name+".pin",row.full,row.pin);
    if(block){
      const nl=block.full.indexOf("\n"),signature=block.full.slice(0,nl),body=block.full.slice(nl+1);
      apiRecords.push({kind:"called_controller",name:row.name,source:S.controller.pin,source_file:"reference/controller.py",span_utf8:[H.utf8(controller.slice(0,block.start)).length,H.utf8(controller.slice(0,block.end)).length],full_block:block.full,full_block_pin:H.pin(block.full),signature,signature_pin:H.pin(signature),separator:"\n",body,body_pin:H.pin(body),review_basis:"Root core169 reused; complete byte/API binding only"});
    }
  }
  const ii=obj("inputs_inverse"), bi=obj("baseline_inputs"), ci=obj("inputs_template");
  check("inputs.operations.32",ii.operations.length===32);
  let iiForward=JSON.parse(JSON.stringify(bi));
  for(const op of ii.operations){
    check("inputs."+op.field+".presence",Object.prototype.hasOwnProperty.call(iiForward,op.field)===op.before_present);
    check("inputs."+op.field+".before",!op.before_present||same(iiForward[op.field],op.before));
    check("inputs."+op.field+".after",same(ci[op.field],op.after));
    iiForward[op.field]=op.after;
  }
  check("inputs.whole.forward",JSON.stringify(iiForward,null,2)+"\n"===full("inputs_template"));
  let iiBack=JSON.parse(JSON.stringify(ci));
  for(const op of [...ii.operations].reverse()){if(op.before_present)iiBack[op.field]=op.before;else delete iiBack[op.field];}
  check("inputs.whole.reverse",JSON.stringify(iiBack,null,2)+"\n"===full("baseline_inputs"));
  const wi=obj("workflow_inverse"), w=full("workflow_template"), wb=full("baseline_workflow");
  check("workflow.operations.eight",wi.operations.length===8);
  let wf=wb;
  for(let i=0;i<wi.operations.length;i++){const op=wi.operations[i];check("workflow.op"+i+".before_count",count(wf,op.before)===op.count);wf=wf.split(op.before).join(op.after);}
  check("workflow.whole.forward",wf===w);
  let wr=w;
  for(const [i,op] of [...wi.operations].reverse().entries()){check("workflow.reverse"+i+".after_count",count(wr,op.after)===op.count);wr=wr.split(op.after).join(op.before);}
  check("workflow.whole.reverse",wr===wb);
  const pi=obj("parser_inverse"),p=full("parser_source"),pb=full("parser_baseline");
  check("parser.one_insertion",count(p,pi.insertion)===1&&count(pb,pi.insertion)===0);
  check("parser.insertion125",H.utf8(pi.insertion).length===125&&pi.insertion_bytes===125);
  check("parser.whole.reverse",p.replace(pi.insertion,"")===pb);
  check("parser.whole.forward",pb.replace("  const protocols = {\n","  const protocols = {\n"+pi.insertion)===p);
  const protocolRows=s=>[...s.matchAll(/^    ([A-Za-z_]\w*): \{prefix: "([^"]+)", schema: "([^"]+)"\},?$/gm)].map(x=>({name:x[1],prefix:x[2],schema:x[3]}));
  const currentProtocols=protocolRows(p),oldProtocols=protocolRows(pb);
  check("parser.protocol_count",currentProtocols.length===26&&oldProtocols.length===25);
  check("parser.old25_exact",same(currentProtocols.slice(1),oldProtocols));
  check("parser.new_protocol",same(currentProtocols[0],{name:"column_normalization",prefix:"P196_COLUMN_NORMALIZATION",schema:"p196-column-normalization-retained-text-parts-v1"}));
  const parserBlocks=s=>{
    const ms=[...s.matchAll(/^  function ([A-Za-z_]\w*)\(/gm)],end=s.indexOf("  return {protocols, scan, finalResult, groups, materialize, stable, pinEqual};");
    return ms.map((m,i)=>({name:m[1],start:m.index,end:i+1<ms.length?ms[i+1].index:end,full:s.slice(m.index,i+1<ms.length?ms[i+1].index:end)}));
  };
  const pn=parserBlocks(p),po=parserBlocks(pb);
  check("parser.nine_function_names",same(pn.map(x=>x.name),["require","stable","same","pinEqual","encodedJSON","scan","finalResult","groups","materialize"]));
  for(const b of pn){
    const oldb=po.find(x=>x.name===b.name);check("parser."+b.name+".exact",!!oldb&&oldb.full===b.full);
    apiRecords.push({kind:"parser",name:b.name,source:S.parser_source.pin,source_file:"source/retained_log_intake.js",span_utf8:[H.utf8(p.slice(0,b.start)).length,H.utf8(p.slice(0,b.end)).length],full_block:b.full,full_block_pin:H.pin(b.full),baseline_pin:H.pin(oldb.full),unchanged:true});
  }
  const r=obj("restoration"),contract=obj("contract"),review=obj("CORE_REVIEW");
  for(const [field,key] of [["controller","controller"],["tests","fixture"],["restoration","restoration"]])check("binding.inputs."+field,same(ci[field],S[key].pin));
  for(const [field,key] of [["controller","controller"],["restoration","restoration"],["contract","contract"]])check("binding.core."+field,same(review[field],S[key].pin));
  check("binding.core169",review.checks===169&&review.failures===0&&review.activation_released===false);
  check("binding.core_reused",same(ci.controller_review,S.CORE_REVIEW.pin)&&same(ci.restoration_review,S.CORE_REVIEW.pin));
  check("scope.three_views",same(ci.scope,r.scope)&&same(ci.scope,contract.scope));
  check("scope.one_two_three_fourteen",r.scope.subjects===1&&r.scope.original_dependencies===2&&r.scope.total_modules===3&&r.scope.new_source_axiom_commands===14);
  check("scope.fixture35",ci.required_synthetic_tests===35&&r.required_synthetic_cases===35&&contract.required_synthetic_cases===35&&src.includes("EXPECTED_TESTS = 35"));
  check("scope.originals_spec_tail",same(r.foundation_bundle.selected.map(x=>x.module),["P196.W20ScalarT240.Spec","P196.W20ScalarT240.Tail"]));
  check("scope.research_originals_none",r.original_objects.length===0&&r.selected_official_modules.length===0&&ci.selected_official_modules.length===0);
  check("scope.exact_import_chain",same(r.imports,{"P196.W20ScalarT240.Spec":["Std"],"P196.W20ScalarT240.Tail":["P196.W20ScalarT240.Spec"],"P196.W20ScalarT240.ColumnNormalization":["P196.W20ScalarT240.Tail"]}));
  check("scope.first_invocation",r.subjects.length===1&&r.subjects[0].module==="P196.W20ScalarT240.ColumnNormalization"&&r.subjects[0].status==="NOT_INVOKED"&&r.subjects[0].prior_status==="NOT_INVOKED");
  const names=["lowCarryAt_zero","highCarryAt_zero","lowCarryAt_length","highCarryAt_length","lowCarryAt_succ","lowDigitAt_eq","highCarryAt_eq","highDigitAt_eq","lowCarryAt_le_one","highCarryAt_le_one","lowDigitAt_lt_ten","highDigitAt_lt_ten","column_equations","edge_ports"];
  check("scope.exact14prints",same(r.subjects[0].axiom_commands,names.map(n=>"W20ScalarT240.ColumnNormalization."+n)));
  check("controls.inert",ci.ready===false&&ci.source_stage_commit==="0".repeat(40)&&ci.source_stage_tree==="0".repeat(40)&&ci.fixture_review===null&&ci.fixture_comparison===null&&ci.template_review===null);
  check("controls.provenance_not_acceptance",ci.source_checkpoint_role==="BASE_ONLY_PROVENANCE_NOT_NATIVE_ACCEPTANCE");
  check("controls.no_adoption",ci.scope.canonical_acceptance===false&&ci.scope.ledger_adoption===false&&ci.scope.old_source_compiles===0&&ci.scope.old_proof_replays===0);
  check("controls.raw_identity_required",ci.qualification.includes("mandatory exact raw identity checks")&&ci.import_layout_verification.retained_read_only_original_links===2&&ci.import_layout_verification.new_output_links===1&&ci.import_layout_verification.old_objects_in_new_output_library===0);
  check("controls.limits_unchanged",same(ci.limits,bi.limits)&&ci.limits.fixture_wall_seconds===120&&ci.limits.fixture_address_space_bytes===2147483648&&ci.limits.per_subject_wall_seconds===1200&&ci.limits.per_subject_address_space_bytes===6442450944&&ci.limits.per_subject_threads===1);
  check("workflow.inputs_hash",w.includes(ci.controller.sha256)===false&&w.includes(S.inputs_template.pin.sha256));
  check("workflow.only_branch",w.includes("branches: [ci/494839-column-normalization-source-verification]")||w.includes("- ci/494839-column-normalization-source-verification"));
  check("workflow.ready_attempt",w.includes('cfg["ready"] is not True or os.environ["GITHUB_RUN_ATTEMPT"] != "1"'));
  check("workflow.ast_before_fixture",w.indexOf("ast.parse(data.decode")>=0&&w.indexOf("ast.parse(data.decode")<w.indexOf("timeout --signal=TERM --kill-after=5s 120s"));
  check("workflow.two_ast_sources",w.includes('for filename in ("controller.py", "tests.py")')&&w.includes('"controller_invocations": 0, "lean_invocations": 0'));
  check("workflow.fixed35_gate",w.includes('cfg["required_synthetic_tests"] != 35')&&w.includes('fixture_rc=$?'));
  check("workflow.success_gate",!w.slice(w.indexOf("- name: Restore2 exact original"),w.indexOf("- name: Preserve all receipts")).includes("if:"));
  check("workflow.read_permission",w.includes("contents: read")&&w.includes("persist-credentials: false"));
  check("workflow.no_cancel",w.includes("cancel-in-progress: false"));
  check("workflow.pinned_actions",w.includes(ci.actions.checkout)&&w.includes(ci.actions.upload_artifact));
  check("workflow.always_artifact",w.includes("if: always()")&&w.includes("retention-days: 90")&&w.includes("compression-level: 0")&&w.includes("overwrite: false"));
  check("workflow.controller_tee_retained",w.includes('controller_rc=')&&w.includes('tee_rc=')&&w.includes('PROCESS.json')&&w.includes('python3 -u'));
  const test=n=>api.own.find(x=>x.name.startsWith("test_"+String(n).padStart(2,"0")+"_")).full;
  const has=(id,s,tokens)=>tokens.forEach((t,i)=>check(id+"."+i,s.includes(t),{token:t}));
  has("case09.exact_gate",test(9),['original_loop.body[:4]','["row", "module", "prerequisites"]','ast.Continue','for fails in (False, True)','retained.assert_not_called()','self.assertEqual(executed, [column])']);
  has("case10.actual_manifest",test(10),['C.validate_scope(manifest)','len(C.validate_scope(manifest)), 2','len(manifest["subjects"]), 1','len(manifest["imports"]), 3','14','NOT_INVOKED']);
  has("case18.retained_regressions",test(18),['compile(isolated','("chmod", PermissionError','("keyboard", KeyboardInterrupt','("system", SystemExit','("signal", RuntimeError','destination.unlink.assert_called_once_with()','OFFICIAL_COMPILE_AND_PRINTED_AXIOMS_PASS','OFFICIAL_AXIOM_OUTPUT_REJECTED']);
  has("case21.exact14",test(21),names);
  has("case32.layout",test(32),['C.prepare_shared_import_root','C.SELECTED_OFFICIAL_MODULES','self.data','restored, selected','p.relative_to(new)']);
  has("case34.auth_history",test(34),['OFFICIAL_AUTHENTICATION_BASIS.json','C.verify_bytes','C.authenticate_reused_official','C.authenticate_current_official','C.select_official_originals','EMPTY_SELECTED_OFFICIAL_ORIGINAL_SET_AUTHENTICATED','installed_extra','installed_duplicate','receipt_schema','receipt_status','receipt_count','receipt_duplicate','receipt_unknown_module','receipt_compile','receipt_replay','receipt_canonical','receipt_ledger']);
  has("case35.retention",test(35),['P196_COLUMN_NORMALIZATION','EXACT_RETAINED_TEXT_LOG_COPY_COMPLETE','COMPLETE_FILE_RETAINED_IN_ARTIFACT_ONLY','Path, "read_bytes"','262144','2*1024*1024','symlink','self.root, 2*1024*1024']);
  check("fixture.no_native_network_calls",!/\b(?:C\.main|C\.restore|C\.api_json|C\.download|C\.install_toolchain)\s*\(/.test(src));
  check("fixture.network_negative_only",src.includes('mock.patch.object(C, "api_json", side_effect=AssertionError("network must not be reached"))'));
  check("fixture.synthetic_process_retained",test(17).includes("os.sys.executable")&&test(18).includes("os.sys.executable")&&test(19).includes("os.sys.executable")&&test(20).includes("os.sys.executable"));
  check("fixture.main_nonzero_on_failure",src.includes("return 0 if result.wasSuccessful() and result.testsRun == EXPECTED_TESTS and not result.skipped else 1"));
  check("fixture.raw_fixture_only",src.includes('self.data = b"synthetic original object')&&src.includes('tempfile.TemporaryDirectory'));
  return {schema:"p196-column-normalization-fixture-template-parser-independent-comparison-v1",subject_status:"SOURCE_ONLY_NOT_INVOKED",checks,passed:checks.filter(x=>x.pass).length,failed:checks.filter(x=>!x.pass).length,failures:checks.filter(x=>!x.pass),inverse_maps:inverseMaps,case_ids:cases.map(x=>Number(x.name.slice(5,7))),changed_cases:changed,unchanged_cases:unchanged,api_records:apiRecords,protocols:currentProtocols,inputs:Object.fromEntries(Object.entries(S).filter(([,v])=>v?.pin).map(([k,v])=>[k,v.pin])),core_review_reused:S.CORE_REVIEW.pin,invocations:{Python:0,AST:0,fixture:0,controller:0,parser:0,native:0,original_endpoint:0}};
}
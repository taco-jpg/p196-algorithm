function compareLatePrefixSources(H, R) {
  const checks=[], stable=x=>Array.isArray(x)?"["+x.map(stable).join(",")+"]":x&&typeof x==="object"?"{"+Object.keys(x).sort().map(k=>JSON.stringify(k)+":"+stable(x[k])).join(",")+"}":JSON.stringify(x);
  const same=(a,b)=>stable(a)===stable(b), check=(name,pass)=>{checks.push({name,pass});if(!pass)throw Error(name);};
  function blocks(raw, fixture) { const re=fixture?/^(?:    def|def) ([A-Za-z_][A-Za-z0-9_]*)\(/gm:/^(?:def|class) ([A-Za-z_][A-Za-z0-9_]*)[(:]/gm; const hits=[...raw.matchAll(re)];return hits.map((x,i)=>({name:x[1],text:raw.slice(x.index,i+1<hits.length?hits[i+1].index:raw.length)}));}
  const oldC=blocks(R.old_controller.raw,false),curC=blocks(R.controller.raw,false),oldF=blocks(R.old_fixture.raw,true),curF=blocks(R.fixture.raw,true),oldCM=new Map(oldC.map(x=>[x.name,x])),curCM=new Map(curC.map(x=>[x.name,x])),oldFM=new Map(oldF.map(x=>[x.name,x]));
  check("controller_names",same(oldC.map(x=>x.name),curC.map(x=>x.name)));
  const controllerAPI=curC.map(x=>({name:x.name,before:oldCM.get(x.name).text,after:x.text,unchanged:oldCM.get(x.name).text===x.text}));
  const expectedChanged=["validate_scope","select_official_originals","emit_retained_text","main"];
  for(const x of controllerAPI)check("controller_whole_block:"+x.name,x.unchanged===!expectedChanged.includes(x.name));
  check("fixture_names",same(oldF.map(x=>x.name),curF.map(x=>x.name)));
  const fixtureAPI=curF.map(x=>({name:x.name,before:oldFM.get(x.name).text,after:x.text,unchanged:oldFM.get(x.name).text===x.text}));
  const changedIds=["10","21","34","35"];
  for(const x of fixtureAPI)check("fixture_whole_block:"+x.name,x.unchanged===!changedIds.includes(x.name.match(/^test_(\d\d)_/)?.[1]));
  const tests=curF.filter(x=>/^test_/.test(x.name));check("fixed35",tests.length===35&&same(tests.map(x=>x.name.match(/^test_(\d\d)_/)[1]),Array.from({length:35},(_,i)=>String(i+1).padStart(2,"0"))));
  const called=[...new Set([...R.fixture.raw.matchAll(/\bC\.([A-Za-z_][A-Za-z0-9_]*)\(/g)].map(x=>x[1]))].sort();
  const calledAPI=called.map(name=>{check("called_complete:"+name,curCM.has(name));return {name,source:curCM.get(name).text};});
  for(const [label,record,baseline,current] of [["controller",R.controller_inverse,R.old_controller,R.controller],["fixture",R.fixture_inverse,R.old_fixture,R.fixture]]) {
    let v=baseline.raw;for(const x of record.value.operations){check(label+"_forward_count:"+checks.length,v.split(x.before).length-1===x.count);v=v.split(x.before).join(x.after);}check(label+"_whole_forward",v===current.raw);
    for(const x of [...record.value.operations].reverse()){check(label+"_inverse_count:"+checks.length,v.split(x.after).length-1===x.count);v=v.split(x.after).join(x.before);}check(label+"_whole_inverse",v===baseline.raw);
  }
  const m=R.restoration.value,om=R.old_restoration.value,cfg=R.inputs.value,oldcfg=R.old_inputs.value;
  check("scope",same(m.scope,cfg.scope)&&m.scope.subjects===1&&m.scope.original_dependencies===24&&m.scope.accepted191_dependencies===23&&m.scope.other_original_dependencies===1&&m.scope.total_modules===25&&m.scope.new_source_axiom_commands===3);
  check("fixed35_metadata",m.required_synthetic_cases===35&&cfg.required_synthetic_tests===35);
  check("inert",cfg.ready===false&&cfg.source_stage_commit===null&&cfg.source_stage_tree===null&&cfg.controller_review===null&&cfg.restoration_review===null);
  check("literal_controller",same(cfg.controller,R.controller.pin));check("literal_fixture",same(cfg.tests,R.fixture.pin));check("literal_restoration",same(cfg.restoration,R.restoration.pin));
  for(const k of ["foundation_bundle","original_objects","prior_official","limits","qualified_forward_original","official_success_authentication_basis","selected_official_modules","external"])check("whole_original_field:"+k,same(m[k],om[k]));
  for(const x of [...om.foundation_bundle.selected,...om.original_objects]){const target=[...m.foundation_bundle.selected,...m.original_objects].find(y=>y.module===x.module);check("complete_original:"+x.module,same(x,target));check("original_imports:"+x.module,same(m.imports[x.module],om.imports[x.module]));}
  const s=m.subjects[0],namespace=R.source.raw.match(/^namespace (\S+)/m)[1],imports=[...R.source.raw.matchAll(/^import ([^\r\n]+)$/gm)].map(x=>x[1]),prints=[...R.source.raw.matchAll(/^#print axioms (\S+)/gm)].map(x=>namespace+"."+x[1]);
  check("source_pin",same(H.pin(R.source.raw),s.source));check("source_imports",same(s.imports,imports));check("source_prints",same(s.axiom_commands,prints)&&prints.length===3);
  check("source_uninvoked",s.status==="NOT_INVOKED"&&s.prior_status==="NOT_INVOKED");check("only_Forward_import",same(imports,["P196.W20ScalarT240.ActualPrefixForward"]));
  const visited=new Set(),active=new Set();function visit(n){if(n==="Std")return;check("known_module:"+n,Object.hasOwn(m.imports,n));if(visited.has(n))return;check("acyclic:"+n,!active.has(n));active.add(n);for(const d of m.imports[n])visit(d);active.delete(n);visited.add(n);}visit(s.module);
  check("exact25",visited.size===25&&Object.keys(m.imports).length===25);check("old24",new Set([...m.foundation_bundle.selected,...m.original_objects].map(x=>x.module)).size===24);
  check("foundation_literal23",R.controller.raw.includes('inventory["selected_object_files"] == 23')&&R.controller.raw.includes('status="EXACT_23_ORIGINALS_RESTORED", selected_objects=23'));
  check("foundation_case_real_AST",R.fixture.raw.includes('node.name == "restore_foundation"')&&R.fixture.raw.includes('node.value.args[1].value == "foundation restoration totals"')&&R.fixture.raw.includes('((23, 321, True)')&&R.fixture.raw.includes('(104, 321, False)')&&R.fixture.raw.includes('(50, 321, False)'));
  check("toolchain_unchanged",same(cfg.toolchain,oldcfg.toolchain));check("limits_unchanged",same(cfg.limits,oldcfg.limits));check("actions_unchanged",same(cfg.actions,oldcfg.actions));
  for(const [label,inv,baseline,current] of [["restoration",R.restoration_inverse,R.old_restoration,R.restoration],["inputs",R.controls_inverse,R.old_inputs,R.inputs]]) {const operations=label==="restoration"?inv.value.operations:inv.value.inputs_operations;let v=JSON.parse(baseline.raw);for(const x of operations){check(label+"_field_before:"+x.field,same(v[x.field],x.before));v[x.field]=x.after;}check(label+"_full_forward",JSON.stringify(v,null,2)+"\n"===current.raw);for(const x of [...operations].reverse()){check(label+"_field_after:"+x.field,same(v[x.field],x.after));v[x.field]=x.before;}check(label+"_full_inverse",JSON.stringify(v,null,2)+"\n"===baseline.raw);}
  let w=R.old_workflow.raw;for(const x of R.controls_inverse.value.workflow_operations){check("workflow_forward:"+checks.length,w.split(x.before).length-1===x.count);w=w.split(x.before).join(x.after);}check("workflow_forward_exact",w===R.workflow.raw);for(const x of [...R.controls_inverse.value.workflow_operations].reverse()){check("workflow_inverse:"+checks.length,w.split(x.after).length-1===x.count);w=w.split(x.after).join(x.before);}check("workflow_inverse_exact",w===R.old_workflow.raw);
  check("workflow_config_hash",R.workflow.raw.includes(cfg.ready===false?R.inputs.pin.sha256:"NEVER_READY"));
  check("AST_before_fixture",R.workflow.raw.indexOf("ast.parse(")<R.workflow.raw.indexOf("timeout --signal=TERM --kill-after=5s 120s"));
  check("fixture_before_subject",R.workflow.raw.indexOf('exit "$fixture_rc"')<R.workflow.raw.indexOf("Restore24 exact original imports"));
  check("parser_inverse",R.parser.raw.replace(R.parser_inverse.value.addition,"")===R.old_parser.raw);
  check("parser_emitter",R.parser.raw.includes('prefix: "P196_LATE_PREFIX_TRANSPORT"')&&R.controller.raw.includes("P196_LATE_PREFIX_TRANSPORT_RETAINED_BEGIN_BASE64=")&&R.controller.raw.includes("P196_LATE_PREFIX_TRANSPORT_SOURCE_RESULT_BASE64="));
  check("current_physical_module",s.module==="P196.W20ScalarT240.LatePrefixTransport");
  check("current_source_peer",R.source_peer.pin.git_blob==="9e82864d5fbdcef8b54bfc905a2c99d7f249995b"&&R.source_peer.raw.includes("1062 static checks")&&same(m.source_reviews,[R.source_peer.pin]));
  check("source_peer_exact_subject",same(R.source_handoff.value.source,s.source));
  check("source_index_exact_subject",same(R.source_index.value.sources,[s]));
  check("source_api_exact",same(m.source_packet.source_api,R.source_api.pin)&&R.source_api.value.counts.own===6&&R.source_api.value.counts.public_axiom_prints===3);
  check("contract_subject_scope",same(R.contract.value.subjects,[s])&&same(R.contract.value.scope,m.scope));
  check("contract_old24",same(R.contract.value.original_modules,R.old_contract.value.original_modules));
  check("contract_qualified_forward",same(R.contract.value.qualified_forward_original,R.old_contract.value.qualified_forward_original));
  check("contract_limits",same(R.contract.value.limits,R.old_contract.value.limits));
  check("controller_checkpoint_literal",R.controller.raw.includes(cfg.source_checkpoint)&&cfg.source_checkpoint==="43f3bbd641c0aaa0b2e7e5c7fe204be60f1f8231");
  check("source_ready_projection",same(R.readiness.value.imports,m.imports)&&same(R.readiness.value.subject,s)&&R.readiness.value.ready===false);
  let contractForward=JSON.parse(R.old_contract.raw);
  for(const op of R.contract_inverse.value.operations){check("contract_before:"+op.field,same(contractForward[op.field],op.before));contractForward[op.field]=op.after;}
  check("contract_whole_forward",JSON.stringify(contractForward,null,2)+"\n"===R.contract.raw);
  for(const op of [...R.contract_inverse.value.operations].reverse()){check("contract_after:"+op.field,same(contractForward[op.field],op.after));contractForward[op.field]=op.before;}
  check("contract_whole_inverse",JSON.stringify(contractForward,null,2)+"\n"===R.old_contract.raw);
  check("complete_head25_history",same(m.history.complete_previous_history,om.history)&&same(m.history.previous_source_packet,om.source_packet)&&same(m.history.previous_qualification,om.qualification));
  check("all_custody_limits_still_pending",m.ready===false&&m.execution.subject_invocations===0&&m.execution.controller_invocations===0&&m.execution.original_object_payload_reads===0);
  return {schema:"p196-late-prefix-transport-author-source-comparison-v1",status:"ALL_STATIC_CHECKS_PASS_HOSTED_EXECUTION_PENDING",checks,count:checks.length,controller_blocks:controllerAPI.length,unchanged_controller_blocks:controllerAPI.filter(x=>x.unchanged).length,fixture_blocks:fixtureAPI.length,unchanged_fixture_blocks:fixtureAPI.filter(x=>x.unchanged).length,called_helpers:calledAPI.length,controllerAPI,fixtureAPI,calledAPI,source_or_controller_or_fixture_or_parser_invocations:0,Python_AST_invocations:0};
}

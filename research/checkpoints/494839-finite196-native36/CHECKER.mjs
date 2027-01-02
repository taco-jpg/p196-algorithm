function checkNative36Packet(d,H){
 const checks=[],findings=[];
 const add=(label,ok,detail)=>{const row={check:label,passed:!!ok};if(detail!==undefined)row.detail=detail;checks.push(row);if(!ok)findings.push(row);};
 const eq=(a,b)=>H.equal(a,b);
 for(const[k,w]of Object.entries(d))if(w&&w.pin&&typeof w.raw==="string"){
  add("whole immutable input "+k,eq(H.textPin(w.raw),w.pin));
  if(w.data!==undefined)add("literal JSON wrapper "+k,eq(JSON.parse(w.raw),w.data));
 }
 const m=d.manifest.data,old=d.prior_manifest35.data,z=d.zero35.data,f=d.failure35.data;
 const authority=Object.fromEntries(Object.keys(d.authority_input_map.data.documents).map(k=>[k,d[k]]));
 authority.authority_checkpoint=d.authority_input_map.data.authority_checkpoint;
 authority.expected_counts=d.authority_input_map.data.expected_counts;
 const F=Function(d.authority_validator.raw+"\n"+d.corrected_authority_block_builder.raw+"\n"+d.control_builder.raw+";return{validateNative34Authority,buildNative35AuthorityBlock,deriveNative36Controls};")();
 const verified=F.validateNative34Authority(authority,H);
 add("297 exact actual34 authority checks reproduced",verified.comparisons===297&&verified.findings.length===0&&eq(verified,d.authority_checks.data));
 for(const row of verified.checks)add("retained-authority: "+row.name,row.pass===true);
 const emitted=F.buildNative35AuthorityBlock(authority,H);
 add("complete corrected authority builder output exact",emitted===d.corrected_authority_block.raw);
 const C={prior_manifest35:d.prior_manifest35,prior_controller35:d.prior_controller35,prior_workflow35:d.prior_workflow35,prior_publisher35:d.prior_publisher35,
 failed_authority_block:d.authority_block,corrected_authority_block:d.corrected_authority_block,
 zero35:d.zero35,failure35:d.failure35,zero35_readback:d.zero35_readback,zero35_checkpoint:d.zero35_checkpoint,
 actual195:d.actual195,current1130:d.current1130,adoption34:d.native34_adoption,ratification34:d.native34_ratification};
 const out=F.deriveNative36Controls(C,H);
 for(const [key,value]of [["manifest",out.manifest_raw],["controller",out.controller.source],["workflow",out.workflow.source],["publisher",out.publisher.source],["zero_entry_block",out.zero_entry_block]])add("complete deterministic fresh36 "+key,value===d[key].raw);
 for(const [key,value]of [["controller_inverse",out.controller.inverse],["workflow_inverse",out.workflow.inverse],["publisher_inverse",out.publisher.inverse]])add("complete deterministic inverse "+key,eq(value,d[key].data));
 const inverse=(key,x,before,after)=>{
  add(key+" complete before identity",eq(x.before,H.textPin(before))&&x.before_utf8===before);
  add(key+" complete after identity",eq(x.after,H.textPin(after))&&x.after_utf8===after);
  let forward=before;
  for(const [i,e]of x.ordered_edits.entries()){add(key+" exact forward region "+i,forward.slice(e.at_utf16,e.at_utf16+e.before.length)===e.before);forward=forward.slice(0,e.at_utf16)+e.after+forward.slice(e.at_utf16+e.before.length);}
  add(key+" whole forward exact",forward===after);
  let reverse=after;
  for(const [i,e]of [...x.ordered_edits].reverse().entries()){add(key+" exact inverse region "+i,reverse.slice(e.at_utf16,e.at_utf16+e.after.length)===e.after);reverse=reverse.slice(0,e.at_utf16)+e.before+reverse.slice(e.at_utf16+e.after.length);}
  add(key+" whole inverse exact",reverse===before);
 };
 inverse("controller",d.controller_inverse.data,d.prior_controller35.raw,d.controller.raw);
 inverse("workflow",d.workflow_inverse.data,d.prior_workflow35.raw,d.workflow.raw);
 inverse("publisher",d.publisher_inverse.data,d.prior_publisher35.raw,d.publisher.raw);
 const q=d.quote_repair_inverse.data;
 inverse("primitive renderer",q.renderer,d.authority_block_builder35.raw,d.corrected_authority_block_builder.raw);
 inverse("primitive authority block",q.authority_block,d.authority_block.raw,d.corrected_authority_block.raw);
 inverse("three-site-only old35 controller",q.controller_repair_subject,d.prior_controller35.raw,d.three_site_controller.raw);
 add("exact one renderer and three emitted/controller edits",q.renderer.ordered_edits.length===1&&q.authority_block.ordered_edits.length===3&&q.controller_repair_subject.ordered_edits.length===3);
 add("all non-string generated authority text literal",q.authority_block.ordered_edits.map(x=>x.label).join("|")==="original196|unrestricted_all_N_DFA|closed_routes");
 for(const x of q.primitive_values_unchanged)add("actual ratification primitive unchanged "+x.field,x.value===d.native34_ratification.data[x.field]);
 add("historical JavaScript checks honestly distinct from Python parser",q.historical_JS_static.Python_parser_executed===false&&eq(q.historical_JS_static.checks,d.prior_static_checks35.pin));
 const oldCounts={copied_providers:195,copied_object_bytes:105690600,new_sources:9,source_bytes:173535,drivers:9,driver_bytes:17402,public_types:28,ordered_audits:28};
 add("exact unchanged cohort counts",eq(m.counts,oldCounts)&&eq(m.counts,old.counts));
 add("all nine full frozen targets literal",eq(m.build_order,old.build_order));
 add("all complete type/audit driver projections literal",eq(m.public_type_audits_by_module,old.public_type_audits_by_module));
 add("same complete current1130 exclusion ledger",eq(m.current_consumption,old.current_consumption)&&eq(m.current_consumption.excluded_source_ids,d.current1130.data.excluded_source_ids));
 const allowedChanged=new Set(["schema","checkpoint_root","workflow_path","activation_path","baseline","qualification","native35_zero_entry_history","controller_syntax_preflight"]);
 for(const k of Object.keys(old))if(!allowedChanged.has(k))add("literal prior manifest field "+k,eq(old[k],m[k]));
 for(const[k,v]of Object.entries(old.baseline))add("literal prior authority/history baseline "+k,eq(v,m.baseline[k]));
 add("exact seven additive baseline fields",Object.keys(m.baseline).filter(k=>!(k in old.baseline)).sort().join("|")===["native35_zero_entry_closure","native35_zero_entry_failure","native35_zero_entry_checkpoint_readback","native35_original_controller","native35_original_manifest","native35_original_workflow","native35_zero_entry_checkpoint"].sort().join("|"));
 add("no invented Native35 adoption or observation",!("native35_adoption" in m.baseline)&&!("native35_observation" in m.baseline)&&m.native35_zero_entry_history.new_adoption_created===false&&m.native35_zero_entry_history.normal_observer_invoked===false);
 add("complete original35 closure preserved",eq(m.native35_zero_entry_history.history,z)&&eq(m.native35_zero_entry_history.closure,d.zero35.pin));
 add("original35 exact source/driver and unconsumed projection",eq(z.source_dispositions,old.build_order.map(t=>({index:t.index,module:t.module,source:t.source,driver:t.public_type_audit.source,status:"NO_SOURCE_ENTRY_CONTROLLER_PARSE_FAILURE",consumed:false}))));
 for(const [i,t]of m.build_order.entries()){
  add("target index "+i,t.index===i);
  add("literal source "+i,eq(t.source,old.build_order[i].source));
  add("literal driver "+i,eq(t.public_type_audit.source,old.build_order[i].public_type_audit.source));
  add("literal API/peer "+i,eq(t.api,old.build_order[i].api)&&eq(t.peer,old.build_order[i].peer));
  add("literal ordered imports "+i,eq(t.imports,old.build_order[i].imports));
  add("literal complete types and ordered audits "+i,eq(t.public_type_audit,old.build_order[i].public_type_audit)&&eq(t.audits,old.build_order[i].audits));
  add("genuinely unconsumed source "+i,!d.current1130.data.excluded_source_ids.includes(t.source.git_blob)&&z.source_dispositions[i].consumed===false);
 }
 add("unchanged exact195 provider bytes/count",d.actual195.data.providers.length===195&&d.actual195.data.providers.reduce((n,p)=>n+p.object.bytes,0)===105690600);
 add("all first192 rows remain literal",eq(d.actual195.data.providers.slice(0,192),d.actual192.data.providers));
 add("outer current binary custody prior192/native34 exact",eq(d.actual195.data.binary_full_readback,{prior192:d.actual192.data.binary_full_readback,native34:d.native34_adoption.data.binary_full_readback}));
 const h32=d.native34_adoption.data.prior_native32_observer_history;
 add("Native32 observer outcomes and zero33 remain exact",eq(h32.first_invalid,d.native32_adoption.data.current_native32_observer_first_invalid)&&eq(h32.source,d.native32_adoption.data.observer)&&eq(h32.valid_result,d.native32_adoption.data.observer_result)&&eq(h32.valid_receipt,d.native32_adoption.data.actual_observer_receipt)&&eq(d.native34_adoption.data.prior_native32_observer_execution,d.native32_adoption.data.observer_execution)&&eq(old.native33_zero_entry_history,m.native33_zero_entry_history));
 const defs=s=>{const a=[...s.matchAll(/^def (\w+)\(/gm)],o={};for(let i=0;i<a.length;i++)o[a[i][1]]=s.slice(a[i].index,i+1<a.length?a[i+1].index:s.length);return o;};
 const before=defs(d.prior_controller35.raw),after=defs(d.controller.raw);
 add("same complete Python function inventory",eq(Object.keys(before),Object.keys(after)));
 const ren=s=>s.replace(/native36(?!\d)/g,"native35").replace(/NATIVE36(?!\d)/g,"NATIVE35");
 const functionComparisons=[];
 for(const name of Object.keys(before)){
  let actual=after[name];
  if(name==="validate_inputs")actual=actual.replace(d.zero_entry_block.raw+"\n","").replace(d.corrected_authority_block.raw,d.authority_block.raw);
  const permitted=ren(actual)===before[name];
  functionComparisons.push({name,before:H.textPin(before[name]),after:H.textPin(after[name]),literal:before[name]===after[name],exact_after_only_named_route_or_authority_edits:permitted});
  add("complete function preservation "+name,permitted);
 }
 for(const name of ["invoke_original_guard","import_type_audit","install_fresh_object","install_runtime","audits","imports_of","request","download","get_blob","publish_blob"])add("literal source/type/object/runtime/axiom gate "+name,before[name]===after[name]);
 add("write_api changes only the current route User-Agent",after.write_api.replace("p196-finite196-native36-evidence","p196-finite196-native35-evidence")===before.write_api);
 const rt=s=>s.split("\n").filter(x=>x.includes('OUT.parent/("native'));
 add("literal numeric native311 runtime protocol",eq(rt(d.prior_controller35.raw),rt(d.controller.raw))&&rt(d.controller.raw).length===2&&rt(d.controller.raw).every(x=>x.includes("native311-runtime-")));
 add("canonical uppercase publication paths",d.publisher.raw.includes('root+"/CONTROLLER.py"')&&d.publisher.raw.includes('root+"/MANIFEST.json"'));
 add("literal publisher apart from fresh namespace",d.publisher.raw.replaceAll("Native36","Native35").replaceAll("native36","native35").replaceAll("NATIVE36","NATIVE35")===d.prior_publisher35.raw);
 add("literal limits and runtime object",eq(m.limits,old.limits)&&eq(m.runtime,old.runtime));
 add("real syntax-only workflow gate after identity and before module execution",d.workflow.raw.indexOf("assert actual==pin")<d.workflow.raw.indexOf("parsed=ast.parse(")&&d.workflow.raw.indexOf("compile(parsed,")<d.workflow.raw.indexOf(".write_bytes(raw)")&&d.workflow.raw.indexOf(".write_bytes(raw)")<d.workflow.raw.indexOf('run: python3 "$RUNNER_TEMP/'));
 const pr=d.python_result.data,pe=d.python_envelope.data,rr=d.python_receipt.data,ent=d.python_entry.data;
 add("actual CPython complete pass",pr.schema==="P196_NATIVE36_CPYTHON_SYNTAX_ONLY_RESULT_V1"&&pr.status==="COMPLETE_SYNTAX_ONLY_PASS"&&pr.python.implementation==="CPython"&&pr.comparisons===38&&eq(pr.findings,[]));
 for(const row of pr.checks)add("actual-Python: "+row.check,row.passed===true);
 add("actual Python exact frozen input",eq(pr.input,d.python_input.pin)&&eq(pr.subjects,d.python_input.data.documents));
 const subjectPins={failed_controller:d.prior_controller35.pin,repaired_controller:d.three_site_controller.pin,final_controller:d.controller.pin,failed_authority_block:d.authority_block.pin,corrected_authority_block:d.corrected_authority_block.pin,zero_entry_block:d.zero_entry_block.pin,workflow:d.workflow.pin};
 add("actual Python exact seven frozen subjects",eq(pr.subjects,subjectPins));
 add("actual Python full original result envelope",pe.schema==="P196_ROOT_NATIVE36_SYNTAX_ORIGINAL_ENVELOPE_V1"&&pe.exit_code===0&&eq(pe.result,pr)&&eq(pe.checker,d.python_checker.pin)&&eq(pe.input,d.python_input.pin));
 add("actual Python receipt joins full entry/result/envelope",rr.schema==="P196_ROOT_NATIVE36_SYNTAX_RECEIPT_V1"&&eq(rr.entry,d.python_entry.pin)&&eq(rr.result,d.python_result.pin)&&eq(rr.envelope,d.python_envelope.pin)&&eq(rr.origin,ent.origin));
 add("exact single completed actual syntax job and log",rr.actual_checker_invocations===1&&rr.complete_results===1&&rr.original_log_requests===1&&ent.prior_requests===0&&eq(ent.checker,d.python_checker.pin)&&eq(ent.input,d.python_input.pin));
 add("no actual controller/Lean/source/type executions by syntax job",rr.subject_module_executions===0&&rr.Lean_invocations===0&&pr.execution.subject_module_executions===0&&pr.execution.Lean_invocations===0&&pr.execution.source_or_type_compiler_invocations===0);
 const ap=d.authority_repair_peer.data;
 add("distinct exact syntax-renderer authority repair peer",ap.status==="CLOSED_NARROW_STATIC_AUTHORITY_STRING_REPAIR_REVIEW"&&ap.comparisons===100&&eq(ap.findings,[])&&eq(ap.subject,{builder:d.corrected_authority_block_builder.pin,emitted_block:d.corrected_authority_block.pin,caller_controller:d.controller.pin}));
 add("distinct peer checks retained exactly",d.authority_repair_peer_checks.data.comparisons===100&&eq(d.authority_repair_peer_checks.data.findings,[]));
 add("retained original35 JS checks not promoted to parser evidence",d.prior_static_checks35.data.status==="CLOSED_PREPARATION_ONLY"&&d.prior_static_checks35.data.comparisons===3420&&eq(d.prior_static_checks35.data.findings,[]));
 add("zero35 physical closure remains separately pinned",d.zero35_readback.data.commit===d.zero35_checkpoint&&d.zero35_readback.data.paths===24&&d.zero35_readback.data.mismatches===0);
 return{schema:"P196_NATIVE36_CONTROL_STATIC_CHECKS_V1",status:findings.length?"FINDINGS":"CLOSED_PREPARATION_WITH_ACTUAL_PYTHON_SYNTAX_PASS",subject:{controller:d.controller.pin,manifest:d.manifest.pin,workflow:d.workflow.pin,publisher:d.publisher.pin},
 counts:m.counts,comparisons:checks.length,checks,findings,function_comparisons:functionComparisons,
 retained_prior_static:{checker:d.prior_static_checker35.pin,checks:d.prior_static_checks35.pin,input_map:d.prior_static_input_map35.pin,comparisons:3420,rerun_in_this_checker:false,not_Python_parser_evidence:true},
 authority:{validator:d.authority_validator.pin,checks:d.authority_checks.pin,comparisons:verified.comparisons,distinct_repair_peer:d.authority_repair_peer.pin},
 actual_Python_syntax:{checker:d.python_checker.pin,input:d.python_input.pin,result:d.python_result.pin,envelope:d.python_envelope.pin,receipt:d.python_receipt.pin,comparisons:38,subject_module_executions:0},
 zero35:{closure:d.zero35.pin,failure:d.failure35.pin,checkpoint:d.zero35_checkpoint,readback:d.zero35_readback.pin},
 execution:{native36_publisher_invocations:0,native36_source_or_type_invocations:0,native36_observer_invocations:0,native36_adopter_invocations:0,actual_Python_syntax_checker_invocations_by_Root:1,subject_execution_by_syntax_job:0}};
}

function pyMethod(text,name){const re=new RegExp("^    def "+name+"\\(","m"),m=re.exec(text);if(!m)throw Error("method "+name);const next=/^(?:    def |def |if __name__)/gm;next.lastIndex=m.index+1;const e=next.exec(text);return text.slice(m.index,e?e.index:text.length).trimEnd();}function pyTop(text,name){const re=new RegExp("^(?:def|class) "+name+"(?=\\s|\\(|:)","m"),m=re.exec(text);if(!m)throw Error("block "+name);const next=/^(?:def |class |if __name__)/gm;next.lastIndex=m.index+1;const e=next.exec(text);return text.slice(m.index,e?e.index:text.length).trimEnd();}
function compareCore1Fixture36(input, pin){
 const checks=[];
 function ck(name,pass,detail){checks.push({name,pass:!!pass,...(detail===undefined?{}:{detail})});}
 function eq(a,b){return JSON.stringify(a)===JSON.stringify(b);}
 const {baseline,current,baselineController,controller,api,inverse,build,restoration,originalApi,history,metadata}=input;
 const text=current.text,old=baseline.text;
 ck("fixed36_constant",text.includes("EXPECTED_TESTS = 36"));
 const names=[...text.matchAll(/^    def (test_\d\d_\w+)\(/gm)].map(m=>m[1]);
 ck("exact36_sequential",eq(names.map(n=>Number(n.slice(5,7))),Array.from({length:36},(_,i)=>i+1)));
 const oldNames=[...old.matchAll(/^    def (test_\d\d_\w+)\(/gm)].map(m=>m[1]);
 const adapted=new Set([10,21,32,34,35]);
 let exact=0;
 for(const name of oldNames){
  const number=Number(name.slice(5,7)),currentName=names[number-1];
  const a=pyMethod(old,name),b=pyMethod(text,currentName);
  if(!adapted.has(number)){ck("old_case_exact_"+number,a===b);if(a===b)exact++;}
  else ck("old_case_narrow_adaptation_"+number,a!==b);
 }
 ck("thirty_complete_old_cases_exact",exact===30);
 for(const name of ["setUp","tearDown","make_tar","tar_records","activation","prior_official_metadata","current_official_metadata"])
   ck("helper_exact_"+name,pyMethod(old,name)===pyMethod(text,name));
 ck("report_main_exact",pyTop(old,"main")===pyTop(text,"main"));
 let forward=old;
 for(const [i,op]of inverse.operations.entries()){
  ck("inverse_region_unique_old_"+i,forward.split(op.old).length===2);
  ck("inverse_region_position_"+i,forward.indexOf(op.old)===op.position_before_edit);
  forward=forward.replace(op.old,op.new);
 }
 ck("whole_forward",forward===text);
 let reverse=text;
 for(let i=inverse.operations.length-1;i>=0;i--){
  const op=inverse.operations[i];ck("inverse_region_unique_new_"+i,reverse.split(op.new).length===2);
  reverse=reverse.replace(op.new,op.old);
 }
 ck("whole_inverse",reverse===old);
 ck("exact_seven_regions",inverse.operations.length===7);
 ck("current_pin",eq(pin(text),current.pin));
 ck("baseline_pin",eq(pin(old),baseline.pin));
 ck("api_source_binding",eq(api.fixture,current.pin)&&eq(api.controller,controller.pin));
 for(const row of [...api.own,...api.called]){
  const src=row.kind==="controller_function"?controller.text:text;
  ck(row.name+"_full_interval",src.slice(row.start,row.end)===row.full);
  ck(row.name+"_full_pin",eq(pin(row.full),row.full_pin));
  ck(row.name+"_signature_pin",eq(pin(row.signature),row.signature_pin));
  ck(row.name+"_body_pin",eq(pin(row.body),row.body_pin));
  ck(row.name+"_reconstruction",row.signature+row.separator+row.body===row.full);
 }
 ck("complete44_own",api.own.length===44);
 ck("complete29_called",api.called.length===29);
 for(const row of api.constants){
  ck(row.name+"_constant_interval",controller.text.slice(row.start,row.end)===row.full);
  ck(row.name+"_constant_pin",eq(pin(row.full),row.full_pin));
 }
 ck("complete16_constants",api.constants.length===16);
 const calls=[...new Set([...text.matchAll(/\bC\.([A-Za-z_]\w*)/g)].map(m=>m[1]))];
 const known=new Set([...api.called,...api.constants].map(r=>r.name).concat(["__file__"]));
 for(const name of calls)ck("resolved_C_attribute_"+name,known.has(name));
 const methods=api.own.filter(r=>r.kind==="test"),f6=methods.find(r=>r.name.startsWith("test_06"));
 ck("qualified_forward_coverage_retained",f6.full===pyMethod(old,"test_06_all_seven_envelope_schemas"));
 ck("qualified_forward_function_exact",pyTop(baselineController.text,"authenticate_qualified_forward")===pyTop(controller.text,"authenticate_qualified_forward"));
 const changed=[];
 for(const row of api.called){
  if(new RegExp("^(?:def|class) "+row.name+"(?=\\s|\\(|:)","m").test(baselineController.text)){
   if(pyTop(baselineController.text,row.name)!==row.full)changed.push(row.name);
  }
 }
 ck("only_three_old_called_function_deltas",eq(changed.sort(),["emit_retained_text","select_official_originals","validate_scope"]));
 function auditBlock(src){
  const lines=src.split("\n"),i=lines.findIndex(s=>/=\s*audit_axioms\(/.test(s));
  return lines.slice(i-1,i+13).join("\n");
 }
 ck("exact_audit_chmod_interrupt_block",auditBlock(baselineController.text)===auditBlock(controller.text));
 ck("scope1_55_50_5_56_3",eq(
   ["subjects","original_dependencies","accepted191_dependencies","other_original_dependencies","total_modules","new_source_axiom_commands"].map(k=>restoration.scope[k]),
   [1,55,50,5,56,3]));
 ck("required36",restoration.required_synthetic_cases===36);
 ck("no_current_unknown",!Object.hasOwn(restoration,"prior_native103_unknown")&&restoration.subjects.every(r=>r.prior_status==="NOT_INVOKED"));
 ck("historical_official_selector_empty",eq(restoration.selected_official_modules,[]));
 ck("current_std2_selector_empty",eq(restoration.selected_std2_modules,[]));
 ck("two_recent_modules",originalApi.selected_modules.length===2&&eq(restoration.selected_recent_modules,originalApi.selected_modules));
 const oldResult=metadata["RECENT_NATIVE33_RESULT.json"],oldRest=metadata["RECENT_NATIVE33_RESTORATION.json"];
 ck("whole33_original_subjects",oldResult.subjects.length===33&&oldRest.subjects.length===33);
 ck("complete14_6_13_partition",eq(
  ["OFFICIAL_COMPILE_AND_PRINTED_AXIOMS_PASS","OFFICIAL_COMPILE_FAILED","BLOCKED_BY_FAILED_SUBJECT"].map(s=>oldResult.subjects.filter(r=>r.status===s).length),
  [14,6,13]));
 ck("complete20_original_processes",oldResult.native_invocations===20&&oldResult.started_without_final_process_record.length===0);
 const allPrior=[...oldRest.original_objects,...oldRest.foundation_bundle.selected],priorMap=new Map(allPrior.map(r=>[r.module,r]));
 const allCurrent=[...restoration.original_objects,...restoration.foundation_bundle.selected],priorSelected=allCurrent.filter(r=>!originalApi.selected_modules.includes(r.module));
 ck("full153_history",allPrior.length===153&&priorMap.size===153);
 ck("current55_unique",allCurrent.length===55&&new Set(allCurrent.map(r=>r.module)).size===55);
 ck("current53_prior",priorSelected.length===53);
 for(const row of priorSelected)ck("whole_prior_row_"+row.module,eq(row,priorMap.get(row.module)));
 for(const row of originalApi.original_objects){
  const original=oldResult.subjects.find(r=>r.module===row.module);
  ck("selected_success_"+row.module,original?.status==="OFFICIAL_COMPILE_AND_PRINTED_AXIOMS_PASS");
  ck("selected_exact_current_"+row.module,eq(row,restoration.original_objects.find(r=>r.module===row.module)));
 }
 ck("one_selected_axiom_subject_exists",originalApi.original_objects.some(r=>r.printed_axioms.length>0));
 ck("ten_metadata_files",Object.keys(originalApi.metadata_bindings).length===10&&Object.keys(metadata).length===10);
 for(const name of Object.keys(originalApi.metadata_bindings)){
  ck("staged_alias_"+name,restoration.stage_needs.required_aliases.includes(name));
 }
 ck("history_alias",restoration.stage_needs.required_aliases.includes("SUBJECT_HISTORY.json"));
 ck("history_whole_copy",eq(restoration.subject_history,history));
 ck("history_one_first_invocation",eq(history.counts,{current_source_first_invocations:1,observed_failure_repair_invocations:0,qualification_gap_reverifications:0,accepted_original_recompiles:0}));
 ck("history_disjoint_prior33",!oldResult.subjects.some(r=>restoration.subjects.some(s=>s.module===r.module)));
 ck("history_uninvoked_and_unclaimed",history.subjects.every(r=>r.prior_status==="NOT_INVOKED"&&r.source_changed===false&&r.original_subject_invocation_observed===false&&r.original_failure_claimed===false&&r.new_source_invoked===false&&r.successful_original_recompile===false));
 const variants=[...build.new_case36.matchAll(/(?:^|\n)            (changes|wrapper_changes|history_changes) = \(([\s\S]*?)\)\n/g)].map(m=>({name:m[1],values:[...m[2].matchAll(/"([^"]+)"/g)].map(x=>x[1])}));
 for(const v of variants)ck("unique_variant_labels_"+v.name,v.values.length===new Set(v.values).size);
 ck("variant_counts",eq(Object.fromEntries(variants.map(v=>[v.name,v.values.length])),{wrapper_changes:11,history_changes:30,changes:95}));
 const oldLabels=[...build.old_case38.match(/            changes = \(([\s\S]*?)\)\n/)[1].matchAll(/"([^"]+)"/g)].map(x=>x[1]).map(x=>({earlier_batch:"extra_current_original",earlier_row:"selected_prior_changed"}[x]||x));
 ck("all95_historical_variants_preserved",eq(oldLabels,variants.find(v=>v.name==="changes").values));
 for(const mocked of ["git_blob","api_json","bounded_gzip","decode_object","copy_original","read_foundation_tar","run_process"])
  ck("new_case_no_original_action_mock_"+mocked,build.new_case36.includes('mock.patch.object(C, "'+mocked+'", side_effect=AssertionError('));
 ck("overlap_direct_and_wrapper_negative",build.new_case36.includes('with mock.patch.object(C, "SUBJECTS", C.SUBJECTS + ((C.NATIVE33_SELECTED_MODULES[0], "0"*40),)):')&&build.new_case36.includes('                    C.authenticate_recent_originals(manifest, api, metadata)'));
 ck("protocol_current",text.includes("P196_CODE1_HEAD_CORE_RETAINED_BEGIN_BASE64=")&&text.includes("p196-code1-head-core-retained-text-parts-v1"));
 ck("old_scope_strings_absent",!text.includes("SAVED_PATH_KERNEL")&&!text.includes("SavedPathLiftCertificate")&&!text.includes("saved-path-kernel"));
 ck("fixed_report_and_no_skips",text.includes('parser.add_argument("--report", required=True)')&&text.includes("not result.skipped"));
 return {schema:"p196-core1-fixture36-static-comparison-v1",status:checks.every(r=>r.pass)?"PASS":"FAIL",
 checks,counts:{checks:checks.length,passed:checks.filter(r=>r.pass).length,failed:checks.filter(r=>!r.pass).length},
 fixed_cases:36,old_cases:35,unchanged_old_case_bodies:30,adapted_old_case_bodies:5,
 own_declarations:api.own.length,called_controller_functions:api.called.length,controller_constants:api.constants.length,
 native33_negative_variants:95,current_wrapper_negative_variants:11,first_history_negative_variants:30,overlap_negatives:2,
 qualification:"Static complete-source/API/metadata comparison only. No Python AST, fixture, controller, process, payload, network-original, or Lean invocation.",
 fixture:current.pin,controller:controller.pin,metadata_scope:[1,55,50,5,56,3,36]};
}

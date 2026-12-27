function buildPrefixNineNativeActualControlsSource(input,U){
"use strict";
const require=(v,m)=>{if(!v)throw Error("Prefix-nine actual source construction: "+m);};
const norm=r=>({bytes:r.bytes,computed_git_blob:r.computed_git_blob||r.git_blob,sha256:r.sha256});
const rec=body=>U.rawIdentity(U.utf8Encode(body,33554432));
const recordText=(body)=>({record:rec(body),body});
for(const [name,w]of Object.entries(input.inputs)){require(w&&typeof w.body==="string",name+" body");U.assertIdentity(rec(w.body),norm(w.record),name);}
const s=JSON.parse(input.inputs.scope.body),oldT=JSON.parse(input.inputs.donor_template.body);
require(s.targets.length===10&&s.counts.new_full_endpoints===27&&s.counts.explicit_arguments===175&&s.counts.native_stages===30,"frozen10/27/175/30 scope");
let body=input.inputs.donor_verifier.body;
const stages=[];
function edit(before,after,label,expected=1){
 let count=0,pos=0;
 while(true){
   const at=body.indexOf(before,pos);if(at<0)break;
   const old=body,oldRecord=rec(old);
   body=old.slice(0,at)+after+old.slice(at+before.length);
   stages.push({label:label+" "+String(count+1),offset_utf16:at,removed:before,inserted:after,input_record:oldRecord,output_record:rec(body)});
   count++;pos=at+after.length;
 }
 require(count===expected,label+" occurrence count "+count+" != "+expected);
}
function block(start,end,replacement,label){const p=body.indexOf(start),q=body.indexOf(end,p+start.length);require(p>=0&&q>p,label+" boundaries");edit(body.slice(p,q),replacement,label);}
edit("function verifyCriticalAncestry3Actual(input, U) {","function verifyPrefixNineCompleteClosureActual(input, U) {","entry");
edit('"p196-critical-ancestry3-actual-input-v1"','"p196-prefix-nine-complete-closure-actual-input-v1"',"input schema");
edit('{bytes:41703,git_blob:"e0a1225ace0de40d1951a16058f9a1fc9fba61eb",sha256:"c266626d0e426d63751b72437c4c2642cbf7bc2ea875284013513fdf158fb613"}',JSON.stringify(norm(input.inputs.scope.record)),"exact scope pin");
const expectedModules=s.targets.map(r=>r.module),expectedArities=s.targets.map(r=>r.full_statements.map(f=>f.explicit_arguments)),expectedImports=s.targets.map(r=>r.imports),roles=s.targets.map(r=>r.closure_role);
const scopeBlock=[
'  const targets=scope.targets,f=scope.foundation,fa=scope.foundation_authority;',
'  const MODULES=10,STAGES=30,ENDPOINTS=27,ARGUMENTS=175,RAW_COUNT=193;',
'  require(scope.schema==="p196-prefix-nine-complete-closure-strict-foundation-spec-v1"&&targets.length===MODULES&&scope.counts.fresh_modules===MODULES&&scope.counts.new_full_endpoints===ENDPOINTS&&scope.counts.explicit_arguments===ARGUMENTS&&scope.counts.native_stages===STAGES,"Exact ten-module twenty-seven-endpoint175 prefix-nine closure");',
'  same(targets.map(r=>r.full_statements.map(x=>x.explicit_arguments)),'+JSON.stringify(expectedArities)+',"All twenty-seven complete callers and explicit argument orders");',
'  same(targets.map(r=>r.module),'+JSON.stringify(expectedModules)+',"Exact five-context then five-target topological order");',
'  same(targets.map(r=>r.imports),'+JSON.stringify(expectedImports)+',"Exact literal direct imports including runtime Std");',
'  same(targets.map(r=>r.closure_role),'+JSON.stringify(roles)+',"Five source-existing context modules and five target sources remain distinct");',
'  same(scope.dependency_closure.new_context_modules,targets.slice(0,5).map(r=>r.module),"Exactly five fresh context modules");',
'  same(scope.dependency_closure.new_target_modules,targets.slice(5).map(r=>r.module),"Exactly five fresh targets");',
'  require(scope.counts.fresh_context_modules===5&&scope.counts.fresh_context_endpoints===17&&scope.counts.fresh_context_arguments===106&&scope.counts.fresh_target_modules===5&&scope.counts.fresh_target_endpoints===10&&scope.counts.fresh_target_arguments===69&&scope.counts.semantic_modules_including_foundation===11,"Exact5/17/106 plus5/10/69 semantic closure");',
'  require(scope.counts.retained_parent_objects===1&&scope.counts.retained_parent_context_files===2&&scope.counts.initial_context_objects===1&&scope.counts.initial_context_files===22&&scope.counts.final_context_objects===11&&scope.counts.final_context_files===32,"Exact1/2 then1/22 then11/32 strict context");',
'  same(scope.infrastructure,[],"No new infrastructure module");',
'  same(Object.keys(scope.foundation_context).sort(),[f.context_source,f.context_object].sort(),"Exactly the accepted Foundation source/object pair");',
'  require(f.module==="P196.Foundations.LychrelDigitSums"&&f.context_source==="P196/Foundations/LychrelDigitSums.lean"&&f.context_object==="P196/Foundations/LychrelDigitSums.olean","Literal sole accepted module paths");',
'  require(pin(f.source).computed_git_blob==="8a865176625283648a8a20dd2411ed77670eb0a2"&&pin(f.object).computed_git_blob==="63f80c5d3211e3835241337b7622593246519fb3","Literal accepted R95 Foundation pair");',
'  const availableProjectImports=new Set([f.module]);',
'  for(const[ti,row]of targets.entries()){',
'    const fixed=scope.fixed_input_files.find(x=>x.path===row.source.path);',
'    require(fixed,"Missing fixed selected source");pinned(fixed,row.source,"Fixed/selected source identity");',
'    require(row.module!==f.module,"Accepted Foundation cannot be a fresh target");',
'    for(const dep of row.imports)require(dep==="Std"||availableProjectImports.has(dep),"Missing earlier project dependency "+dep);',
'    availableProjectImports.add(row.module);',
'    same(row.source_axiom_endpoints,row.endpoints,"Every source endpoint is queried");',
'    same(row.audit_axiom_endpoints,row.endpoints,"Every imported audit endpoint is queried");',
'    require(row.audit_examples===row.endpoints.length&&row.supplemental_explicit_arguments===0&&row.supplemental_statements.length===0,"Exact complete primary calls without supplemental examples");',
'    require(row.prior_native_attempts===0&&row.source_native_acceptance===null,"No invented native acceptance for any existing source");',
'  }',
''].join("\n");
block('  const targets=scope.targets,f=scope.foundation,fa=scope.foundation_authority;','  const authored=(w,expected,label)=>{',scopeBlock,"complete prefix-nine scope");
edit('{bytes:1255,git_blob:"d21657b1df0faacb9db44839eab82a5d9d1cbaa3",sha256:"34c0ba4ba022d074bfb12982dffc6eee8bcb0e8716f7976124c4f203da2c3a29"}',JSON.stringify(norm(input.inputs.inactive.record)),"inactive binding pin");
edit('{bytes:31712,git_blob:"b9b2bc84d84000076dd5ae0182e6e7ce0e767464",sha256:"ef9b2d2aa17ae34453dc0e8270fea0517b8cbaeadcc391aff16e4638fb1816bc"}',JSON.stringify(norm(input.inputs.controller.record)),"controller pin");
const replacementSchemas=[
 ['p196-critical-ancestry3-run-binding-v1','p196-prefix-nine-complete-closure-run-binding-v1'],
 ['ROOT_BOUND_EXACT_FOUNDATION_COPY_FOR_ANCESTRY3','ROOT_BOUND_EXACT_FOUNDATION_COPY_FOR_PREFIX_NINE_CLOSURE'],
 ['COPY_ONE_FOUNDATION_BUILD_ANCESTRY3','COPY_ONE_FOUNDATION_BUILD_FIVE_CONTEXT_FIVE_TARGETS'],
 ['p196-critical-ancestry3-foundation-copy-v1','p196-prefix-nine-complete-closure-foundation-copy-v1'],
 ['critical-ancestry3-foundation-validation.json','prefix-nine-foundation-validation.json'],
 ['critical-ancestry3-acceptance.json','prefix-nine-complete-closure-acceptance.json'],
 ['p196-critical-ancestry3-attempt-v1','p196-prefix-nine-complete-closure-attempt-v1'],
 ['p196-critical-ancestry3-foundation-validation-v1','p196-prefix-nine-foundation-validation-v1'],
 ['p196-critical-ancestry3-original-data-verification-v1','p196-prefix-nine-complete-closure-original-data-verification-v1'],
 ['p196-critical-ancestry3-scoped-acceptance-v1','p196-prefix-nine-complete-closure-scoped-acceptance-v1'],
 ['FAILED_NO_FULL_ANCESTRY3_ACCEPTANCE','FAILED_NO_FULL_PREFIX_NINE_CLOSURE_ACCEPTANCE'],
 ['ANCESTRY3_THREE_MODULES_SIX_FULL_ENDPOINTS27_ACCEPTED','PREFIX_NINE_TEN_MODULES_TWENTY_SEVEN_FULL_ENDPOINTS175_ACCEPTED'],
 ['MATCHED_CRITICAL_ANCESTRY3_COMPONENT_ORIGINALS_PENDING_ROOT_HOST_ADMISSION','MATCHED_PREFIX_NINE_COMPLETE_CLOSURE_ORIGINALS_PENDING_ROOT_HOST_ADMISSION']
];
for(const [a,b]of replacementSchemas){const n=body.split(a).length-1;require(n>0,"schema occurrence "+a);edit(a,b,"literal protocol "+a,n);}
const handoffBlock=[
'  const handoff=authored(input.fixed_prefix_nine_handoff,scope.source_control.handoff_record,"whole frozen prefix-nine handoff");',
'  const comparison=authored(input.fixed_full_header_comparison,scope.source_control.full_header_comparison,"complete owner full-header comparison");',
'  require(handoff.schema==="p196-nine-column-f-literal-native-handoff-v1"&&handoff.status==="SOURCE_ONLY_UNCOMPILED_CURRENT_EXECUTION_BINDINGS_UNBOUND","Source handoff supplies no native admission");',
'  same(handoff.scope,{target_modules:5,target_full_endpoints:10,target_arguments:69,context_modules:5,context_full_endpoints:17,context_arguments:106,maximum_fresh_modules:10,maximum_full_endpoints:27,maximum_arguments:175,maximum_stages:30,foundation_copy_only:1,semantic_module_closure:11},"Literal selected source cohort");',
'  const handoffRows=[...handoff.preexisting_context,...handoff.modules];',
'  same(handoffRows.map(r=>r.module),targets.map(r=>r.module),"Exact literal source order");',
'  same(handoff.topological_import_order,[f.module,...targets.map(r=>r.module)],"Closed complete import order");',
'  require(comparison.schema==="P196_PREFIX9_NATIVE_COHORT_COMPARISON_V1"&&comparison.status==="SOURCE_ONLY_UNCOMPILED","Literal historical comparison schema");',
'  same(comparison.new_core,handoff.modules[4],"Whole compared core is the exact selected source/audit");',
'  const old15=comparison.old_core.endpoints[2],new15=comparison.new_core.endpoints[2];',
'  require(old15.arity===15&&new15.arity===15,"Complete full15 caller");',
'  same(old15.arguments,new15.arguments,"Every full15 caller argument retained");',
'  require(old15.header.replace("actual_precenter_six_palindrome_cut_lt_thirteen","actual_precenter_six_palindrome_cut_lt_nine").replace("cut < 13","cut < 9")===new15.header,"Only the conditional bound strengthens");',
'  for(let i=0;i<targets.length;i++){',
'    const row=targets[i],supplied=handoffRows[i];',
'    U.assertIdentity(U.rawIdentity(U.utf8Encode(supplied.source.raw,U.LIMITS.logical_record_bytes)),pin(row.source),"literal reviewed source "+row.module);',
'    pinned(supplied.source.pin,row.source,"handoff source identity "+row.module);',
'    U.assertIdentity(U.rawIdentity(U.utf8Encode(supplied.imported_audit.raw,U.LIMITS.logical_record_bytes)),pin(row.audit),"literal complete audit "+row.module);',
'    pinned(supplied.imported_audit.pin,row.audit,"handoff audit identity "+row.module);',
'    for(const st of row.full_statements){',
'      require(supplied.source.raw.split(st.public_header+st.public_header_delimiter).length===2,"Literal complete source header "+st.endpoint);',
'      require(supplied.imported_audit.raw.split(st.full_block).length===2,"Literal complete imported type and application "+st.endpoint);',
'    }',
'  }',
'  pass("Ten literal sources and audits; full27/175 with identical full15 caller, no source edits or inherited context objects");',
''].join("\n");
edit('  const prior=scope.prior_native_costs,budget=scope.native_group_caps;',handoffBlock+'  const prior=scope.prior_native_costs,budget=scope.native_group_caps;',"complete source and full15 comparison authority");

edit('expectedSuccess.length===67&&new Set(expectedSuccess).size===67','expectedSuccess.length===RAW_COUNT&&new Set(expectedSuccess).size===RAW_COUNT',"success211 cardinality");
edit('Object.keys(raw).length<=67','Object.keys(raw).length<=RAW_COUNT',"raw211 capacity");
edit('attempted.length===9','attempted.length===STAGES',"all33 stage requirements",2);
edit('parent.new_source_audit_files===6','parent.new_source_audit_files===20&&parent.fresh_context_modules===5&&parent.fresh_target_modules===5',"Foundation-validation split counts");
edit('const observedProcesses={},observedCompilers={},stages={},stageInputs={};','const observedProcesses={},observedCompilers={},stages={},stageInputs={};\n  let stdRuntimeEpoch=null;',"runtime Std separate epoch");
edit('for(const dep of row.imports)same(r.direct_dependency_objects[dep],r.context_before[dep.replace(/\\./g,"/")+".olean"],"Actual same dependency object "+dep);',[
'for(const dep of row.imports){',
'      const imported=r.direct_dependency_objects[dep];',
'      if(dep==="Std"){',
'        const standard=scope.runtime.standard_imports.find(x=>x.module==="Std");',
'        require(standard&&standard.relative_path==="runtime/toolchain/lib/lean/Std.olean","Fixed R95 Std authority");',
'        fingerprint(imported,"Original runtime Std import");',
'        require(imported.sha256===standard.sha256,"Exact R95 runtime Std object");',
'        if(stdRuntimeEpoch===null)stdRuntimeEpoch=imported;else same(imported,stdRuntimeEpoch,"Unchanged runtime Std import epoch");',
'        require(!own(r.context_before,"Std.olean"),"Std is not an installed project object");',
'      }else same(imported,r.context_before[dep.replace(/\\./g,"/")+".olean"],"Actual same project dependency object "+dep);',
'    }'].join("\n"),"direct runtime Std versus project imports");
edit('require(f.status==="STANDALONE_EXACT_SOURCE_SAME_OBJECT_FULL_INTERFACE_ACCEPTED"&&f.canonical_replay_key===null&&f.ledger_written===false&&f.trace===null,"Observed module qualification");','require(f.status==="STANDALONE_EXACT_SOURCE_SAME_OBJECT_FULL_INTERFACE_ACCEPTED"&&f.canonical_replay_key===null&&f.ledger_written===false&&f.trace===null,"Observed module qualification");\n    same(f.closure_role,row.closure_role,"Observed module exact context/target role");',"partial accepted-map role");
const oldCounts='  const expectedCounts={fresh_module_count:3,fresh_full_endpoint_count:6,fresh_explicit_arguments:27,\n    fresh_primary_explicit_arguments:27,fresh_supplemental_explicit_arguments:0,fresh_full_audit_examples:6,\n    fresh_source_compilations:3,fresh_same_object_replays:3,fresh_full_imported_audits:3,\n    retained_parent_objects:1,retained_parent_context_files:2,retained_prefix_recompilations:0,\n    retained_prefix_replays:0,retained_prefix_audit_reruns:0,other_parent_project_objects_installed:0,\n    final_context_objects:4,final_context_files:11,canonical_ledger_entries_added:0,provider_requests_by_component:0};';
const newCounts='  const expectedCounts={fresh_module_count:10,fresh_full_endpoint_count:27,fresh_explicit_arguments:175,\n    fresh_primary_explicit_arguments:175,fresh_supplemental_explicit_arguments:0,fresh_full_audit_examples:27,\n    fresh_source_compilations:10,fresh_same_object_replays:10,fresh_full_imported_audits:10,\n    context_module_count:5,context_full_endpoint_count:17,context_explicit_arguments:106,\n    target_module_count:5,target_full_endpoint_count:10,target_explicit_arguments:69,\n    retained_parent_objects:1,retained_parent_context_files:2,retained_prefix_recompilations:0,\n    retained_prefix_replays:0,retained_prefix_audit_reruns:0,other_parent_project_objects_installed:0,\n    final_context_objects:11,final_context_files:32,canonical_ledger_entries_added:0,provider_requests_by_component:0};';
edit(oldCounts,newCounts,"full eleven-module and split report counts");
edit('Object.keys(finalEpoch).length===11&&Object.keys(finalEpoch).filter(p=>p.endsWith(".olean")).length===4','Object.keys(finalEpoch).length===32&&Object.keys(finalEpoch).filter(p=>p.endsWith(".olean")).length===11',"final12 objects35 files");
edit('    require(fresh.status==="STANDALONE_EXACT_SOURCE_SAME_OBJECT_FULL_INTERFACE_ACCEPTED"&&fresh.canonical_replay_key===null&&fresh.ledger_written===false&&fresh.trace===null,"Fresh module qualification");','    require(fresh.status==="STANDALONE_EXACT_SOURCE_SAME_OBJECT_FULL_INTERFACE_ACCEPTED"&&fresh.canonical_replay_key===null&&fresh.ledger_written===false&&fresh.trace===null,"Fresh module qualification");\n    same(fresh.closure_role,row.closure_role,"Fresh exact context/target role");',"full accepted role");
edit('  checkCosts(a.native_costs,"Acceptance",true);',[
'  keys(a.fresh_context_modules,scope.dependency_closure.new_context_modules,"Exactly five newly compiled context module admissions");',
'  keys(a.fresh_target_modules,scope.dependency_closure.new_target_modules,"Exactly five newly compiled target module admissions");',
'  for(const module of scope.dependency_closure.new_context_modules)same(a.fresh_context_modules[module],a.fresh_modules[module],"Same complete context-module admission "+module);',
'  for(const module of scope.dependency_closure.new_target_modules)same(a.fresh_target_modules[module],a.fresh_modules[module],"Same complete target-module admission "+module);',
'  require(stdRuntimeEpoch!==null,"Successful Scalar triple lacks original runtime Std dependency");',
'  checkCosts(a.native_costs,"Acceptance",true);'].join("\n"),"complete split admissions and runtime dependency");
edit('explicit_arguments:27,native_stages:9,compiler_observation_count:2,','explicit_arguments:175,native_stages:30,compiler_observation_count:2,\n     context_modules:scope.dependency_closure.new_context_modules,target_modules:scope.dependency_closure.new_target_modules,\n     context_full_endpoints:targets.slice(0,5).flatMap(r=>r.endpoints),context_explicit_arguments:106,\n     target_full_endpoints:targets.slice(5).flatMap(r=>r.endpoints),target_explicit_arguments:69,\n     fresh_context_modules:a.fresh_context_modules,fresh_target_modules:a.fresh_target_modules,\n     runtime_Std_original_epoch:stdRuntimeEpoch,',"returned complete scope and split reports");
edit('parent_context_files:2,initial_context_files:8,final_context_files:11,','parent_context_files:2,initial_context_files:22,final_context_files:32,',"returned1/24 and12/35 file counts");
edit('parent_objects:1,final_objects:4,','parent_objects:1,final_objects:11,',"returned twelve objects");
edit('foundation_authority:fa,current_carrier_expected:pin(e.current_carrier_expected),copied_foundation_files:scope.foundation_context,','foundation_authority:fa,current_carrier_expected:pin(e.current_carrier_expected),copied_foundation_files:scope.foundation_context,\n    fixed_handoff_record:pin(input.fixed_prefix_nine_handoff.record),fixed_full_header_comparison_record:pin(input.fixed_full_header_comparison.record),\n    semantic_module_closure:11,preexisting_source_objects_restored:0,new_context_modules:scope.dependency_closure.new_context_modules,new_target_modules:scope.dependency_closure.new_target_modules,',"returned source authority and no context-object restoration");
const labels=[
 ['Exact67 ancestry3 original member set','Exact193 prefix-nine original member set'],
 ['Successful output lacks exact67 raw originals: ','Successful output lacks exact193 raw originals: '],
 ['After-native compiler without all nine passing native stages','After-native compiler without all thirty passing native stages'],
 ['Strict1/2 restoration with no accepted native rerun','Strict1/2 copy plus twenty source/audit files with no accepted native rerun'],
 ['Exact original initial1/8 source/audit context','Exact original initial1/22 source/audit context'],
 ['Exact initial1/8 context','Exact initial1/22 context'],
 ['Initial1/8, sequential2/9 then3/10 then4/11 with immutable Foundation and same-object replay/audit','Initial1/22 through ten triples to11/32 with immutable Foundation and same-object replay/audit'],
 ['Only the three current target objects may be listed','Only the ten current closure objects may be listed'],
 ['Incomplete successful three-module native scope','Incomplete successful ten-module native scope'],
 ['Acceptance same final11 epoch','Acceptance same final32 epoch'],
 ['Exact final4 objects/11 files','Exact final11 objects/32 files'],
 ['Acceptance/attempt nine original stage references','Acceptance/attempt thirty original stage references'],
 ['Exactly three new accepted consumers','Exactly ten new accepted closure modules'],
 ['Literal complete6/6/5/5/0/5 type/call/argument order','Literal complete twenty-seven-endpoint175 type/call/argument order'],
 ['Exactly three observed successful objects','Exactly ten observed successful objects'],
 ['Actual three-module/six full endpoints27 acceptance, exact final11 and zero accepted native reruns','Actual ten-module/twenty-seven full endpoints175 acceptance, exact final32 and zero accepted native reruns'],
 ['Whole current companion','Whole current carrier'],
 ['Externally authenticated actual runtime companion','Externally authenticated actual whole current carrier']
];
for(const [a,b]of labels){const n=body.split(a).length-1;require(n>0,"descriptive boundary "+a);edit(a,b,"descriptive boundary "+a,n);}
const oldMessages=[...new Set([...body.matchAll(/"[^"\n]*ancestry3[^"\n]*"/g)].map(m=>m[0]))].filter(x=>x!=='"p196-root179-critical-ancestry3-foundation-authority-v1"');
for(const q of oldMessages){const n=body.split(q).length-1;edit(q,q.replaceAll("ancestry3","prefix-nine"),"current descriptive name",n);}
const verifier=recordText(body);
new Function(body);
const template=JSON.parse(input.inputs.donor_template.body);
template.schema="p196-prefix-nine-complete-closure-actual-input-v1";
template.status="SOURCE_ONLY_CURRENT_NATIVE193_AND_SEPARATE_BINDING_COPY_ORIGINALS_UNBOUND";
template.fixed_scope=input.inputs.scope;
template.fixed_binding_template=input.inputs.inactive;
template.fixed_prefix_nine_handoff=input.inputs.handoff;
template.fixed_full_header_comparison=input.inputs.comparison;
template.source_verifier=verifier.record;
template.source_entry="verifyPrefixNineCompleteClosureActual";
template.external_expected=Object.fromEntries(Object.keys(oldT.external_expected).map(k=>[k,null]));
template.raw_files={};
template.qualification={
 actual_or_synthetic_invocations:0,decoder_invocations:0,source_only:true,current_execution_unobserved:true,
 current_whole_carrier_unbound:true,current_foundation_copy_unobserved:true,
 exact_retained_project_objects:1,exact_retained_project_files:2,other24_parent_objects_imported:0,
 old25_context_restoration:false,old31_context_restoration:false,preexisting_five_source_objects_restored:0,
 historical_authored_reports_parsed_after_whole_raw_identity_authentication:true,current_genuine_originals_parsed_losslessly:true,
 native_original_count:193,separate_host_original_count:2,separate_host_original_roles:["materialized current component binding","genuine copied Foundation receipt"],
 separate_host_originals_add_native_members:0,materialization_paths_supplied_only_by_genuine_outer_validation:true,
 raw_file_records_from_unchanged_generic_decoder:true,no_binary_object_payload_inspection_claim:true,partial_output_cannot_enter_full_acceptance:true,
 native_provider_or_accepted_dependency_reruns:0,source_math_reproved:false,ten_fresh_module_triples_required:true,
 five_context_source_modules:[5,17,106],five_target_source_modules:[5,10,69],
 runtime_Std_is_not_a_project_object:true,selected_full15_comparison:"ae2f5f1071186358ae9b9227da1c90b8aaf90f44",
 claim_limit:"Only the twenty-seven supplied conditional endpoints. The full15 caller is unchanged and the selected bound is cut < 9; old detailed intermediates are not all restated. Full24 attachment and later future-cut sources are excluded."
};
const templateOut=recordText(JSON.stringify(template,null,2)+"\n");
return {schema:"p196-prefix-nine-native-actual-controls-source-construction-v1",status:"COMPLETE_SOURCE_ONLY_NO_ACTUAL_READER_INVOCATION",
 verifier,template:templateOut,
 full_inverse:{verifier:{before:input.inputs.donor_verifier,after:verifier,stages},template:{before:input.inputs.donor_template,after:templateOut}},
 counts:{whole_pairs:2,positioned_verifier_changes:stages.length,current_external_NULLs:22,native_originals:193},
 actual_verifier_invocations:0,donor_actual_invocations:0,decoder_invocations:0,native_actions:0,provider_original_requests:0};
}

function verifyRemainingFiveActualSource(I,U){
 const checks=[];const req=(v,m)=>{if(!v)throw Error(m);checks.push(m);};
 const id=s=>U.rawIdentity(U.utf8Encode(s,U.LIMITS.logical_record_bytes));
 const same=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
 const pin=(a,b,n)=>{U.assertIdentity(a,{bytes:b.bytes,sha256:b.sha256,computed_git_blob:b.computed_git_blob??b.git_blob},n);checks.push(n);};
 req(I.schema==="p196-remaining5-actual-verifier-source-input-v1","Complete new source-input schema");
 const inv=I.inverse;req(inv.files.length===3,"Exactly three new source/template/contract creations");
 for(const f of inv.files){
   req(f.creation===true&&f.before.body==="","Explicit empty creation origin "+f.path);
   pin(id(f.before.body),f.before.record,"Whole prior creation bytes "+f.path);
   pin(id(f.after.body),f.after.record,"Whole new file bytes "+f.path);
   req(f.path.startsWith("research/checkpoints/serotine90-zero-gap-predecessor/original18-remaining5-output-verifier/"),"Only dedicated new publication paths");
 }
 const file=n=>inv.files.find(f=>f.path.endsWith("/"+n)).after;
 const source=file("verify-remaining5-actual.js").body,T=JSON.parse(file("ActualInput.NULL.json").body),C=JSON.parse(file("OutputContract.json").body);
 const D=inv.whole_donor_bodies;
 const expected={
  component_controller:"e0e2726211c0956b150783fb0be7c4f4be921af5",
  component_scope:"0443ff1f0d43c83211cfbd82ba036d055be08e51",
  accepted_first_helper:"b1c0a13401cd131a495f0d29c31db9508270fd57",
  supplier_helper:"407d221861526c044ae7d059f8260a55a9e252fb",
  supplier_manifest:"246e23132c769c7be2b167f93e0d6a1d95a8d810",
  engine:"c7b3fb7c2c39b77bf8826d68fd4e8aa46ac2e29a",
  exporter:"690777b2d99c3ea6284581dbe5f4f1c423d58e91",
  previous_A0_actual_verifier:"70a49655cd73cb4afc3c0193911a2b9ab07b141b",
  previous_A0_null_template:"b99e69bac22239fa580ff1f90182f83926af4c56"
 };
 for(const [k,h]of Object.entries(expected)){pin(id(D[k].body),D[k].record,"Complete immutable donor "+k);req(D[k].record.computed_git_blob===h,"Exact selected donor "+k);}
 req(inv.not_selected.verifier==="0d9a0ff7551aa0f9a9ee04c40e268d298070bb07"&&!Object.values(D).some(x=>x.record.computed_git_blob===inv.not_selected.verifier),"Unrelated N4 verifier is excluded");
 const S=JSON.parse(D.component_scope.body),M=JSON.parse(D.supplier_manifest.body);
 req(S.counts.fresh_modules===5&&S.counts.new_full_endpoints===7&&S.counts.explicit_arguments===96&&S.counts.native_stages===15,"Authoritative five/full7/96/15 scope");
 req(T.fixed_scope.body===D.component_scope.body&&T.fixed_supplier_manifest.body===D.supplier_manifest.body,"Template preserves complete immutable scope and supplier manifest");
 req(T.schema==="p196-original18-remaining5-actual-input-v1"&&Object.keys(T.raw_files).length===0,"Inactive template has no invented current native original");
 req(Object.keys(T.external_expected).length===19&&Object.values(T.external_expected).every(x=>x===null),"All19 current externals remain NULL");
 req(Object.keys(T.historical_accepted340_originals).length===7,"Seven real340 originals are separately retained");
 for(const [name,r]of Object.entries(S.accepted340.originals)){
  const p=T.historical_accepted340_originals[name];pin(id(p.body),p.record,"Complete historical original "+name);pin(p.record,r,"Exact admitted340 original identity "+name);
 }
 req(C.raw_native_success.files===106&&C.raw_native_success.members.length===106&&new Set(C.raw_native_success.members).size===106,"Exact106 distinct future success members");
 const stages=[];for(let i=0;i<S.targets.length;i++)for(const [j,kind]of["compile","replay","audit"].entries())stages.push({number:3*i+j+1,name:String(3*i+j+1).padStart(2,"0")+"-"+kind,kind,module:S.targets[i].module,target_index:i,full_interface_count:kind==="audit"?S.targets[i].endpoints.length:null});
 req(same(C.stages,stages),"Exact topological15 stage/target/full-count mapping");
 const names=["compiler-before-native",...stages.map(x=>x.name),"compiler-after-native"],members=[];
 for(const n of names){for(const x of["started.json","process-result.json","stdout.bin","stderr.bin"])members.push("stages/"+n+"/"+x);if(n.startsWith("compiler-"))members.push(n+".json");else members.push("stage-inputs/"+n+".json","stage-results/"+n+".json");}
 members.push("compact25-validation.json","accepted28-validation.json","accepted29-prefix340-validation.json","fifteen-audit-print-observations.json","original18-remaining5-acceptance.json","attempt-result.json");
 req(same(C.raw_native_success.members,members),"All native process/input/receipt and six explicit extra paths");
 req(C.raw_native_success.compiler_process_files===8&&C.raw_native_success.compiler_observation_files===2&&C.raw_native_success.native_stage_files===90&&C.raw_native_success.explicit_extra_files===6,"106 arithmetic is10+90+6");
 for(const member of members.filter(n=>!n.startsWith("stages/")&&!n.startsWith("stage-")&&!n.startsWith("compiler-"))){
  req(D.component_controller.body.includes('"'+member+'"'),"Explicit producer raw extra "+member);
 }
 req(!members.includes("prior-original340-cost-validation.json")&&!members.includes("binding.root.original.json")&&!members.includes("raw-export-summary.json"),"Artifact-only/helper files are not invented native exports");
 req(C.host_bindings.outside_native106===true&&C.host_bindings.prefix==="REMAINING5_HOST_BINDING"&&C.host_bindings.members.length===2,"Two genuine host binding originals stay separate");
 req(C.fifteen.stage==="06-audit"&&C.fifteen.source_compile_stage==="04-compile"&&C.fifteen.observations===2&&C.fifteen.full_endpoints===1,"Exact stage06 duplicate adapter only");
 req(C.restoration.base25.schema==="p196-original18-six-base-parent-validation-v1","Inherited base-validation schema retained literally");
 req(C.restoration.base25.objects===25&&C.restoration.base25.files===60&&C.restoration.suppliers28.objects===28&&C.restoration.suppliers28.files===71&&C.restoration.prefix29.objects===29&&C.restoration.prefix29.files===74&&C.restoration.initial.files===84&&C.restoration.final.objects===34&&C.restoration.final.files===89,"Exact25/60 to28/71 to29/74 to29/84 to34/89");
 req(same(C.retry_budget,S.retry_budget)&&same(C.retry_history,S.retry_history),"Original cumulative340 history and limits unchanged");
 req(S.retry_budget.aggregate_debit.wall_seconds===221&&S.retry_budget.aggregate_debit.cpu_seconds===202&&S.retry_budget.cumulative_native_group_caps.wall_seconds===1200&&S.retry_budget.cumulative_native_group_caps.cpu_seconds===1200,"Exact prior221/202 and group1200");
 req(S.limits.overall_wall_seconds===1800&&S.limits.overall_cpu_seconds===1800&&C.current_available_group_budget.wall_seconds===979&&C.current_available_group_budget.cpu_seconds===998,"Original1800 recorded with no cost reset");
 req(C.accepted340.old_native_runs===0&&C.accepted340.new_native_credit===0&&C.accepted340.module===S.accepted340.module,"Accepted-first evidence is reused with no new native credit");
 for(const [i,r]of S.targets.entries()){
  req(same(C.targets[i].full_statements,r.full_statements)&&same(C.targets[i].endpoints,r.endpoints),"Complete literal target interfaces "+i);
  req(C.targets[i].source.git_blob===r.source.git_blob&&C.targets[i].audit.git_blob===r.audit.git_blob,"Exact source/audit pins "+i);
 }
 for(const [k,r]of Object.entries(inv.literal_reuse)){
   const old=D.previous_A0_actual_verifier.body;
   if(r.body!==undefined){req(old.slice(r.start,r.end)===r.body&&source.includes(r.body),"Literal70a span "+k);}
   else{
    req(old.slice(r.start,r.end)===r.before,"Whole70a original process span");
    req(r.changes.length===1&&r.before.split(r.changes[0].before).length===2&&r.before.replace(r.changes[0].before,r.changes[0].after)===r.after&&source.includes(r.after),"Only generic audit-stage cap substitution in reused process span");
   }
 }
 req(inv.assembly.parts.length===4&&inv.assembly.parts.map(x=>x.body).join("")===source,"Full four-part new-source assembly");
 for(const p of inv.assembly.parts)pin(id(p.body),p.record,"Full source part "+p.number);
 pin(id(source),inv.assembly.exact_result,"Exact assembled new verifier");
 const needles=[
 'const availableGroupWall=979,availableGroupCPU=998',
 'scope.accepted340','root.accepted340_object',
 'ROOT_BOUND_COMPACT25_EXISTING_SUPPLIERS_ACCEPTED340_FOR_FIVE_FRESH',
 'RESTORE_ACCEPTED25_MERGE_EXISTING3_RESTORE340_BUILD_FIVE_NEW',
 'const cwd=e.runner_temp+"/p196-original18-remaining5-after340/context"',
 'expectedSuccess.length===106','Object.keys(raw).length<=106',
 'name==="06-audit"','found.length===2','found[0].list,found[1].list',
 'record.parser_input_identity','Original unique axiom observation outside06-audit',
 'same(supplierValidation.supplier_provenance,expectedProvenance',
 'same(prefixValidation.current_carrier,boundFirst',
 'same(prefixValidation.original_execution,old340.execution',
 'checkEpoch(parentEpoch,old340.restored_context',
 'keys(initial,[...Object.keys(parentEpoch),...added]',
 'Object.keys(finalEpoch).length===89',
 'current_measured_child_cpu_seconds','cumulative_charged_cpu_seconds',
 'a===debit+b','Original remaining5',
 'MATCHED_REMAINING5_COMPONENT_ORIGINALS_PENDING_ROOT_HOST_ADMISSION',
 'OBSERVED_PARTIAL_OR_FAILED_NO_NEW_ADMISSION',
 'full_host_or_archive_admission:false','no_missing_context_or_stream_reconstructed:true'
 ];
 for(const s of needles.filter(x=>x!=="Original remaining5"))req(source.includes(s),"Selected actual obligation: "+s);
 req(source.includes('if(e.terminal_outcome==="SUCCESS")require(missingSuccess.length===0')&&source.includes('if(e.terminal_outcome==="FAILURE")'),"Incomplete raw failure is classified before success-only full membership");
 req(source.includes("prior_completed_child_cpu_seconds===null")&&source.includes("prior_debit_is_measurement===false")&&source.includes("original329_exact_cpu_measurement:null"),"No prior exact CPU invention");
 req(source.includes("U.parseLosslessJSON")&&source.includes("U.equalLosslessValues")&&source.includes("new Uint8Array(p.bytes)")&&source.includes("U.decodeCanonicalBase64"),"Whole raw and lossless epoch primitives remain");
 req(!/\b(?:fetch|XMLHttpRequest|exec_command|spawn_agent)\s*\(/.test(source)&&!source.includes("process.env")&&!source.includes("tools."),"Verifier is pure local data processing, with no I/O");
 req(Function(source+";return typeof verifyOriginal18RemainingFiveActual;")()==="function","Complete JavaScript source parses; actual function not invoked");
 req(Object.values(C.future).every(v=>v===null)&&I.historical_current_fields===null,"All unknown current results remain NULL");
 req(Object.values(I.operations).every(v=>v===0)&&Object.values(inv.operations).every(v=>v===0),"No current fixture, old suite, native, provider or ref operation");
 pin(id(I.component_index.body),I.component_index.record,"Exact selected component index");
 pin(id(I.component_peer.body),I.component_peer.record,"Exact prior independent component review, not rerun");
 return {schema:"p196-remaining5-actual-verifier-source-checks-v1",status:"PASS_SOURCE_ONLY_NO_ACTUAL_INVOCATION",checks,check_count:checks.length,verifier:id(source),template:file("ActualInput.NULL.json").record,contract:file("OutputContract.json").record,counts:{fresh_modules:5,endpoints:7,args:96,stages:15,success_raw_files:106,host_original_binding_files:2,historical340_original_files:7},operations:I.operations,actual_or_synthetic_current_invocations:0,old_component_suites_repeated:0};
}

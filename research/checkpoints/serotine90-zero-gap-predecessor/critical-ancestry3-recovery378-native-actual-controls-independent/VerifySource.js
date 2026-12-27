function reviewCritical378NativeControlsSource(input,U){
"use strict";
const checks=[],sections={};
function check(v,name,detail){if(!v)throw Error("Recovery378 independent source: "+name);checks.push({name,status:"PASS",...(detail===undefined?{}:{detail})});}
const equal=(a,b)=>U.equalLosslessValues(a,b);
const same=(a,b,name)=>check(equal(a,b),name);
const keys=(a,b,name)=>same(Object.keys(a).sort(),b.slice().sort(),name);
const norm=r=>({bytes:r.bytes,computed_git_blob:r.computed_git_blob||r.git_blob,sha256:r.sha256});
function raw(body){return U.rawIdentity(U.utf8Encode(body,33554432));}
function pin(a,b,label){check(equal(norm(a),norm(b)),label);}
function text(w,label,expected){check(w&&typeof w.body==="string"&&w.record,label+" whole body supplied");const r=raw(w.body);pin(r,w.record,label+" complete byte identity");if(expected)check(r.computed_git_blob===expected,label+" selected Git identity");return w.body;}
function json(w,label,expected){return JSON.parse(text(w,label,expected));}
function contains(s,a,label){check(s.includes(a),label);}
function span(s,a,b,label){const p=s.indexOf(a),q=s.indexOf(b,p+a.length);check(p>=0&&q>p,label+" exact boundaries");return s.slice(p,q);}
function section(name,fn){const first=checks.length;fn();sections[name]={checks:checks.length-first,status:"PASS"};}
check(input.schema==="p196-critical-ancestry3-recovery378-native-controls-independent-source-input-v1","independent source input schema");
let idx,c,ci,v,t,oldT,s,oldS,b,contract,recipe,authority,root,peer;
section("whole_source_identity",()=>{
 text(input.utility,"literal byte utility","1d78ea55b85fed2cc301e3a398b0a5569ad07dfa");
 idx=json(input.author_index,"Root source index","9c8f065d888bb1432e0b7711709cd6646f8c3aa8");
 ci=json(input.construction_input,"complete Root construction input","01f5ecceb340e1b58380605b6eaa34db6e1cd6c2");
 c=json(input.construction,"complete Root construction and inverse","5566f47e2134c5ce3e98cb653c80983b8235fd77");
 v=text(c.verifier,"selected actual reader source","dcdcfc102917176e3b22eea17efac0a24e820350");
 t=json(c.template,"selected NULL actual input","bab8c5782820ea039b83d0f27a0df644ca271116");
 oldT=json(ci.donor_template,"whole historical NULL template","777427411ddad6039cc3fd50e9f43d673c9bc80a");
 text(ci.donor_verifier,"whole historical actual reader","66bcbd42ae96d944edc79f02e3f726e00729099d");
 text(ci.controller,"selected repaired component controller","23171a2b62bc9615f18fd5247d7c6cab1a32bf49");
 s=json(ci.scope,"selected repaired component scope","2954c40d8094ef00e4cf3baa2aaef87c3f2f3039");
 b=json(ci.inactive,"selected inactive binding","0def1b6c561bbd86a81fb493fc534d6f5deb6f38");
 oldS=json(oldT.fixed_scope,"historical component scope","e0a1225ace0de40d1951a16058f9a1fc9fba61eb");
 text(ci.builder,"selected uninvoked source builder","64ae580dd13345417ddb91a61fb2d24170904420");
 contract=json(input.output_contract,"current output contract","668c62039a892aa0a8fc17e4721db71e5d899148");
 recipe=json(input.input_recipe,"current input recipe","caf002227dda163d900e497db278a3bdb14f04d1");
 text(input.inherited_engine,"literal strict stage/runtime engine","c7b3fb7c2c39b77bf8826d68fd4e8aa46ac2e29a");
 text(input.inherited_exporter,"literal native raw exporter","690777b2d99c3ea6284581dbe5f4f1c423d58e91");
 const componentIndex=json(input.component_author_index,"selected component author index","2c9f58eac911dadd06ad1835342623459f1a9b4f");
 const reviewed=json(input.component_independent_review,"existing combined proof and component review","1898abd9e24f388e380be95dae7556bd9c289365");
 json(input.component_independent_index,"existing combined review index","7130b59055a99285a7fbf3f7e80b21eb1aa9952a");
 check(componentIndex&&reviewed,"existing component source reviews are supplied without invocation");
 for(const key of ["verifier","template"])pin(c[key].record,idx.selected[key],"Root index selects exact "+key);
 pin(input.output_contract.record,idx.selected.contract,"Root index contract");
 pin(input.input_recipe.record,idx.selected.recipe,"Root index recipe");
 pin(input.construction.record,idx.construction,"Root index inverse");
 pin(input.construction_input.record,idx.input,"Root index construction input");
 check(idx.source_checks===48&&c.check_count===48&&c.checks.length===48,"recorded author48 remains history only");
 for(const k of ["actual_verifier_invocations","old_verifier_invocations","decoder_invocations","current_native_actions","current_provider_requests"])check(idx[k]===0,"Root recorded zero "+k);
 same(input.operations,{actual_verifier_invocations:0,donor_actual_verifier_invocations:0,builder_invocations:0,decoder_invocations:0,native_actions:0,provider_original_requests:0,archive_requests:0,ref_actions:0,historical_source_suite_invocations:0},"independent source-only operation boundary");
});
section("complete_reversible_delta",()=>{
 keys(c.full_inverse,["verifier","template"],"exact two whole inverse pairs");
 const p=c.full_inverse.verifier;
 text(p.before,"inverse whole before verifier");text(p.after,"inverse whole after verifier");
 same(p.before.body,ci.donor_verifier.body,"inverse before equals literal donor");
 same(p.after.body,v,"inverse after equals selected reader");
 const labels=["versioned entry","versioned input","repaired scope","target history","cumulative debit","receipt label","actual costs","inactive pin","binding history","controller pin","copy history","whole physical carrier","complete prior history receipt","genuine historical cost authority","returned historical authority"];
 same(p.stages.map(x=>x.label),labels,"exact fifteen positioned source changes");
 let cur=p.before.body;
 for(let i=0;i<p.stages.length;i++){
   const e=p.stages[i];check(Number.isSafeInteger(e.offset)&&e.offset>=0,"delta offset "+i);
   pin(raw(cur),e.input_record,"delta input whole identity "+i);
   check(cur.slice(e.offset,e.offset+e.before.length)===e.before,"delta removed bytes "+i);
   cur=cur.slice(0,e.offset)+e.after+cur.slice(e.offset+e.before.length);
   pin(raw(cur),e.output_record,"delta output whole identity "+i);
 }
 same(cur,p.after.body,"complete fifteen-step forward equality");
 for(let i=p.stages.length-1;i>=0;i--){
   const e=p.stages[i];pin(raw(cur),e.output_record,"inverse input identity "+i);
   check(cur.slice(e.offset,e.offset+e.after.length)===e.after,"inverse removed bytes "+i);
   cur=cur.slice(0,e.offset)+e.before+cur.slice(e.offset+e.after.length);
   pin(raw(cur),e.input_record,"inverse output identity "+i);
 }
 same(cur,p.before.body,"complete inverse restores exact donor");
 const q=c.full_inverse.template;
 text(q.before,"whole before input-template");text(q.after,"whole after input-template");
 same(q.before.body,ci.donor_template.body,"template pair exact before");same(q.after.body,c.template.body,"template pair exact after");
 const old=ci.donor_verifier.body;
 const anchors=[
   ["  const stageRows=[],names=","  const common={","native67 transport process compiler full-stage and context logic"],
   ["  require(obj(attempt.accepted_fresh_modules)","}\n","unchanged acceptance suffix"]
 ];
 same(v.slice(v.indexOf(anchors[0][0]),v.indexOf(anchors[0][1])),old.slice(old.indexOf(anchors[0][0]),old.indexOf(anchors[0][1])),"native transport/process/compiler/context block is literal");
 same(v.slice(v.indexOf(anchors[1][0])),old.slice(old.indexOf(anchors[1][0])),"failure and full acceptance branch remains literal");
 same(v.slice(v.indexOf("  const require ="),v.indexOf("  require(obj(input)")),old.slice(old.indexOf("  const require ="),old.indexOf("  require(obj(input)")),"lossless bytes/fingerprints/numeric primitives remain literal");
 const parsedOnly=new Function(v);check(typeof parsedOnly==="function","selected JavaScript parses without calling actual entry");
});
section("NULL_template_and_fixed_scope",()=>{
 check(t.schema==="p196-critical-ancestry3-recovery378-actual-input-v1","versioned current template schema");
 check(t.status==="SOURCE_ONLY_REPAIRED_SCOPE_PRIOR_FAILURE_BOUND_CURRENT_EXECUTION_NULL","honest source-only template status");
 const external=["host_controller_record","host_run_binding_record","original_job_log_record","decoder_record","binding_decoder_record","host_source_review","host_actual_output_review","source_commit","base_commit","run_id","job_id","attempt","terminal_outcome","workflow_name","job_name","os_defpath","runner_temp","component_binding_original","foundation_copy_original","current_carrier_expected","materialization_paths","raw_file_records"];
 keys(t.external_expected,external,"exact22 external current roles");
 for(const k of external){check(t.external_expected[k]===null,"current external NULL "+k);same(t.external_expected[k],oldT.external_expected[k],"old/current NULL boundary "+k);}
 same(t.raw_files,{},"no current native fixture");same(t.raw_files,oldT.raw_files,"raw original map unchanged empty");
 for(const k of ["fixed_foundation_authority","fixed_admitted25_root","fixed_admitted25_peer"])same(t[k],oldT[k],"historical Foundation authority body literal "+k);
 same(t.fixed_scope,ci.scope,"template exact repaired scope wrapper");same(t.fixed_binding_template,ci.inactive,"template exact inactive wrapper");
 for(const [tk,ck] of [["fixed_prior_failure_authority","prior_authority"],["fixed_prior_failure_root","prior_root"],["fixed_prior_failure_peer","prior_peer"]]){pin(t[tk].record,ci[ck].record,"fixed failure wrapper identity "+tk);same(t[tk].body,ci[ck].body,"fixed failure wrapper whole text "+tk);}
 pin(t.source_verifier,c.verifier.record,"template selected verifier");check(t.source_entry==="verifyCriticalAncestry3Recovery378Actual(input,U)","template entry");
 for(const k of Object.keys(oldT.qualification))same(t.qualification[k],oldT.qualification[k],"inherited qualification preserved "+k);
 for(const k of ["runtime","limits","allowed_axioms","foundation","foundation_context","foundation_authority","helpers","native_group_caps","infrastructure","dependency_closure"])same(s[k],oldS[k],"fixed inherited component scope "+k);
 check(s.targets.length===3&&s.targets.reduce((n,r)=>n+r.endpoints.length,0)===6,"three modules six full endpoints");
 same(s.targets.map(r=>r.full_statements.map(x=>x.explicit_arguments)),[[6,6],[5,5,0],[5]],"six complete caller argument counts");
 same(s.targets.map(r=>r.prior_native_attempts),[1,0,0],"logical prior attempt per module");
 const selected=["b2ed91291823b22dc8068c14bb5c4e02bb35d2ec","9cee5f34b621bf38ed279e395b10b9eaa441e5e6","3f403e842587902872ffb61583aad0b5845b1b0e"];
 for(let i=0;i<3;i++){
   const r=s.targets[i],o=oldS.targets[i];check(norm(r.source).computed_git_blob===selected[i],"selected source "+i);
   check(r.source_native_acceptance===null,"no repaired source native admission "+i);
   for(const k of ["module","imports","endpoints","full_statements","audit","source_axiom_endpoints","audit_axiom_endpoints","context_source","context_audit","context_object"])same(r[k],o[k],"unchanged public/import/audit field "+i+" "+k);
   for(const full of r.full_statements){check(typeof full.public_header==="string"&&typeof full.full_header==="string"&&typeof full.full_call==="string"&&typeof full.full_block==="string","full literal caller bodies "+full.endpoint);check(full.argument_names.length===full.explicit_arguments,"explicit argument-name count "+full.endpoint);check(full.audit_git_blob===norm(r.audit).computed_git_blob,"full caller audit identity "+full.endpoint);}
 }
 same(s.prior_native_costs,{attempts:1,wall_seconds:154,cpu_seconds:141},"selected conservative cumulative debit");
 same(s.native_group_caps,{wall_seconds:1200,cpu_seconds:1200},"unchanged cumulative1200 caps");
 check(s.limits.overall_wall_seconds===1800&&s.limits.overall_cpu_seconds===1800&&s.limits.virtual_memory_bytes===8589934592&&s.limits.per_audit_wall_seconds===60&&s.limits.cleanup_wall_seconds===3,"nominal1800 strict8GiB audit60 cleanup3 retained");
 check(s.limits.one_cpu===true&&s.limits.threads===1&&s.limits.default_stack_unchanged===true,"single CPU/thread and default stack retained");
 check(b.current_native_prior_attempts===1,"inactive binding prior logical attempt1");
 check(Object.values(b).filter(x=>x===null).length===14,"all14 current component fields NULL");
});
section("genuine_failed_history_and_conservative_budget",()=>{
 authority=json(ci.prior_authority,"exact failed378 Root retry authority","b901a450ee3c69af6663bf69816abe8f1a882f0f");
 root=json(ci.prior_root,"exact failed378 final Root review","c662b3cccf87f877080ff78a0b4c9fcaa10ee962");
 peer=json(ci.prior_peer,"exact failed378 independent review","4a6b1c8829efc53f38fe5251bb3c200544932b1b");
 check(authority.state==="ROOT_REVIEWED_FAILED_378_CUSTODY_NO_NATIVE_ADMISSION","fixed authority grants custody only");
 check(root.status==="ROOT_AND_INDEPENDENT412_REVIEWED_EXACT_OOM_NO_NEW_ADMISSION","fixed Root records original OOM no admission");
 check(peer.status==="INDEPENDENT412_PASS_GENUINE_FIRST_COMPILE_OOM_NO_ADMISSION","fixed peer records original first-compile failure");
 pin(authority.root_failure_review_record,ci.prior_root.record,"retry authority exact final Root");
 pin(authority.independent_failure_review_record,ci.prior_peer.record,"retry authority exact independent peer");
 same(authority.execution,s.retry_history.execution,"complete failed execution in fixed scope");
 same(root.execution,authority.execution,"Root same original failed execution");same(peer.execution,authority.execution,"peer same original failed execution");
 same(authority.charged_prior_native_costs,s.prior_native_costs,"same exact selected prior debit");
 same(authority.native_group_caps,s.native_group_caps,"same exact selected cumulative caps");
 same(authority.remaining_native_budget,{wall_seconds:1046,cpu_seconds:1059},"arithmetic remaining budgets");
 check(authority.new_proof_credit===0&&authority.new_project_object_credit===0,"historical failure carries zero object or proof credit");
 check(authority.current_primary_requests===0&&authority.current_primary_body_held===false&&authority.primary_binding_body_held===false,"historical artifact/body availability remains qualified");
 const oldAttemptRaw=text(authority.originals.attempt,"original prior-attempt cost body","323ed85f1707ed2a7d304f19ee9c28e7f1caca17");
 const oldAttempt=U.parseLosslessJSON(oldAttemptRaw).value;
 const wall=oldAttempt.native_costs.current_wall_seconds,cpu=oldAttempt.native_costs.current_measured_child_cpu_seconds;
 check(wall[U.NUMBER_TAG]==="decimal-or-exponent"&&wall.source==="153.95206555099998","complete original cumulative wall decimal token");
 check(cpu[U.NUMBER_TAG]==="decimal-or-exponent"&&cpu.source==="140.23218999999997","complete original child-CPU decimal token");
 function ceilingDecimal(x){const m=/^([0-9]+)\.([0-9]+)$/.exec(x.source);check(!!m,"positive exact decimal syntax");return Number(BigInt(m[1])+(BigInt(m[2])>0n?1n:0n));}
 check(ceilingDecimal(wall)===154&&ceilingDecimal(cpu)===141,"charged154/141 are exact ceilings, not new measurements");
 same(authority.measured_cost_lexemes,s.retry_history.measured_cost_lexemes,"original decimal labels agree with selected history");
 same(oldAttempt.accepted_fresh_modules,{},"old attempt accepted map remains empty");
 same(oldAttempt.present_fresh_objects,{},"old attempt present-object map remains empty");
 check(oldAttempt.status==="FAILED_NO_FULL_ANCESTRY3_ACCEPTANCE","old attempt failure status preserved");
 const oldProcess=U.parseLosslessJSON(text(authority.originals.failed_process,"original failed process","af622421f45862c498afc54cc6fe539cea43d984")).value;
 check(oldProcess.elapsed_seconds.source==="140.311872021","process elapsed is distinct from group wall");
 const oldStage=U.parseLosslessJSON(text(authority.originals.failed_stage,"original failed stage","41653ce5135fc7e3448d90cfbb80d84b7341f961")).value;
 check(oldStage.process===null&&oldStage.context_after===null&&oldStage.observed_axioms===null&&oldStage.mathematical_endpoint_credit===null,"old absent stage process/epoch/axioms/credit stay NULL");
 const guard=span(v,"  const prior=scope.prior_native_costs","  require(obj(input.fixed_binding_template)","new history and budget guard");
 for(const needle of [
  'same(prior,{attempts:1,wall_seconds:154,cpu_seconds:141}',
  'budget.wall_seconds-prior.wall_seconds',
  'budget.cpu_seconds-prior.cpu_seconds',
  'const previousAttempt=hashText(failureAuthority.originals.attempt.body,failureAuthority.originals.attempt.record',
  'numericLexeme(previousAttempt.native_costs.current_wall_seconds)==="153.95206555099998"',
  'numericLexeme(previousAttempt.native_costs.current_measured_child_cpu_seconds)==="140.23218999999997"',
  'cmp(previousAttempt.native_costs.current_wall_seconds,154)<=0',
  'cmp(previousAttempt.native_costs.current_measured_child_cpu_seconds,141)<=0',
  'same(r.prior_native_history,scope.retry_history',
  'r.prior_wall_seconds===154&&r.prior_cpu_seconds===141',
  'between(r.current_wall_seconds,0,availableGroupWall',
  'between(r.current_measured_child_cpu_seconds,0,availableGroupCPU'
 ])contains(guard,needle,"changed budget/history guard "+needle);
 const producer=ci.controller.body;
 for(const needle of [
  'caps["wall_seconds"] - prior["wall_seconds"]',
  'caps["cpu_seconds"] - prior["cpu_seconds"]',
  '"prior_wall_seconds": self.scope["prior_native_costs"]["wall_seconds"]',
  '"prior_cpu_seconds": self.scope["prior_native_costs"]["cpu_seconds"]',
  '"current_wall_seconds": time.monotonic() - self.started',
  '"current_measured_child_cpu_seconds": cpu',
  '"wall_cap_seconds": 1200, "cpu_cap_seconds": 1200'
 ])contains(producer,needle,"literal selected component budget writer "+needle);
 check((producer.match(/"prior_native_history": self.scope\["retry_history"\]/g)||[]).length===2,"both acceptance and attempt write complete history");
 contains(v,'checkPriorReceipt(attempt,"Attempt")',"reader requires attempt history");
 contains(v,'checkPriorReceipt(needJSON("critical-ancestry3-acceptance.json"),"Acceptance")',"reader requires present acceptance history");
 contains(v,'prior_charge_is_conservative_ceiling:true,prior_cpu_debit_is_measurement:false',"result qualifies conservative charged prior");
 check(!v.includes('same(prior,{attempts:0,wall_seconds:0,cpu_seconds:0}'),"no stale zero-prior reader guard");
});
section("current_host_copy_and_carrier_boundary",()=>{
 const code=span(v,"  const e=input.external_expected;","  const stageRows=[],names=","current host/execution/copy boundary");
 for(const needle of [
  'for(const k of ["host_controller_record","host_run_binding_record","original_job_log_record","decoder_record","binding_decoder_record"])pin(e[k])',
  'for(const k of ["host_source_review","host_actual_output_review","source_commit","base_commit"])require(hex40(e[k])',
  'require(obj(e.component_binding_original)&&obj(e.foundation_copy_original)',
  'hashText(e.component_binding_original.body,e.component_binding_original.record',
  'hashText(e.foundation_copy_original.body,e.foundation_copy_original.record',
  'for(const k of [...execution,"workflow_name","job_name"])same(binding[k],e[k]',
  'for(const k of execution)same(copy[k],e[k]',
  'binding.current_native_prior_attempts===1',
  'copy.current_native_prior_attempts===1',
  'keys(binding,Object.keys(inactive)',
  'keys(e.materialization_paths,["input_root","runtime_root","whole_current_carrier_custody"]',
  'pinned(binding.current_carrier_record,e.current_carrier_expected',
  '"Externally authenticated whole new recovery378 primary"',
  'binding.current_carrier_record.bytes<=scope.limits.carrier_max_bytes',
  'pinned(e.foundation_copy_original.record,binding.foundation_copy_receipt_record',
  'pinned(copy.current_carrier_record,binding.current_carrier_record',
  'pinned(copy.compact_record,fa.compact_record',
  'same(copy.copied_files,scope.foundation_context',
  'copy.project_objects_installed===1&&copy.project_files_installed===2&&copy.other_parent_project_objects_installed===0',
  'copy.native_acceptance_claimed===false'
 ])contains(code,needle,"current copy binding guard "+needle);
 check(!code.includes('copy.current_native_prior_attempts===0')&&!code.includes('binding.current_native_prior_attempts===0'),"both current originals retain prior1");
 for(const k of ["input_root","runtime_root","whole_current_carrier_custody"])check(b[k]===null,"no invented current materialization "+k);
 for(const flag of ['host_custody_or_archive_authenticated_by_this_verifier:false','binary_payloads_acquired_or_authenticated_by_this_verifier:false','full_host_or_archive_admission:false'])contains(v,flag,"native-only evidence limit "+flag);
 contains(v,'same(a.whole_current_carrier,parent.current_carrier_record,',"acceptance retains complete native current-carrier epoch");
 contains(v,'pinned(parent.current_carrier_record,binding.current_carrier_record,',"current epoch is bound to externally authenticated carrier");
 contains(v,'pinned(parent.current_copy_receipt_record,e.foundation_copy_original.record,',"native Foundation validation requires whole exported copy original");
});
section("literal_native67_protocol_and_full_acceptance",()=>{
 const originals=["critical-ancestry3-foundation-validation.json"];
 const stages=[];for(let i=0;i<3;i++)for(let j=0;j<3;j++)stages.push(String(3*i+j+1).padStart(2,"0")+"-"+["compile","replay","audit"][j]);
 for(const name of ["compiler-before-native",...stages,"compiler-after-native"]){
   for(const tail of ["started.json","process-result.json","stdout.bin","stderr.bin"])originals.push("stages/"+name+"/"+tail);
   if(name.startsWith("compiler-"))originals.push(name+".json");else originals.push("stage-inputs/"+name+".json","stage-results/"+name+".json");
 }
 originals.push("critical-ancestry3-acceptance.json","attempt-result.json");
 check(originals.length===67&&new Set(originals).size===67,"exact source-derived native67 membership");
 check(!originals.includes("receipts/current-component-binding.json")&&!originals.includes("receipts/foundation-copy.original.json"),"two separate originals remain outside native67");
 for(const needle of [
  'expectedSuccess.length===67&&new Set(expectedSuccess).size===67',
  'keys(input.raw_files,Object.keys(e.raw_file_records)',
  'require(expectedSuccess.includes(name)',
  'U.assertIdentity(U.rawIdentity(bytes),p,name+" exact original bytes")',
  'const a=U.parseLosslessJSON(U.utf8Decode(bytes))',
  'if (e.terminal_outcome==="SUCCESS") require(missingSuccess.length===0',
  'const flags=["-j1","-DautoImplicit=false","-DElab.async=false","-DwarningAsError=true"]',
  '[checker,"-v",s.row.module]',
  'start.cpu_affinity.length===1',
  'start.virtual_memory_bytes===8589934592 && start.default_stack_unchanged===true',
  'between(start.overall_remaining_seconds,0,availableGroupWall',
  'between(start.cpu_remaining_seconds,1,availableGroupCPU',
  'byStage[name].kind==="audit"?60:1800',
  'p.returncode===0 && p.timed_out===false',
  'p.raw_streams_complete===true',
  'p.cleanup_error===null && p.failure===null',
  'keys(out,row.endpoints',
  'list.every(x=>scope.allowed_axioms.includes(x))',
  'same(attempted,stageNames.slice(0,attempted.length)',
  'observedCompilers["before-native"].lean_identity,observedCompilers["after-native"].lean_identity',
  'same(si.context_before,r.context_before',
  'same(r.context_before,epoch',
  'require(!own(epoch,path)',
  'keys(after,[...Object.keys(epoch),path]',
  'same(r.context_after,epoch',
  'same(stages[String(sr.number-2).padStart(2,"0")+"-compile"].observed_axioms,r.observed_axioms',
  'if(e.terminal_outcome==="FAILURE")',
  'status:"OBSERVED_PARTIAL_OR_FAILED_NO_NEW_ADMISSION"',
  'full_component_admission:false',
  'keys(observedCompilers,["before-native","after-native"]',
  'same(a.final_context_records,finalEpoch',
  'same(a.current_stage_records,attempt.completed_stage_records',
  'same(fresh.full_statements,row.full_statements',
  'fresh.source_axiom_query_count===row.source_axiom_endpoints.length',
  'same(fresh.source_observed_axioms,stages[String(3*ti+1).padStart(2,"0")+"-compile"].observed_axioms',
  'checkCosts(a.native_costs,"Acceptance",true)',
  'attempt.failure===null',
  'same(attempt.accepted_fresh_modules,a.fresh_modules',
  'native_processes_executed_by_verifier:0'
 ])contains(v,needle,"preserved native receipt gate "+needle);
 contains(v,'keys(r, ["bytes","sha256","git_blob","device","inode","mode","size","mtime_ns","ctime_ns","links"]',"complete original lossless filesystem fingerprints");
 contains(v,'host_custody_or_archive_authenticated_by_this_verifier:false',"no artifact-authentication claim by native reader");
 const beforeFailure=v.indexOf('if(e.terminal_outcome==="FAILURE")');
 const success=v.indexOf('require(haveParent&&attempted.length===9');
 check(beforeFailure>0&&success>beforeFailure,"partial diagnostic returns before success branch");
 const tail=v.slice(success);
 for(const [field,n]of Object.entries({fresh_module_count:3,fresh_full_endpoint_count:6,fresh_explicit_arguments:27,fresh_source_compilations:3,fresh_same_object_replays:3,fresh_full_imported_audits:3,retained_parent_objects:1,retained_parent_context_files:2,final_context_objects:4,final_context_files:11}))contains(tail,field+":"+n,"exact full native acceptance count "+field);
 check(s.allowed_axioms.length===3&&s.allowed_axioms.includes("propext")&&s.allowed_axioms.includes("Classical.choice")&&s.allowed_axioms.includes("Quot.sound"),"same allowed standard axioms");
 contains(ci.controller.body,'self.export("required", "critical-ancestry3-foundation-validation.json")',"producer emits Foundation validation original");
 contains(ci.controller.body,'self.export("required", "critical-ancestry3-acceptance.json")',"producer emits whole acceptance original");
 contains(ci.controller.body,'self.export("required", "attempt-result.json")',"producer emits whole attempt original");
 contains(ci.controller.body,'self.export("stage", name)',"producer emits each six-member native stage");
 contains(ci.controller.body,'self.export("process", "compiler-" + phase)',"producer emits both complete compiler process bundles");
 contains(ci.controller.body,'self.export("emit", "compiler-" + phase + ".json")',"producer emits both compiler observations");
 contains(ci.controller.body,'for kind in ("compile", "replay", "audit"):',"producer retains exact compile/replay/audit triples");
});
section("builder_history_without_reexecution",()=>{
 const failure=json(input.historical_builder_failure,"preserved first builder failure","74356bc9992732c827d9ea4b9e3371c2cfd53af5");
 const order=json(input.historical_ordering_correction,"whole object-ordering source correction","6eb4775ee82b7729eab8725efe95e700f68f1d95");
 const token=json(input.historical_number_token_correction,"whole number-token source correction","a5b4039a3b05b6a1d89f3f3bce2250cf79d706d9");
 check(failure.current_actual_invocations===0,"builder failure did not invoke current actual verifier");
 check(failure.error==="Recovery378 controls: exact original decimal ceiling","reported builder-only decimal accessor failure retained");
 for(const [label,h] of [["object-ordering",order],["number-token",token]]){
   text(h.before,label+" whole before builder");text(h.after,label+" whole after builder");
   let x=h.before.body;
   for(let i=0;i<h.changes.length;i++){
     const ch=h.changes[i];check(x.split(ch.before).length-1===1,label+" exact unique before span "+i);
     x=x.replace(ch.before,ch.after);
   }
   same(x,h.after.body,label+" complete changed-builder equality");
   for(let i=h.changes.length-1;i>=0;i--){
     const ch=h.changes[i];check(x.split(ch.after).length-1===1,label+" exact unique inverse span "+i);
     x=x.replace(ch.after,ch.before);
   }
   same(x,h.before.body,label+" complete inverse restoration");
   check(h.actual_verifier_invocations===0,label+" no actual invocation");
 }
 same(order.after.body,token.before.body,"two builder correction stages join exactly");
 same(token.after.body,ci.builder.body,"final corrected builder is selected source");
 contains(ci.builder.body,'return x.source;',"selected builder accesses actual original decimal source");
 contains(v,'return x.source;',"actual reader uses lossless number source");
 contains(v,'const value=JSON.parse(w.body)',"pinned authored wrapper parsing remains distinct from original lossless parsing");
 check(idx.constructor_invocations===2&&idx.selected_constructor_successes===1,"recorded failed and selected successful construction kept distinct");
});
section("contract_recipe_publication_and_qualification",()=>{
 pin(contract.verifier,c.verifier.record,"contract exact selected verifier");pin(contract.input_template,c.template.record,"contract exact selected template");
 pin(recipe.verifier,c.verifier.record,"recipe exact selected verifier");pin(recipe.input_template,c.template.record,"recipe exact selected template");
 pin(contract.fixed_scope,ci.scope.record,"contract exact scope");pin(contract.fixed_controller,ci.controller.record,"contract exact controller");pin(contract.fixed_inactive,ci.inactive.record,"contract exact inactive");
 pin(contract.fixed_failure_authority,ci.prior_authority.record,"contract exact prior authority");
 same(contract.charged_prior,s.prior_native_costs,"contract exact prior charges");same(contract.cumulative_caps,s.native_group_caps,"contract same cumulative1200");
 same(contract.original_cost_tokens,{wall:"153.95206555099998",measured_child_cpu:"140.23218999999997"},"contract original cost strings");
 check(contract.charged_integers_are_measurements===false,"charged integers are not mislabeled measurements");
 same(contract.remaining_caps,{wall_seconds:1046,cpu_seconds:1059},"contract exact future remaining budget");
 check(contract.future_field_count===22&&contract.future_fields_all_null===true&&contract.raw_files_empty===true,"contract current output unbound");
 same(contract.future_fields,Object.keys(t.external_expected),"contract exact22 input roles/order");
 check(contract.native_scope.native_success_originals===67&&contract.native_scope.separate_binding_copy_originals===2&&contract.native_scope.modules===3&&contract.native_scope.full_endpoints===6&&contract.native_scope.explicit_arguments===27&&contract.native_scope.stages===9,"contract complete3/6/27/9/67+2 scope");
 same(contract.public_endpoints.map(r=>r.full_statements),s.targets.map(r=>r.full_statements),"contract all complete public statements");
 for(let i=0;i<3;i++){const row=contract.public_endpoints[i],target=s.targets[i];same(row.module,target.module,"contract exact module "+i);same(row.endpoints,target.endpoints,"contract exact endpoint set "+i);pin(row.source,target.source,"contract exact repaired source "+i);pin(row.audit,target.audit,"contract exact full audit "+i);check(row.prior_module_attempts===target.prior_native_attempts,"contract exact logical prior count "+i);}
 check(contract.current_carrier==="The physical whole new378 primary, not its virtual retained companion.","contract distinguishes physical primary and virtual historical companion");
 check(contract.actual_output_review===null&&contract.independent_source_review===null,"author pending review fields remain literal");
 for(const k of ["actual_invocations","old_actual_invocations","decoder_invocations","native_actions","provider_actions"])check(contract[k]===0,"contract zero "+k);
 same(recipe.operations,{actual_reader:0,old_reader:0,decoder:0,native:0,provider:0},"recipe no premature invocation");
 check(recipe.steps.length===5&&recipe.steps[3].includes("all22 external_expected")&&recipe.steps[3].includes("fixed source and historical failure wrapper unchanged"),"recipe permits only genuine current slots");
 const all=[c.verifier,c.template,input.output_contract,input.input_recipe,input.construction_input,input.construction,ci.builder,input.historical_builder_failure,input.historical_ordering_correction,input.historical_number_token_correction];
 check(idx.publication.files.length===10&&new Set(idx.publication.files.map(x=>x.path)).size===10,"all10 author publication rows plus index");
 for(const row of idx.publication.files){
   const hit=all.find(x=>norm(x.record).computed_git_blob===norm(row.record).computed_git_blob);
   check(!!hit,"complete published body is retained "+row.path);pin(hit.record,row.record,"exact author publication metadata "+row.path);
 }
 check(input.reviewer_disclosure.includes("authored the historical critical67 donor")&&input.reviewer_disclosure.includes("Root authored the selected recovery378"),"reviewer historical authorship disclosed");
});
return {
 schema:"p196-critical-ancestry3-recovery378-native-controls-independent-source-checks-v1",
 status:"PASS_SOURCE_ONLY_CURRENT_ACTUAL_INPUT_UNBOUND",
 selected:{verifier:norm(c.verifier.record),template:norm(c.template.record),controller:norm(ci.controller.record),scope:norm(ci.scope.record),inactive:norm(ci.inactive.record)},
 source_entry:"verifyCriticalAncestry3Recovery378Actual(input,U)",
 checks,check_count:checks.length,sections,
 whole_inverse_pairs:2,positioned_verifier_changes:15,
 native_scope:{modules:3,full_endpoints:6,explicit_arguments:27,stages:9,native_originals:67,separate_originals:2,external_NULL_fields:22,strict_contexts:[[1,2],[1,8],[4,11]]},
 charged_prior:{attempts:1,wall_seconds:154,cpu_seconds:141},
 original_cost_tokens:{wall_seconds:"153.95206555099998",measured_child_cpu_seconds:"140.23218999999997"},
 current_budget_after_prior:{wall_seconds:1046,cpu_seconds:1059},
 partial_output_can_receive_full_acceptance:false,current_actual_or_synthetic_invocations:0,
 donor_actual_invocations:0,builder_invocations:0,decoder_invocations:0,native_actions:0,provider_original_requests:0,archive_requests:0,ref_actions:0,old_source_gate_invocations:0,
 qualification:"Source-only independent delta review. Syntax construction did not invoke the actual reader. Existing actual/source/proof gates and Root construction assertions were not rerun. Future genuine external host authority, complete originals, a single current actual invocation and independent observed-data review remain required."
};
}

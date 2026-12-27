function buildRecovery385NativeActualControls(I,U) {
  "use strict";
  const require=(v,m)=>{if(!v)throw Error(m);};
  const rec=r=>({bytes:r.bytes,computed_git_blob:r.computed_git_blob??r.git_blob,sha256:r.sha256});
  const identity=s=>U.rawIdentity(U.utf8Encode(s,33554432));
  const auth=(w,p,label)=>{require(w&&typeof w.body==="string",label+" whole body");const r=identity(w.body);require(U.equalLosslessValues(r,rec(w.record)),label+" byte identity");if(p)require(r.computed_git_blob===p,label+" fixed pin");return r;};
  const old=I.donor,cur=I.current;
  auth(old.verifier,"92400fc6039ab48719b88249a80676694a5c2c09","donor native verifier");
  auth(old.template,"17ee5ee65895259c1e61bf220f4b5ca355e9bded","donor native template");
  auth(old.contract,"33d76b49aa348351ccc88529dddfd0f209a26322","donor native contract");
  auth(old.recipe,"67de37738664501a3384c56b5cfb2306f7fa4e01","donor native recipe");
  for(const[k,w]of Object.entries(cur))auth(w,null,"current "+k);
  auth(cur.authority385,"2185c8c4624c0083b922b849e1c0d425774fa139","final failed385 authority");
  const scope=JSON.parse(cur.native_scope.body),spec=JSON.parse(cur.host_spec.body),authority=JSON.parse(cur.authority385.body);
  const oldTemplate=JSON.parse(old.template.body),oldScope=JSON.parse(oldTemplate.fixed_scope.body);
  require(U.equalLosslessValues(scope.counts,oldScope.counts),"literal three/six/full27 scope counts");
  require(U.equalLosslessValues(scope.retry_history,oldScope.retry_history),"old378 history is literal");
  require(U.equalLosslessValues(scope.prior_native_costs,{attempts:2,wall_seconds:171,cpu_seconds:144}),"new cumulative2/171/144");
  require(U.equalLosslessValues(scope.native_group_caps,{wall_seconds:1200,cpu_seconds:1200}),"native caps fixed");
  require(scope.retry_history385&&typeof scope.retry_history385==="object","additive current retry history");
  require(U.equalLosslessValues(scope.retry_history385.previous_history,oldScope.retry_history),"additive history preserves the whole original378 block");
  require(U.equalLosslessValues(rec(scope.retry_history385.authority_record),rec(cur.authority385.record)),"new scope selects exact final385 authority");
  require(scope.targets[0].source.git_blob==="70753793a21b5387db94a3e9893a549d782b6ec3","exact repaired first source");
  require(U.equalLosslessValues(scope.targets.map(t=>t.full_statements),oldScope.targets.map(t=>t.full_statements)),"all public type/call/argument bodies literal");
  require(U.equalLosslessValues(scope.targets.map(t=>t.audit),oldScope.targets.map(t=>t.audit)),"all imported full audits literal");
  require(U.equalLosslessValues(scope.runtime,oldScope.runtime)&&U.equalLosslessValues(scope.limits,oldScope.limits),"R95 and finite limits literal");
  require(spec.schema==="p196-critical-ancestry3-recovery385-host-spec-v1"&&spec.root_authority_source_pending===false,"selected final outer385");
  for(const[k,n]of [["controller","native_controller"],["scope","native_scope"],["inactive_binding","native_inactive"]])
    require(U.equalLosslessValues(rec(spec.component[k]),rec(cur[n].record)),"literal selected native "+k);
  require(U.equalLosslessValues(rec(spec.parent.root_recovery_authority_record),rec(cur.authority385.record)),"current whole385 authority");
  require(authority.state==="ROOT_REVIEWED_FAILED_385_CUSTODY_NO_NATIVE_ADMISSION","genuine385 failed-native authority");
  let v=old.verifier.body;
  const stages=[];
  const replace=(before,after,label)=>{
    const p=v.indexOf(before);require(p>=0&&v.indexOf(before,p+1)<0,"unique change "+label);
    stages.push({label,position:p,old_text:before,new_text:after});v=v.slice(0,p)+after+v.slice(p+before.length);
  };
  const replaceAll=(before,after,label)=>{
    let p=v.indexOf(before),n=0;
    require(p>=0,"present change "+label);
    while(p>=0){stages.push({label:label+" "+(++n),position:p,old_text:before,new_text:after});v=v.slice(0,p)+after+v.slice(p+before.length);p=v.indexOf(before,p+after.length);}
  };
  const replaceLine=(needle,after,label)=>{
    const line=v.split("\n").find(x=>x.includes(needle));require(line,"line "+label);replace(line,after,label);
  };
  const pinLiteral=r=>JSON.stringify(rec(r));
  replace("function verifyCriticalAncestry3Recovery382Actual(input, U) {","function verifyCriticalAncestry3Recovery385Actual(input, U) {","entry");
  replaceAll('"p196-critical-ancestry3-recovery382-actual-input-v1"','"p196-critical-ancestry3-recovery385-actual-input-v1"',"input schema");
  replaceAll('"p196-critical-ancestry3-recovery382-original-data-verification-v1"','"p196-critical-ancestry3-recovery385-original-data-verification-v1"',"result schema");
  replaceLine('pinned(input.fixed_scope.record,','  pinned(input.fixed_scope.record,'+pinLiteral(cur.native_scope.record)+',"frozen repaired ancestry3 scope");',"scope pin");
  replace('require(row.prior_native_attempts===[1,0,0][ti]&&row.source_native_acceptance===null,"One failed first-module attempt; no invented selected-source acceptance");','require(row.prior_native_attempts===[2,0,0][ti]&&row.source_native_acceptance===null,"Two failed first-module attempts; no invented selected-source acceptance");',"logical prior target attempt count");
  replace('same(prior,{attempts:1,wall_seconds:154,cpu_seconds:141},"Conservative charged prior from genuine failed378 attempt");','same(prior,{attempts:2,wall_seconds:171,cpu_seconds:144},"Conservative cumulative charges from genuine failed378 and failed385");\n  const prior378={attempts:1,wall_seconds:154,cpu_seconds:141};',"cumulative prior and literal old378 block");
  replace('same(failureAuthority.charged_prior_native_costs,prior,"Same conservative charges");','same(failureAuthority.charged_prior_native_costs,prior378,"Historical378 conservative charges remain literal");',"historical authority charge");
  const insertedHistory=`  const retry385Authority=authored(input.fixed_recovery385_authority,${pinLiteral(cur.authority385.record)},"genuine failed385 native/custody authority");
  require(retry385Authority.schema==="p196-critical-ancestry3-recovery385-root-authority-v1"&&retry385Authority.state==="ROOT_REVIEWED_FAILED_385_CUSTODY_NO_NATIVE_ADMISSION","Exact final385 failure authority");
  const retry385Root=authored(retry385Authority.originals.root_failure_review,retry385Authority.root_failure_review_record,"genuine Root385 diagnostic");
  const retry385Peer=authored(retry385Authority.originals.independent_failure_review,retry385Authority.independent_failure_review_record,"genuine independent385 diagnostic");
  require(retry385Root.status==="GENUINE_FIRST_MODULE_OMEGA_FAILURE_NO_NEW_ADMISSION"&&retry385Peer.status==="INDEPENDENT_VALIDATED_ACTUAL385_FIRST_COMPILE_FAILURE_CUSTODY_ONLY_NO_NEW_ADMISSION","Both prior385 authorities reject new proof credit");
  same(retry385Root.execution,retry385Authority.execution,"Root385 actual execution");
  same(retry385Peer.execution,retry385Authority.execution,"Peer385 actual execution");
  require(retry385Authority.failed_source==="b2ed91291823b22dc8068c14bb5c4e02bb35d2ec"&&retry385Authority.failed_stage==="01-compile","Exact genuine prior failed source and stage");
  same(retry385Authority.previous_charged_native_costs,prior378,"Previous378 charge retained once");
  same(retry385Authority.current_charged_native_costs,{attempts:1,wall_seconds:17,cpu_seconds:3},"Exact385 positive-decimal ceilings");
  same(retry385Authority.charged_prior_native_costs,prior,"New cumulative native charges");
  same(retry385Authority.native_group_caps,budget,"Same1200 native cap");
  same(retry385Authority.remaining_native_budget,{wall_seconds:1029,cpu_seconds:1056},"Exact remaining native allowances");
  pinned(retry385Authority.retained378_authority_record,input.fixed_prior_failure_authority.record,"Old378 authority remains separately bound");
  const failed385Attempt=hashText(retry385Authority.originals.attempt_result.body,retry385Authority.originals.attempt_result.record,"genuine385 whole native attempt").value;
  pinned(retry385Authority.originals.attempt_result.record,retry385Authority.native_original_records["attempt-result.json"],"Original385 attempt record join");
  require(failed385Attempt.status==="FAILED_NO_FULL_ANCESTRY3_ACCEPTANCE"&&failed385Attempt.last_started_stage==="01-compile","Prior385 failed first compilation");
  same(failed385Attempt.accepted_fresh_modules,{},"Prior385 accepted no module");
  same(failed385Attempt.present_fresh_objects,{},"Prior385 produced no accepted or partial object");
  same(failed385Attempt.prior_native_costs,prior378,"Prior385 inherited the original378 charge");
  require(numericLexeme(failed385Attempt.native_costs.current_wall_seconds)==="16.754325733"&&numericLexeme(failed385Attempt.native_costs.current_measured_child_cpu_seconds)==="2.8510519999999997","Genuine385 measurement tokens are unchanged");
  require(cmp(failed385Attempt.native_costs.current_wall_seconds,16)>0&&cmp(failed385Attempt.native_costs.current_wall_seconds,17)<=0&&cmp(failed385Attempt.native_costs.current_measured_child_cpu_seconds,2)>0&&cmp(failed385Attempt.native_costs.current_measured_child_cpu_seconds,3)<=0,"Current385 charges are exact conservative ceilings");
  require(prior.attempts===prior378.attempts+1&&prior.wall_seconds===prior378.wall_seconds+17&&prior.cpu_seconds===prior378.cpu_seconds+3,"No cost or attempt reset");
  require(retry385Authority.native_admission===false&&retry385Authority.new_proof_credit===0&&retry385Authority.new_project_object_credit===0,"Historical385 grants no native acceptance");
  require(obj(scope.retry_history385),"Missing additive native retry385 history");
  pinned(scope.retry_history385.authority_record,input.fixed_recovery385_authority.record,"Scope selects exact final385 authority");
  pinned(scope.retry_history385.root_review_record,retry385Authority.root_failure_review_record,"Scope selects exact original385 Root review");
  pinned(scope.retry_history385.peer_review_record,retry385Authority.independent_failure_review_record,"Scope selects exact original385 independent review");
  same(scope.retry_history385.previous_history,scope.retry_history,"Whole old378 history retained literally");
  same(scope.retry_history385.execution,retry385Authority.execution,"Native history binds genuine385 execution");
  same(scope.retry_history385.measured_cost_lexemes,retry385Authority.measured_cost_lexemes,"Native history preserves exact385 measurement tokens");
  same(scope.retry_history385.previous_charged_native_costs,prior378,"Native history retains old378 charge once");
  same(scope.retry_history385.current_charged_native_costs,retry385Authority.current_charged_native_costs,"Native history retains current385 ceiling charge");
  same(scope.retry_history385.charged_prior_native_costs,prior,"Native history exact cumulative charge");
  same(scope.retry_history385.remaining_native_budget,retry385Authority.remaining_native_budget,"Native history exact remaining allowance");
  require(scope.retry_history385.selected_source_native_acceptance===null&&scope.retry_history385.old_failed_objects_installed===false,"New selected source remains unadmitted and failed objects stay excluded");
  pass("Genuine failed385 original costs and Root/peer bind cumulative2/171/144 without resetting378");
`;
  replace('  const checkPriorReceipt=(r,label)=>{',insertedHistory+'  const checkPriorReceipt=(r,label)=>{',"new native history block");
  replace('same(r.prior_native_history,scope.retry_history,label+" exact retained failed378 history");','same(r.prior_native_history,scope.retry_history,label+" exact retained failed378 history");\n    same(r.current_retry_native_history,scope.retry_history385,label+" additive genuine385 retry history");',"receipt additive history");
  replace('require(r.prior_wall_seconds===154&&r.prior_cpu_seconds===141&&r.wall_cap_seconds===1200&&r.cpu_cap_seconds===1200,label+" exact prior/caps");','require(r.prior_wall_seconds===171&&r.prior_cpu_seconds===144&&r.wall_cap_seconds===1200&&r.cpu_cap_seconds===1200,label+" exact prior/caps");',"receipt charged budgets");
  replaceLine('pinned(input.fixed_binding_template.record,','  pinned(input.fixed_binding_template.record,'+pinLiteral(cur.native_inactive.record)+',"Fixed repaired ancestry3 inactive template");',"native inactive pin");
  const begin='  const recoverySpec=authored(input.fixed_recovery382_host_spec,';
  const end='  pass("Genuine failed382 custody is distinct from charged failed378 native history");';
  const start=v.indexOf(begin),last=v.indexOf(end,start);
  require(start>=0&&last>=start,"old custody block");
  const oldBlock=v.slice(start,last+end.length);
  const custodyBlock=`  const retained382Spec=authored(input.fixed_recovery382_host_spec,${pinLiteral(oldTemplate.fixed_recovery382_host_spec.record)},"historical recovery382 host spec");
  const retained382Authority=authored(input.fixed_recovery382_authority,${pinLiteral(oldTemplate.fixed_recovery382_authority.record)},"historical failed382 custody authority");
  const recoverySpec=authored(input.fixed_recovery385_host_spec,${pinLiteral(cur.host_spec.record)},"fixed recovery385 host spec");
  const recoveryAuthority=retry385Authority;
  require(recoverySpec.schema==="p196-critical-ancestry3-recovery385-host-spec-v1"&&recoverySpec.root_authority_source_pending===false,"Bound literal recovery385 producer");
  const custodyParent=recoverySpec.parent,virtual382=recoverySpec.retained382,virtual378=recoverySpec.retained378,virtual376=recoverySpec.retained_companion;
  pinned(recoverySpec.component.controller,${pinLiteral(cur.native_controller.record)},"Repaired native source through recovery385");
  pinned(recoverySpec.component.scope,input.fixed_scope.record,"Exact repaired native scope");
  pinned(recoverySpec.component.inactive_binding,input.fixed_binding_template.record,"Exact repaired native inactive binding");
  same(recoverySpec.native_limits,scope.limits,"Same native limit table");
  same(recoverySpec.native_group_caps,budget,"Same cumulative1200 group");
  same(recoverySpec.native_prior_debits,prior,"Exact cumulative2/171/144 native prior");
  same(recoverySpec.runtime,scope.runtime,"Same R95 runtime");
  pinned(input.fixed_recovery385_authority.record,custodyParent.root_recovery_authority_record,"Producer selects whole385 failure authority");
  const failed385Execution=Object.fromEntries(["source_commit","base_commit","run_id","job_id","attempt"].map(k=>[k,custodyParent[k]]));
  failed385Execution.terminal_outcome="FAILURE";
  same(recoveryAuthority.execution,failed385Execution,"Exact original385 failed native execution");
  same(recoveryAuthority.artifact,{...custodyParent.artifact,name:custodyParent.artifact_name},"Exact physical385 archive authority");
  pinned(recoveryAuthority.primary_binding_record,custodyParent.primary_binding_record,"Original385 primary binding");
  pinned(recoveryAuthority.root_failure_review_record,custodyParent.root_failure_review_record,"Root385 failure authority");
  pinned(recoveryAuthority.independent_failure_review_record,custodyParent.independent_failure_review_record,"Independent385 failure authority");
  pinned(recoveryAuthority.retained382_authority,input.fixed_recovery382_authority.record,"Retained382 authority remains literal");
  require(recoveryAuthority.retained382_artifact_id===virtual382.artifact.id&&recoveryAuthority.retained382_record.bytes===virtual382.artifact.bytes&&recoveryAuthority.retained382_record.sha256===virtual382.artifact.sha256,"Virtual382 exact artifact descriptor");
  same(recoveryAuthority.retained382_member,recoverySpec.current_parent_producer.whole_retained382_member,"Exact retained382 member role");
  require(recoveryAuthority.current_primary_body_held===false&&recoveryAuthority.primary_binding_body_held===false&&recoveryAuthority.host_result_body_held===false,"Historical385 source authority does not invent output bodies");
  require(retained382Authority.schema==="p196-critical-ancestry3-recovery382-root-authority-v1"&&retained382Authority.state==="ROOT_REVIEWED_FAILED_382_CUSTODY_NO_NEW_NATIVE_ATTEMPT","Retained382 remains custody-only");
  pinned(input.fixed_recovery382_authority.record,virtual382.root_recovery_authority_record,"Virtual382 source authority");
  const failed382Execution=Object.fromEntries(["source_commit","base_commit","run_id","job_id","attempt"].map(k=>[k,virtual382[k]]));
  failed382Execution.terminal_outcome="FAILURE";
  same(retained382Authority.execution,failed382Execution,"Retained382 exact execution");
  same(retained382Authority.artifact,{...virtual382.artifact,name:virtual382.artifact_name},"Retained382 archive authority");
  pinned(retained382Authority.primary_binding_record,virtual382.primary_binding_record,"Retained382 original primary binding");
  same(retained382Authority.retained378_artifact,virtual378.artifact,"Retained378 exact virtual artifact");
  pinned(retained382Authority.retained378_binding_record,virtual378.primary_binding_record,"Retained378 original binding");
  same(retained382Authority.retained378_member,recoverySpec.retained382_producer.whole_retained378_member,"Exact retained378 nested member role");
  same(retained382Authority.prior_native_costs,prior378,"Pre-native382 did not reset or add a native charge");
  same(retained382Spec.parent.artifact,virtual382.artifact,"Literal historical382 spec parent identity");
  require(retained382Authority.new_native_attempts===0&&retained382Authority.new_native_attempt_qualification==="SOURCE_ORDER_DEDUCTION_NOT_MEASURED_COUNTER"&&retained382Authority.native_admission===false,"Pre-native382 source deduction remains distinct from genuine385 native failure");
  pass("Physical385 and virtual382/378/376 preserve exact failure custody and separate native charges");`;
  replace(oldBlock,custodyBlock,"current physical385 plus preserved virtual382 history");
  replaceLine('pinned(e.host_controller_record,','  pinned(e.host_controller_record,'+pinLiteral(cur.host_source.record)+',"Exact reviewed recovery385 outer producer");',"outer producer pin");
  replace('Original failed382 cannot be the new native execution','Original failed385 cannot be the new native execution',"current execution distinction");
  replace('Recovery382 current workflow','Recovery385 current workflow',"workflow role");
  replace('Recovery382 current native job key','Recovery385 current native job key',"job role");
  replace('binding.current_native_prior_attempts===1,"No provider or accepted-dependency native work; one recorded prior failure"','binding.current_native_prior_attempts===2,"No provider or accepted-dependency native work; two recorded prior failures"',"binding attempt count");
  replaceLine('pinned(binding.controller_record,','  pinned(binding.controller_record,'+pinLiteral(cur.native_controller.record)+',"Selected repaired ancestry3 controller");',"materialized native pin");
  replace('Externally authenticated physical whole382 primary','Externally authenticated physical whole385 primary',"current physical role");
  replace('Current copy consumes only the new382 primary descriptor','Current copy consumes only the new385 primary descriptor',"current archive descriptor");
  replace('Exact physical whole382 custody path','Exact physical whole385 custody path',"current custody path");
  replace('copy.current_native_prior_attempts===1,"Copy retains one historical failed ancestry attempt"','copy.current_native_prior_attempts===2,"Copy retains both historical failed ancestry attempts"',"copy attempts");
  const copyLine=v.split("\n").find(l=>l.trim().startsWith('keys(copy,'));
  require(copyLine,"copy closed field list");
  const copyBefore=JSON.parse(copyLine.slice(copyLine.indexOf("[")).slice(0,copyLine.lastIndexOf("]")-copyLine.indexOf("[")+1));
  require(copyBefore.length===39,"literal donor39 fields");
  const copyFields=[...copyBefore,"retained382_record","retained382_primary_binding_record","retained382_recovery_authority_record","retained382_virtual"];
  replace(copyLine,'  keys(copy,'+JSON.stringify(copyFields)+',"Literal recovery385 Foundation-copy fields");',"copy exact43 fields");
  replace('pinned(copy.current_recovery_authority_record,input.fixed_recovery382_authority.record,"Copy binds current382 custody authority");','pinned(copy.current_recovery_authority_record,input.fixed_recovery385_authority.record,"Copy binds current385 native/custody authority");',"copy new authority");
  replace('Copy binds original382 primary inventory','Copy binds original385 primary inventory',"copy new primary binding");
  replace('  pin(copy.retained378_record);',`  pinned(copy.retained382_record,recoveryAuthority.retained382_record,"Exact virtual retained382 archive");
  require(copy.retained382_record.bytes===virtual382.artifact.bytes&&copy.retained382_record.sha256===virtual382.artifact.sha256&&copy.retained382_virtual===true,"Closed382 is exact virtual provenance");
  pinned(copy.retained382_primary_binding_record,virtual382.primary_binding_record,"Exact retained382 original binding");
  pinned(copy.retained382_recovery_authority_record,input.fixed_recovery382_authority.record,"Exact retained382 custody-only authority");
  pin(copy.retained378_record);`,"copy virtual382 quartet");
  replace('Copy joins physical382 and virtual378/376 originals without new native debit or old endpoint credit','Copy joins physical385 and virtual382/378/376 originals with exact cumulative2/171/144 and no old endpoint credit',"copy qualification");
  replace('recovery382_host_spec_record:pin(input.fixed_recovery382_host_spec.record),recovery382_authority_record:pin(input.fixed_recovery382_authority.record),','recovery382_host_spec_record:pin(input.fixed_recovery382_host_spec.record),recovery382_authority_record:pin(input.fixed_recovery382_authority.record),\n    recovery385_host_spec_record:pin(input.fixed_recovery385_host_spec.record),recovery385_authority_record:pin(input.fixed_recovery385_authority.record),\n    genuine_failed385_execution:failed385Execution,failed385_current_measured_cost_lexemes:retry385Authority.measured_cost_lexemes,\n    failed385_current_conservative_debit:retry385Authority.current_charged_native_costs,\n    retained382_record:pin(copy.retained382_record),retained382_virtual:true,',"result additive provenance and cost");
  const verifierRecord=identity(v);
  const template=JSON.parse(old.template.body);
  template.schema="p196-critical-ancestry3-recovery385-actual-input-v1";
  template.status="SOURCE_ONLY_CURRENT_EXECUTION_NULL";
  template.fixed_scope={record:rec(cur.native_scope.record),body:cur.native_scope.body};
  template.fixed_binding_template={record:rec(cur.native_inactive.record),body:cur.native_inactive.body};
  template.fixed_recovery385_host_spec={record:rec(cur.host_spec.record),body:cur.host_spec.body};
  template.fixed_recovery385_authority={record:rec(cur.authority385.record),body:cur.authority385.body};
  template.source_verifier=verifierRecord;
  template.source_entry="verifyCriticalAncestry3Recovery385Actual";
  template.qualification="Source-only recovery385 reader. Genuine378 and385 native failure charges remain cumulative2/171/144; source-order-only382 stays separate. The future current physical carrier is original385, with382/378/376 retained virtually. All22 current externals remain NULL and raw_files is empty; no actual or synthetic fixture was invoked.";
  require(Object.keys(template.external_expected).length===22&&Object.values(template.external_expected).every(x=>x===null)&&Object.keys(template.raw_files).length===0,"future22 NULL raw{}");
  const templateBody=JSON.stringify(template,null,2)+"\n",templateRecord=identity(templateBody);
  const contract=JSON.parse(old.contract.body);
  contract.schema="p196-critical-ancestry3-recovery385-native-actual-contract-v1";
  contract.status="SOURCE_ONLY_CURRENT_EXECUTION_NULL";
  contract.verifier=verifierRecord;contract.input_template=templateRecord;contract.entry="verifyCriticalAncestry3Recovery385Actual(input,U)";
  contract.fixed_scope=rec(cur.native_scope.record);contract.fixed_controller=rec(cur.native_controller.record);contract.fixed_inactive=rec(cur.native_inactive.record);
  contract.public_endpoints=scope.targets.map((t,i)=>({...contract.public_endpoints[i],source:t.source,audit:t.audit,prior_module_attempts:t.prior_native_attempts,...(Object.prototype.hasOwnProperty.call(t,"selected_source_native_attempts")?{selected_source_native_attempts:t.selected_source_native_attempts}:{})}));
  contract.charged_prior={attempts:2,wall_seconds:171,cpu_seconds:144};
  contract.original_cost_tokens={failed378:{wall_seconds:"153.95206555099998",measured_child_cpu_seconds:"140.23218999999997"},failed385:{wall_seconds:"16.754325733",measured_child_cpu_seconds:"2.8510519999999997"}};
  contract.remaining_caps={wall_seconds:1029,cpu_seconds:1056};
  contract.receipt_history={prior_native_history:"Literal scope.retry_history from378",current_retry_native_history:"Literal additive scope.retry_history385",prior_native_costs:"Cumulative2/171/144",native_group_caps:{wall_seconds:1200,cpu_seconds:1200},charged_integers_are_measurements:false};
  contract.reviewed_donor_source_peer=I.donor_source_peer;
  contract.unchanged_donor={verifier:rec(old.verifier.record),template:rec(old.template.record),old_actual_or_source_gates_reinvoked:0};
  contract.recovery_outer_producer=rec(cur.host_source.record);contract.recovery_host_spec=rec(cur.host_spec.record);
  contract.recovery385_authority=rec(cur.authority385.record);
  contract.retained382_host_spec=rec(oldTemplate.fixed_recovery382_host_spec.record);
  contract.current_carrier={role:"CURRENT_PHYSICAL385_PRIMARY",artifact:spec.parent.artifact,whole_current_carrier_path:"Root-bound future original/"+spec.paths.archive.split("/").pop(),virtual_ancestors:[382,378,376],provider_requests_by_verifier:0};
  contract.fixed_custody_parent=spec.parent;
  contract.copy_original_fields=copyFields;contract.copy_original_field_count=43;
  contract.current_failed385_native_history={source:authority.failed_source,stage:authority.failed_stage,Root:authority.root_failure_review_record,peer:authority.independent_failure_review_record,current_charge:authority.current_charged_native_costs,prior_charge:authority.previous_charged_native_costs,cumulative_charge:authority.charged_prior_native_costs,new_admission:false};
  contract.failed382_qualification={role:"VIRTUAL_CUSTODY_ONLY",new_native_attempts:0,qualification:"SOURCE_ORDER_DEDUCTION_NOT_MEASURED_COUNTER",measured_counter:null,extra_charge_applied:false};
  contract.preserved_native_semantics=[
    "All native process, lossless-token, context, axiom and same-object replay checks remain literal outside the bounded provenance/history changes.",
    "Current native evidence is absent. Fixed bodies describe genuine failed378 native costs, source-order-only failed382 custody, and genuine failed385 native costs.",
    "The historical378 prior_native_history remains literal. The additive current_retry_native_history binds exact385 originals and the cumulative2/171/144 ceiling charge."
  ];
  contract.future_fields=Object.keys(template.external_expected);contract.future_field_count=22;contract.future_fields_all_null=true;contract.raw_files_empty=true;
  const contractBody=JSON.stringify(contract,null,2)+"\n",contractRecord=identity(contractBody);
  const recipe=JSON.parse(old.recipe.body);
  recipe.schema="p196-critical-ancestry3-recovery385-native-actual-input-recipe-v1";
  recipe.input_template=templateRecord;recipe.verifier=verifierRecord;recipe.entry="verifyCriticalAncestry3Recovery385Actual(input,U)";
  recipe.fixed_outer_custody=[rec(cur.host_spec.record),rec(cur.authority385.record),rec(oldTemplate.fixed_recovery382_host_spec.record),rec(oldTemplate.fixed_recovery382_authority.record)];
  recipe.steps=[
    "Use only Root-supplied genuine new terminal metadata, saved original LOG and the separately reviewed recovery385 outer result. This native reader has no I/O.",
    "Keep67 native originals separate from the two unchanged ANCESTRY3_HOST_BINDING originals. The generic and separate decoder protocols are unchanged; no decoder is invoked during source preparation.",
    "Authenticate the future physical385 carrier and exact virtual382/378/376 provenance through the outer gate. Native copy receipt has exactly43 fields, adding only the four retained382 fields to the previous39.",
    "Copy this exact NULL template and fill only the22 external_expected slots plus raw_files from genuine current outputs. Preserve every fixed authority body, historical378 history, custody-only382 records and additive385 native history.",
    "Set current_carrier_expected to the exact whole385 record observed by the outer verifier. Supply both full binding/copy originals, all three real materialization paths and the exact saved current outer-review identity.",
    "Complete admission requires all nine genuine passing stages, both compiler observations,67 native originals and strict Foundation1/2→1/8→4/11 epochs. Partial failures provide diagnostics only.",
    "The native group remains1200 wall/CPU with prior attempts2/wall171/CPU144. Original378 tokens and385 tokens remain distinct; current integer ceilings17/3 are conservative debits. No closed382/378/376 endpoint is reopened."
  ];
  const recipeBody=JSON.stringify(recipe,null,2)+"\n",recipeRecord=identity(recipeBody);
  const outputs={verifier:{record:verifierRecord,body:v},template:{record:templateRecord,body:templateBody},contract:{record:contractRecord,body:contractBody},recipe:{record:recipeRecord,body:recipeBody}};
  const pairs=Object.entries(outputs).map(([name,w])=>({name,before:{record:rec(old[name].record),body:old[name].body},after:w,stages:name==="verifier"?stages:[{label:"complete exact "+name+" replacement",position:0,old_text:old[name].body,new_text:w.body}]}));
  for(const pair of pairs){
    let forward=pair.before.body;
    for(const s of pair.stages){require(forward.slice(s.position,s.position+s.old_text.length)===s.old_text,"forward "+pair.name);forward=forward.slice(0,s.position)+s.new_text+forward.slice(s.position+s.old_text.length);}
    require(forward===pair.after.body,"whole forward "+pair.name);
    let backward=pair.after.body;
    for(const s of [...pair.stages].reverse()){require(backward.slice(s.position,s.position+s.new_text.length)===s.new_text,"inverse "+pair.name);backward=backward.slice(0,s.position)+s.old_text+backward.slice(s.position+s.new_text.length);}
    require(backward===pair.before.body,"whole inverse "+pair.name);
  }
  return{schema:"p196-critical-ancestry3-recovery385-native-controls-construction-v1",outputs,inverse:{schema:"p196-critical-ancestry3-recovery385-native-controls-full-inverse-v1",pairs,pair_count:4,stage_count:pairs.reduce((n,p)=>n+p.stages.length,0),all_before_after_bodies:true,forward_and_inverse_exact:true},copy_fields:copyFields,operations:{actual_reader_invocations:0,decoder_invocations:0,native:0,provider:0,ref:0},builder_invocations:1};
}

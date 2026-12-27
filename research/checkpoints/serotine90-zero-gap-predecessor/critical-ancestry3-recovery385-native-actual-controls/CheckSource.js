function checkRecovery385NativeActualControlsSource(I,U) {
  "use strict";
  const checks=[],require=(v,m)=>{if(!v)throw Error(m);checks.push(m);};
  const equal=(a,b,m)=>require(U.equalLosslessValues(a,b),m);
  const norm=r=>({bytes:r.bytes,computed_git_blob:r.computed_git_blob??r.git_blob,sha256:r.sha256});
  const identity=s=>U.rawIdentity(U.utf8Encode(s,33554432));
  const auth=(w,p,label)=>{
    require(w&&typeof w.body==="string"&&w.record,label+" whole body");
    const record=identity(w.body);equal(record,norm(w.record),label+" exact UTF-8/Git/SHA");
    if(p)require(record.computed_git_blob===p,label+" fixed Git");
    return record;
  };
  const part=(s,start,end,label)=>{
    const p=s.indexOf(start),q=s.indexOf(end,p+start.length);
    require(p>=0&&q>p&&s.indexOf(start,p+1)<0,label+" unique source boundaries");
    return s.slice(p,q);
  };
  const has=(s,t,label)=>require(s.includes(t),label);
  const not=(s,t,label)=>require(!s.includes(t),label);
  const authored=w=>JSON.parse(w.body);
  const old=I.donor,cur=I.current,selected=I.selected;
  const donorPins={verifier:"92400fc6039ab48719b88249a80676694a5c2c09",template:"17ee5ee65895259c1e61bf220f4b5ca355e9bded",contract:"33d76b49aa348351ccc88529dddfd0f209a26322",recipe:"67de37738664501a3384c56b5cfb2306f7fa4e01"};
  for(const[name,p]of Object.entries(donorPins))auth(old[name],p,"complete donor "+name);
  for(const[name,w]of Object.entries(cur))auth(w,null,"selected producer "+name);
  for(const[name,w]of Object.entries(selected))auth(w,null,"selected actual-control "+name);
  for(const[name,w]of Object.entries(I.source_authorities??{}))auth(w,null,"frozen source authority "+name);
  auth(cur.native_controller,"376eda641705c9bbc5036f77544311f4a6c11a68","exact385 component");
  auth(cur.native_scope,"a52234ceac304b6dfc28ec571af82e3aad8d379b","exact385 scope");
  auth(cur.native_inactive,"4e60750cb4f79e913748699daa80479d6efc93b2","exact385 inactive template");
  auth(cur.authority385,"2185c8c4624c0083b922b849e1c0d425774fa139","whole final385 failure authority");
  auth(I.donor_source_peer,"daf015a05e1f234971c40c0ef5888b6d9cca966b","reviewed native289 donor peer");
  auth(I.builder,null,"saved construction builder");
  auth(I.inverse,null,"complete source inverse");
  auth(I.builder_amendment,null,"pre-invocation builder amendment");
  auth(I.invocation_history,null,"bounded construction invocation history");
  const iv=authored(I.inverse),history=authored(I.invocation_history),amendment=authored(I.builder_amendment);
  require(iv.schema==="p196-critical-ancestry3-recovery385-native-controls-full-inverse-v1"&&iv.pair_count===4&&iv.pairs.length===4,"exact four complete inverse pairs");
  equal(iv.pairs.map(p=>p.name).sort(),["contract","recipe","template","verifier"],"only four native-control artifacts changed");
  let stageCount=0;
  for(const pair of iv.pairs){
    equal(pair.before.body,old[pair.name].body,pair.name+" complete donor body");
    equal(pair.after.body,selected[pair.name].body,pair.name+" complete selected body");
    auth(pair.before,null,pair.name+" inverse before");auth(pair.after,null,pair.name+" inverse after");
    let s=pair.before.body;
    for(const[d,change]of pair.stages.entries()){
      require(Number.isSafeInteger(change.position)&&change.position>=0,pair.name+" forward positioned span "+d);
      require(s.slice(change.position,change.position+change.old_text.length)===change.old_text,pair.name+" exact forward old span "+d);
      s=s.slice(0,change.position)+change.new_text+s.slice(change.position+change.old_text.length);stageCount++;
    }
    equal(s,pair.after.body,pair.name+" complete forward equality");
    for(const[d,change]of [...pair.stages].reverse().entries()){
      require(s.slice(change.position,change.position+change.new_text.length)===change.new_text,pair.name+" exact reverse new span "+d);
      s=s.slice(0,change.position)+change.old_text+s.slice(change.position+change.new_text.length);
    }
    equal(s,pair.before.body,pair.name+" complete reverse equality");
  }
  require(stageCount===iv.stage_count&&iv.all_before_after_bodies===true&&iv.forward_and_inverse_exact===true,"all source spans and complete inverse totals");
  auth(amendment.before,"42f75d5e78d248f2ad132319221996705def69c1","initial uninvoked builder");
  auth(amendment.after,null,"selected pre-invocation builder");
  equal(amendment.after.body,I.builder.body,"amended builder exact selected source");
  require(amendment.old_builder_invocations===0&&amendment.new_builder_invocations===0,"pre-invocation amendment did not execute a builder");
  let amend=amendment.before.body;
  for(const[d,c]of amendment.changes.entries()){
    require(amend.slice(c.position,c.position+c.old_text.length)===c.old_text,"pre-invocation builder old span "+d);
    amend=amend.slice(0,c.position)+c.new_text+amend.slice(c.position+c.old_text.length);
  }
  equal(amend,amendment.after.body,"whole builder amendment exact");
  require(history.schema==="p196-critical-ancestry3-recovery385-native-controls-invocation-history-v1","honest invocation history schema");
  require(history.actual_reader_invocations===0&&history.old_actual_reader_invocations===0&&history.decoder_invocations===0&&history.native_actions===0&&history.provider_original_actions===0&&history.ref_actions===0,"no actual/native/provider/original/decoder/ref work");
  require(Array.isArray(history.builder_attempts)&&history.builder_attempts.length>=1,"all actual builder attempts recorded");
  require(history.builder_attempts.filter(a=>a.outcome==="PASS").length===1,"one successful source construction");
  const v=selected.verifier.body,ov=old.verifier.body,t=authored(selected.template),ot=authored(old.template),contract=authored(selected.contract),recipe=authored(selected.recipe);
  Function(v);Function(I.builder.body);
  require(true,"selected reader and builder are syntactically constructible, neither actual function invoked");
  require(t.schema==="p196-critical-ancestry3-recovery385-actual-input-v1"&&t.source_entry==="verifyCriticalAncestry3Recovery385Actual","new native input schema and entry");
  equal(norm(t.source_verifier),norm(selected.verifier.record),"template binds selected reader");
  require(Object.keys(t.external_expected).length===22&&Object.values(t.external_expected).every(x=>x===null),"all22 current external slots NULL");
  equal(Object.keys(t.external_expected).sort(),Object.keys(ot.external_expected).sort(),"current external shape unchanged");
  equal(t.raw_files,{},"no current raw originals or fixture");
  for(const k of ["fixed_foundation_authority","fixed_admitted25_root","fixed_admitted25_peer","fixed_prior_failure_authority","fixed_prior_failure_root","fixed_prior_failure_peer","fixed_recovery382_host_spec","fixed_recovery382_authority"])
    equal(t[k],ot[k],"literal retained full authority "+k);
  for(const[k,name]of [["fixed_scope","native_scope"],["fixed_binding_template","native_inactive"],["fixed_recovery385_host_spec","host_spec"],["fixed_recovery385_authority","authority385"]]){
    equal(t[k].body,cur[name].body,"complete selected fixed body "+k);
    equal(norm(t[k].record),norm(cur[name].record),"selected fixed identity "+k);
    has(v,cur[name].record.computed_git_blob,"reader pins selected "+name);
  }
  has(v,cur.host_source.record.computed_git_blob,"reader pins exact current outer producer");
  const scope=authored(cur.native_scope),oldScope=JSON.parse(ot.fixed_scope.body),spec=authored(cur.host_spec),a=authored(cur.authority385);
  equal(scope.counts,oldScope.counts,"all3/6/27/9 context counts unchanged");
  require(scope.targets.length===3,"three targets only");
  equal(scope.targets.map(t=>t.full_statements.map(s=>s.explicit_arguments)),[[6,6],[5,5,0],[5]],"all six complete explicit callers including full0");
  equal(scope.targets.map(t=>t.full_statements),oldScope.targets.map(t=>t.full_statements),"all full theorem/audit headers and argument orders unchanged");
  equal(scope.targets.map(t=>t.audit),oldScope.targets.map(t=>t.audit),"all complete imported audit records unchanged");
  equal(scope.targets.map(t=>t.imports),oldScope.targets.map(t=>t.imports),"same direct dependency order");
  equal(scope.targets.map(t=>t.prior_native_attempts),[2,0,0],"logical module attempt history2/0/0");
  require(scope.targets[0].selected_source_native_attempts===0&&scope.targets[1].selected_source_native_attempts===0&&scope.targets[2].prior_native_attempts===0,"selected repaired source unattempted and untouched later targets unattempted");
  require(scope.targets[0].source.git_blob==="70753793a21b5387db94a3e9893a549d782b6ec3","only current first source repaired707537");
  for(let i=1;i<3;i++)equal(scope.targets[i].source,oldScope.targets[i].source,"unchanged later source "+i);
  for(const k of ["runtime","limits","foundation","foundation_context","foundation_authority","native_group_caps","retry_history"])
    equal(scope[k],oldScope[k],"literal existing "+k);
  equal(scope.prior_native_costs,{attempts:2,wall_seconds:171,cpu_seconds:144},"cumulative conservative prior2/171/144");
  equal(scope.native_group_caps,{wall_seconds:1200,cpu_seconds:1200},"same finite native1200 group");
  equal(scope.retry_history385.previous_history,scope.retry_history,"whole original378 native history retained");
  equal(norm(scope.retry_history385.authority_record),norm(cur.authority385.record),"scope selects final whole385 authority");
  equal(scope.retry_history385.charged_prior_native_costs,scope.prior_native_costs,"scope new history cumulative debit");
  equal(scope.retry_history385.remaining_native_budget,{wall_seconds:1029,cpu_seconds:1056},"exact new remaining allowances");
  equal(a.previous_charged_native_costs,{attempts:1,wall_seconds:154,cpu_seconds:141},"original378 ceilings retained once");
  equal(a.current_charged_native_costs,{attempts:1,wall_seconds:17,cpu_seconds:3},"exact385 additional ceilings17/3");
  equal(a.charged_prior_native_costs,scope.prior_native_costs,"whole385 authority cumulative joins");
  equal(a.measured_cost_lexemes,{wall_seconds:"16.754325733",measured_child_cpu_seconds:"2.8510519999999997"},"original385 decimal strings preserved");
  equal(scope.retry_history385.measured_cost_lexemes,a.measured_cost_lexemes,"scope exact measured-string joins");
  require(a.native_admission===false&&a.new_proof_credit===0&&a.new_project_object_credit===0,"genuine385 failure supplies no object or proof credit");
  require(a.current_primary_body_held===false&&a.primary_binding_body_held===false&&a.host_result_body_held===false,"historical385 archive/body custody remains unclaimed");
  const source=cur.native_controller.body;
  for(const term of [
    '"prior_native_history": self.scope["retry_history"]',
    '"current_retry_native_history": self.scope["retry_history385"]',
    '"prior_native_costs": self.scope["prior_native_costs"]',
    '"native_group_caps": self.scope["native_group_caps"]'
  ])require(source.split(term).length-1===2,"both native attempt/acceptance write "+term);
  has(source,'prior["wall_seconds"]',"producer reads cumulative wall prior");
  has(source,'prior["cpu_seconds"]',"producer reads cumulative CPU prior");
  has(v,'same(r.prior_native_history,scope.retry_history',"reader requires complete literal old history");
  has(v,'same(r.current_retry_native_history,scope.retry_history385',"reader requires complete additive history");
  has(v,'r.prior_wall_seconds===171&&r.prior_cpu_seconds===144&&r.wall_cap_seconds===1200&&r.cpu_cap_seconds===1200',"both acceptance/attempt costs use new debit and unchanged cap");
  has(v,'availableGroupWall=budget.wall_seconds-prior.wall_seconds,availableGroupCPU=budget.cpu_seconds-prior.cpu_seconds',"remaining budget subtracts entire accumulated prior");
  has(v,'numericLexeme(failed385Attempt.native_costs.current_wall_seconds)==="16.754325733"',"future reader checks original385 wall token");
  has(v,'numericLexeme(failed385Attempt.native_costs.current_measured_child_cpu_seconds)==="2.8510519999999997"',"future reader checks original385 CPU token");
  has(v,'same(failureAuthority.charged_prior_native_costs,prior378',"old378 authority compared to its own old charge");
  has(v,'JSON.parse(w.body)',"authored fixed authorities parse after byte authentication");
  has(v,'U.parseLosslessJSON(body)',"genuine process originals retain lossless parser");
  const genericStart='  const stageRows=[],names=["compiler-before-native"];',genericEnd='  const common={';
  equal(part(v,genericStart,genericEnd,"new generic native block"),part(ov,genericStart,genericEnd,"donor generic native block"),"complete native67/process/epoch/replay/axiom code preserved literally");
  const tail='  require(obj(attempt.accepted_fresh_modules)&&obj(attempt.present_fresh_objects),';
  equal(v.slice(v.indexOf(tail)),ov.slice(ov.indexOf(tail)),"complete partial-failure and full-success admission tail preserved literally");
  require(spec.schema==="p196-critical-ancestry3-recovery385-host-spec-v1"&&spec.root_authority_source_pending===false,"final recovery385 outer source, no pending authority");
  for(const[k,name]of [["controller","native_controller"],["scope","native_scope"],["inactive_binding","native_inactive"]])
    equal(norm(spec.component[k]),norm(cur[name].record),"host/native selected "+k);
  equal(spec.native_prior_debits,scope.prior_native_costs,"outer exact cumulative prior");
  equal(spec.native_group_caps,scope.native_group_caps,"outer same native caps");
  equal(spec.native_limits,scope.limits,"outer native strict limits unchanged");
  equal(spec.runtime,scope.runtime,"outer same exact R95 runtime");
  equal(norm(spec.parent.root_recovery_authority_record),norm(cur.authority385.record),"outer current385 final authority pin");
  equal(spec.parent.artifact,{id:17987990899,bytes:1831189599,sha256:"56caf08088701e50303cf454bbbbafc1c66286c7aebc935aa51086164da951e0"},"current physical385 only");
  equal(spec.retained382.artifact,{id:17985147567,bytes:1225176904,sha256:"c200f58bee53364567f26693a80199392397671993f1790c490cf248671d3819"},"exact virtual382 descriptor");
  equal(norm(spec.retained382.root_recovery_authority_record),norm(ot.fixed_recovery382_authority.record),"literal virtual382 custody authority");
  require(spec.retained378.artifact.id===17982840804&&spec.retained_companion.artifact.id===17981385223,"virtual378 and376 roles remain distinct");
  equal(spec.current_parent_producer.whole_retained382_member,a.retained382_member,"actual385 retained382 member role");
  equal(spec.retained382_producer.whole_retained378_member,"original/current378-primary.zip","exact retained378 nested member role");
  has(v,'retained382Authority.new_native_attempt_qualification==="SOURCE_ORDER_DEDUCTION_NOT_MEASURED_COUNTER"',"pre-native382 zero is explicitly source-order-only");
  has(v,'retained382Authority.new_native_attempts===0',"pre-native382 no new native attempt");
  has(v,'same(retained382Authority.prior_native_costs,prior378',"pre-native382 preserves old charged native block");
  const match=/keys\(copy,(\[[^\n]+\]),"Literal recovery385 Foundation-copy fields"\)/.exec(v);
  require(!!match,"new exact copy-field guard");
  const copyKeys=JSON.parse(match[1]),oldCopy=authored(old.contract).copy_original_fields;
  equal(copyKeys,[...oldCopy,"retained382_record","retained382_primary_binding_record","retained382_recovery_authority_record","retained382_virtual"],"copy43 is exact donor39 plus four retained382 fields");
  require(copyKeys.length===43&&new Set(copyKeys).size===43,"closed unique43 copy fields");
  const copyStart=cur.host_source.body.indexOf('        copy = {"schema":');
  const copyEnd=cur.host_source.body.indexOf('"native_acceptance_claimed":False}',copyStart);
  require(copyStart>=0&&copyEnd>copyStart,"literal current producer copy constructor boundaries");
  const copyBody=cur.host_source.body.slice(copyStart,copyEnd+'"native_acceptance_claimed":False}'.length);
  const writtenCopyKeys=[...copyBody.matchAll(/"([^"]+)"\s*:/g)].map(m=>m[1]);
  require(copyBody.includes("**execution"),"copy includes exact observed current execution");
  has(cur.host_source.body,'execution = {**{k:self.source[k] for k in ("source_commit","base_commit","run_id","attempt")}',"current producer execution four source fields");
  has(cur.host_source.body,'"job_id":self.job_id}',"current producer exact job field");
  equal([...writtenCopyKeys,"source_commit","base_commit","run_id","attempt","job_id"].sort(),[...copyKeys].sort(),"closed producer/reader43-field bijection");
  for(const key of copyKeys)has(cur.host_source.body,'"'+key+'"',"literal current producer includes copy key "+key);
  for(const key of ["retained382_record","retained382_primary_binding_record","retained382_recovery_authority_record","retained382_virtual"])
    has(v,"copy."+key,"new reader uses added copy provenance "+key);
  has(v,'pinned(copy.current_recovery_authority_record,input.fixed_recovery385_authority.record',"copy current authority now385");
  has(v,'pinned(copy.retained382_recovery_authority_record,input.fixed_recovery382_authority.record',"copy retained382 authority remains literal");
  has(v,'pinned(copy.retained378_recovery_authority_record,input.fixed_prior_failure_authority.record',"copy old378 native authority remains literal");
  has(v,'binding.current_native_prior_attempts===2',"binding cumulative attempt count2");
  has(v,'copy.current_native_prior_attempts===2',"copy cumulative attempt count2");
  for(const key of ["provider_requests_by_component","accepted_dependency_native_runs"])
    has(v,"binding."+key+"===0","no accepted native/provider work "+key);
  has(v,'e.source_commit!==custodyParent.source_commit&&e.run_id!==custodyParent.run_id&&e.job_id!==custodyParent.job_id',"future current execution cannot relabel original385");
  has(v,'safeAbs(e.materialization_paths[k],k)',"original absolute materialization validation preserved");
  has(v,'binding[k].startsWith(e.runner_temp+"/")',"materialization remains in runner storage");
  has(v,'scope.limits.carrier_max_bytes',"finite carrier maximum preserved");
  has(v,'scope.limits.foundation_copy_receipt_bytes',"finite complete copy maximum preserved");
  equal(contract.copy_original_fields,copyKeys,"contract exact43-field list");
  require(contract.copy_original_field_count===43,"contract copy count43");
  equal(contract.public_endpoints.map(t=>t.source),scope.targets.map(t=>t.source),"contract new selected-source metadata");
  equal(contract.public_endpoints.map(t=>t.audit),scope.targets.map(t=>t.audit),"contract unchanged full imported audits");
  equal(contract.public_endpoints.map(t=>t.full_statements),scope.targets.map(t=>t.full_statements),"contract all complete public statements");
  equal(contract.public_endpoints.map(t=>t.prior_module_attempts),[2,0,0],"contract per-module logical attempt counts");
  equal(contract.charged_prior,scope.prior_native_costs,"contract exact cumulative debit");
  equal(contract.remaining_caps,{wall_seconds:1029,cpu_seconds:1056},"contract exact remaining cap");
  equal(contract.cumulative_caps,scope.native_group_caps,"contract unchanged1200 total cap");
  equal(norm(contract.verifier),norm(selected.verifier.record),"contract reader record");
  equal(norm(contract.input_template),norm(selected.template.record),"contract NULL template record");
  equal(norm(recipe.verifier),norm(selected.verifier.record),"recipe reader record");
  equal(norm(recipe.input_template),norm(selected.template.record),"recipe NULL template record");
  equal(contract.future_fields,Object.keys(t.external_expected),"contract all22 future keys");
  require(contract.future_fields_all_null===true&&contract.raw_files_empty===true&&contract.actual_invocations===0&&contract.decoder_invocations===0,"contract current evidence absent");
  equal(contract.separate_export,authored(old.contract).separate_export,"same ANCESTRY3_HOST_BINDING protocol and two originals");
  require(contract.native_scope.native_success_originals===67&&contract.native_scope.separate_binding_copy_originals===2,"native67 plus separate2 unchanged");
  require(contract.native_scope.initial_context_objects===1&&contract.native_scope.initial_context_files===8&&contract.native_scope.final_context_objects===4&&contract.native_scope.final_context_files===11,"same exact initial/final strict context");
  has(recipe.steps.join("\n"),"custody-only382","recipe retains historical custody qualification");
  for(const term of ["67","43","22","171","144","1200"])has(recipe.steps.join("\n"),term,"recipe explicit "+term);
  not(v,"await tools.","pure reader has no tool calls");
  not(v,"fetch(","pure reader has no network acquisition");
  return {schema:"p196-critical-ancestry3-recovery385-native-controls-source-checks-v1",status:"PASS_SOURCE_ONLY_NO_ACTUAL_INVOCATION",check_count:checks.length,checks,
    selected:Object.fromEntries(Object.entries(selected).map(([k,w])=>[k,norm(w.record)])),
    selected_component:{controller:norm(cur.native_controller.record),scope:norm(cur.native_scope.record),inactive:norm(cur.native_inactive.record)},
    selected_outer:{controller:norm(cur.host_source.record),spec:norm(cur.host_spec.record)},authority385:norm(cur.authority385.record),
    native_scope:{modules:3,full_endpoints:6,explicit_arguments:27,native_stages:9,native_originals:67,separate_originals:2,prior_attempts:2,prior_wall_seconds:171,prior_cpu_seconds:144,group_wall_seconds:1200,group_cpu_seconds:1200,current_external_count:22,current_externals_null:true},
    inverse:{pairs:iv.pair_count,stages:stageCount,complete_bodies:true,forward_inverse_exact:true},
    operations:{actual_reader_invocations:0,old_actual_reader_invocations:0,decoder_invocations:0,native_actions:0,provider_original_actions:0,ref_actions:0,synthetic_fixtures:0},
    source_review_only:true};
}

/* Source-only gate: authenticates source bytes and construction deltas. Never invokes an actual reader. */
function checkRecovery382NativeActualSource(input,U){
  const require=(x,m)=>{if(!x)throw Error(m);};
  const checks=[];
  const ok=(x,m)=>{require(x,m);checks.push({name:m,status:"PASS"});};
  const same=(a,b,m)=>ok(U.equalLosslessValues(a,b),m);
  const norm=r=>({bytes:r.bytes,computed_git_blob:r.computed_git_blob||r.git_blob,sha256:r.sha256});
  const rec=body=>U.rawIdentity(U.utf8Encode(body,33554432));
  const auth=(w,label)=>{ok(w&&typeof w.body==="string"&&!!w.record,"Complete "+label);U.assertIdentity(rec(w.body),norm(w.record),label);checks.push({name:"Exact complete byte identity "+label,status:"PASS"});return w;};
  ok(input.schema==="p196-critical-ancestry3-recovery382-native-actual-source-input-v1","Source-input schema");
  for(const[name,w]of Object.entries(input.sources))auth(w,name);
  const ci=JSON.parse(input.sources.construction_input.body),inverse=JSON.parse(input.sources.full_inverse.body);
  for(const[name,w]of Object.entries(ci.inputs))auth(w,"construction "+name);
  const W=ci.inputs,pairs=inverse.pairs;
  same(pairs.map(p=>p.role),["verifier","template","contract","recipe"],"Four complete donor/current pairs");
  let stages=0,positions=0;
  const selected={};
  for(const pair of pairs){
    auth(pair.before,pair.role+" before");auth(pair.after,pair.role+" after");
    let current=pair.before.body;
    for(const[si,s]of pair.stages.entries()){
      U.assertIdentity(rec(current),norm(s.before_record),pair.role+" stage before");
      const pos=[...s.positions].sort((a,b)=>b.offset_utf16-a.offset_utf16);
      for(const p of pos){
        ok(Number.isSafeInteger(p.offset_utf16)&&p.offset_utf16>=0&&current.slice(p.offset_utf16,p.offset_utf16+p.removed.length)===p.removed,pair.role+" positioned removed text "+si);
        current=current.slice(0,p.offset_utf16)+p.inserted+current.slice(p.offset_utf16+p.removed.length);positions++;
      }
      U.assertIdentity(rec(current),norm(s.after_record),pair.role+" stage after");
      checks.push({name:pair.role+" complete forward stage "+si,status:"PASS"});stages++;
    }
    same(current,pair.after.body,pair.role+" full forward body");
    for(const[si,s]of [...pair.stages].reverse().entries()){
      U.assertIdentity(rec(current),norm(s.after_record),pair.role+" inverse after");
      for(const p of [...s.positions].sort((a,b)=>a.offset_utf16-b.offset_utf16)){
        ok(current.slice(p.offset_utf16,p.offset_utf16+p.inserted.length)===p.inserted,pair.role+" exact inverse inserted text "+si);
        current=current.slice(0,p.offset_utf16)+p.removed+current.slice(p.offset_utf16+p.inserted.length);
      }
      U.assertIdentity(rec(current),norm(s.before_record),pair.role+" inverse before");
    }
    same(current,pair.before.body,pair.role+" full inverse body");
    same(norm(pair.after.record),norm(input.selected[pair.role]),pair.role+" selected record");
    selected[pair.role]=pair.after;
  }
  same(inverse.counts.whole_pairs,4,"Whole-pair count");
  same(inverse.counts.stages,stages,"Exact positioned stage count");
  same(inverse.counts.positions,positions,"Exact positioned change count");
  same(pairs[0].stages.map(s=>s.label),["new pure entry","new input schema","fixed custody-only382 authority","exact new outer source pin","separate new execution from failed382","new physical current carrier","complete current-copy provenance","recovery382 result schema","honest physical/virtual result provenance"],"Only the nine declared verifier changes");
  same(pairs[0].before.body,W.donor_verifier.body,"Literal dcdc donor body");
  same(pairs[1].before.body,W.donor_template.body,"Literal bab8 donor template");
  same(pairs[2].before.body,W.donor_contract.body,"Literal old contract");
  same(pairs[3].before.body,W.donor_recipe.body,"Literal old recipe");
  const v=selected.verifier.body,old=W.donor_verifier.body;
  const section=(text,a,b)=>{const start=text.indexOf(a),end=text.indexOf(b,start+a.length);require(start>=0&&end>start,"Source section "+a);return text.slice(start,end);};
  same(section(v,'  const require =','  require(obj(input)'),section(old,'  const require =','  require(obj(input)'),"Literal hash/lossless-number/fingerprint primitives");
  same(section(v,'  require(obj(input.fixed_scope)','  const e=input.external_expected;').split('  const recoverySpec=')[0],
       section(old,'  require(obj(input.fixed_scope)','  const e=input.external_expected;'),"Literal native scope, public full types, Foundation authority and failed378 budget checks");
  same(section(v,'  const stageRows=[]','  const common={'),section(old,'  const stageRows=[]','  const common={'),"Literal67 raw-member, process, command, compiler, axiom, replay and epoch controls");
  same(v.slice(v.indexOf('  require(obj(attempt.accepted_fresh_modules)')),old.slice(old.indexOf('  require(obj(attempt.accepted_fresh_modules)')),"Literal partial/full native admission and final-cost controls");
  new Function(v);checks.push({name:"Selected reader declaration parses; never invoked",status:"PASS"});
  ok(v.includes("function verifyCriticalAncestry3Recovery382Actual(input, U)"),"Selected new entry");
  ok(!v.includes("function verifyCriticalAncestry3Recovery378Actual("),"No old entry exported");
  for(const token of ["tools.","fetch(","exec_command","spawn(","readFile","writeFile"])ok(!v.includes(token),"Pure source lacks I/O "+token);
  const t=JSON.parse(selected.template.body),ot=JSON.parse(W.donor_template.body);
  same(t.schema,"p196-critical-ancestry3-recovery382-actual-input-v1","New actual input schema");
  same(Object.keys(t.external_expected),Object.keys(ot.external_expected),"Same22 external slots");
  same(Object.keys(t.external_expected).length,22,"Exactly22 current slots");
  for(const[k,val]of Object.entries(t.external_expected))same(val,null,"Current external remains NULL "+k);
  same(t.raw_files,{},"No current raw originals or fixture");
  for(const k of Object.keys(ot).filter(k=>k.startsWith("fixed_")))same(t[k],ot[k],"Literal fixed historical/native wrapper "+k);
  same(norm(t.source_verifier),norm(selected.verifier.record),"Template source-verifier identity");
  same(t.source_entry,"verifyCriticalAncestry3Recovery382Actual","Template exact entry");
  same(t.fixed_recovery382_host_spec,{record:norm(W.producer_spec.record),body:W.producer_spec.body},"Whole final producer spec in template");
  same(t.fixed_recovery382_authority,{record:norm(W.recovery_authority.record),body:W.recovery_authority.body},"Whole genuine fixed382 authority in template");
  const s=JSON.parse(t.fixed_scope.body),p=JSON.parse(W.producer_spec.body),a=JSON.parse(W.recovery_authority.body);
  same(s.targets.length,3,"Three native modules");
  same(s.targets.map(r=>r.full_statements.map(x=>x.explicit_arguments)),[[6,6],[5,5,0],[5]],"Six complete public caller arities");
  same(s.targets.flatMap(r=>r.full_statements).reduce((n,r)=>n+r.explicit_arguments,0),27,"All27 explicit native parameters");
  same(s.counts.native_stages,9,"Nine native stages");
  same([s.counts.retained_parent_objects,s.counts.retained_parent_context_files,s.counts.initial_context_objects,s.counts.initial_context_files,s.counts.final_context_objects,s.counts.final_context_files],[1,2,1,8,4,11],"Strict Foundation context1/2→1/8→4/11");
  same(s.prior_native_costs,{attempts:1,wall_seconds:154,cpu_seconds:141},"Literal charged failed378 prior");
  same(s.native_group_caps,{wall_seconds:1200,cpu_seconds:1200},"Unchanged cumulative1200 caps");
  same(p.native_prior_debits,s.prior_native_costs,"Producer same prior");
  same(p.native_group_caps,s.native_group_caps,"Producer same group");
  same(p.native_limits,s.limits,"Producer same complete native limit table");
  same(p.runtime,s.runtime,"Producer same exact R95 runtime");
  same(norm(p.component.scope),norm(t.fixed_scope.record),"Producer selects literal2954 scope");
  same(norm(p.component.inactive_binding),norm(t.fixed_binding_template.record),"Producer selects literal0def binding");
  same(norm(p.component.controller),norm(W.native_controller.record),"Producer selects literal23171 controller");
  same(norm(p.component.controller).computed_git_blob,"23171a2b62bc9615f18fd5247d7c6cab1a32bf49","Native controller unchanged");
  const projected=r=>norm(r);
  for(const row of s.fixed_input_files){
    const found=p.component.source_input_map.find(x=>x.input_path===row.path);
    ok(!!found,"Outer source-map covers "+row.path);
    same(projected(found.record),projected(row),"Literal selected source/audit "+row.path);
  }
  same(s.runtime.regular_file_count,4672,"Exact R95 runtime count");
  same(s.runtime.lean_sha256,"92c3d35b5bfaa5e0fea413a775d504cf46cd95e1345df61c2274f76779e7e023","Exact Lean executable");
  same(s.runtime.checker_sha256,"4265f596843b1f2e9cce8bcd0a3d2015f1f6dbe4ef578b40fc6489317e2eabf9","Exact kernel checker");
  const h=W.producer_host.body;
  const copyBlock=section(h,"        copy = {","        raw = h.json_bytes(copy)");
  const writerKeys=[...copyBlock.matchAll(/"([^"]+)"\s*:/g)].map(m=>m[1]);
  writerKeys.push("source_commit","base_commit","run_id","job_id","attempt");
  const keysMatch=/keys\(copy,(\[[^\n]*\]),"Literal recovery382 Foundation-copy fields"\)/.exec(v);
  ok(!!keysMatch,"Reader declares exact current copy key set");
  const readerKeys=JSON.parse(keysMatch[1]);
  same(new Set(readerKeys).size,readerKeys.length,"No duplicate reader copy key");
  same([...readerKeys].sort(),writerKeys.sort(),"Reader copy fields equal the literal producer dictionary");
  const writerBindings={
    current_carrier_record:"native_pin(self.archive_record)",
    current_recovery_authority_record:'self.spec["parent"]["root_recovery_authority_record"]',
    current_primary_binding_record:"self.current_primary_binding_record",
    retained378_record:"self.retained378_record",
    retained378_primary_binding_record:"self.retained378_primary_binding_record",
    retained378_recovery_authority_record:'self.spec["retained378"]["root_recovery_authority_record"]',
    retained378_virtual:"True",retained_companion_record:"self.retained_companion_record",
    retained_companion_virtual:"True",current_native_prior_attempts:"1"
  };
  for(const[k,val]of Object.entries(writerBindings))ok(copyBlock.includes('"'+k+'":'+val),"Literal producer copy field "+k);
  ok(h.includes('whole_current_carrier_custody=str(self.out/self.spec["paths"]["archive"])'),"Literal whole382 native binding path");
  ok(h.includes('current_carrier_record=native_pin(self.archive_record)'),"Literal current physical carrier binding");
  same(p.paths.archive,"original/current382-primary.zip","New physical retained carrier member");
  ok(h.includes('self.out = tmp/spec["paths"]["output_directory"]'),"Exact output-root path constructor");
  same(p.parent.artifact,{id:17985147567,bytes:1225176904,sha256:"c200f58bee53364567f26693a80199392397671993f1790c490cf248671d3819"},"Bound past382 carrier descriptor");
  same(p.parent.primary_binding_record.computed_git_blob||p.parent.primary_binding_record.git_blob,"55352a46b5dd3dc81ca2de9fa0a22d1c00967ed5","Exact382 original binding");
  same(p.retained378.primary_binding_record.computed_git_blob||p.retained378.primary_binding_record.git_blob,"ae0a55699eef3b18476b2b25ecba56866a8b17e7","Exact virtual378 original binding");
  same(p.retained378.root_recovery_authority_record.computed_git_blob||p.retained378.root_recovery_authority_record.git_blob,"b901a450ee3c69af6663bf69816abe8f1a882f0f","Same charged378 authority");
  same(p.retained378_producer.whole_companion_record.computed_git_blob||p.retained378_producer.whole_companion_record.git_blob,"96dc23e8e50b4156fe0a1c844eb7dc44107ddf7b","Exact virtual376 companion");
  same(p.root_authority_source_pending,false,"Final recovery source authority bound");
  same(a.schema,"p196-critical-ancestry3-recovery382-root-authority-v1","Exact authored382 authority schema");
  same(a.state,"ROOT_REVIEWED_FAILED_382_CUSTODY_NO_NEW_NATIVE_ATTEMPT","Only failed382 custody authority");
  same(a.prior_native_costs,s.prior_native_costs,"Custody authority cannot reset native cost");
  same(a.new_native_attempts,0,"Declared pre-native attempt deduction");
  same(a.new_native_attempt_qualification,"SOURCE_ORDER_DEDUCTION_NOT_MEASURED_COUNTER","No measured-zero relabeling");
  same(a.native_admission,false,"Failed382 grants no mathematical admission");
  for(const k of ["archive_body_held","binding_body_held","host_result_body_held"])same(a[k],false,"Historical authority preserves unheld "+k);
  same(norm(a.root_failure_review_record),norm(p.parent.root_failure_review_record),"Root382 review identity");
  same(norm(a.independent_failure_review_record),norm(p.parent.independent_failure_review_record),"Independent382 review identity");
  same(norm(t.fixed_recovery382_authority.record),norm(p.parent.root_recovery_authority_record),"Complete fixed authority pin");
  const must=[
    'pinned(copy.current_recovery_authority_record,input.fixed_recovery382_authority.record',
    'pinned(copy.current_primary_binding_record,custodyParent.primary_binding_record',
    'pinned(copy.retained378_primary_binding_record,virtual378.primary_binding_record',
    'pinned(copy.retained378_recovery_authority_record,input.fixed_prior_failure_authority.record',
    'pinned(copy.retained_companion_record,recoverySpec.retained378_producer.whole_companion_record',
    'copy.retained378_virtual===true','copy.retained_companion_virtual===true',
    'copy.retained378_record.bytes===virtual378.artifact.bytes',
    'copy.retained378_record.sha256===virtual378.artifact.sha256',
    'e.current_carrier_expected.bytes===custodyParent.artifact.bytes',
    'e.current_carrier_expected.sha256===custodyParent.artifact.sha256',
    'e.source_commit!==custodyParent.source_commit','e.run_id!==custodyParent.run_id','e.job_id!==custodyParent.job_id',
    'failed382_native_process_count_measured:null','failed382_extra_native_charge_applied:false',
    'pinned(e.host_controller_record,'+JSON.stringify(norm(W.producer_host.record)),
    'const recoverySpec=authored(input.fixed_recovery382_host_spec,'+JSON.stringify(norm(W.producer_spec.record))
  ];
  for(const literal of must)ok(v.includes(literal),"Changed reader exact guard "+literal);
  const names=["compiler-before-native"];
  for(let i=0;i<3;i++)for(const[j,kind]of ["compile","replay","audit"].entries())names.push(String(3*i+j+1).padStart(2,"0")+"-"+kind);
  names.push("compiler-after-native");
  const members=["critical-ancestry3-foundation-validation.json"];
  for(const n of names){for(const tail of ["started.json","process-result.json","stdout.bin","stderr.bin"])members.push("stages/"+n+"/"+tail);
    if(n.startsWith("compiler-"))members.push(n+".json");else members.push("stage-inputs/"+n+".json","stage-results/"+n+".json");}
  members.push("critical-ancestry3-acceptance.json","attempt-result.json");
  same(members.length,67,"Exact prospective native member count from literal loops");
  same(new Set(members).size,67,"All67 native paths unique");
  ok(!members.includes("receipts/current-component-binding.json")&&!members.includes("receipts/foundation-copy.original.json"),"Two host originals remain outside native67");
  const c=JSON.parse(selected.contract.body),r=JSON.parse(selected.recipe.body),oc=JSON.parse(W.donor_contract.body);
  for(const k of ["fixed_scope","fixed_controller","fixed_inactive","fixed_failure_authority","native_scope","public_endpoints","charged_prior","original_cost_tokens","charged_integers_are_measurements","cumulative_caps","remaining_caps","receipt_history","future_fields","future_field_count","future_fields_all_null","raw_files_empty"])same(c[k],oc[k],"Literal donor contract native field "+k);
  same(c.copy_original_fields,readerKeys,"Contract exact copy fields");
  same(c.copy_original_field_count,readerKeys.length,"Contract copy-field count");
  same(c.failed382_qualification,{native_attempts:0,basis:"SOURCE_ORDER_DEDUCTION_NOT_MEASURED_COUNTER",measured_native_process_count:null,new_native_charge_applied:false,native_admission:false},"Contract custody-only deduction qualification");
  same(c.separate_export,{prefix:"ANCESTRY3_HOST_BINDING",schema:"p196-critical-ancestry3-host-original-binding-copy-export-v1",transfer_ids:[9100000000,9100000001],members:["receipts/current-component-binding.json","receipts/foundation-copy.original.json"],native_raw_members_added:0},"Literal separate export handoff");
  same(norm(c.verifier),norm(selected.verifier.record),"Contract selected verifier");
  same(norm(c.input_template),norm(selected.template.record),"Contract selected template");
  same(norm(r.verifier),norm(selected.verifier.record),"Recipe selected verifier");
  same(norm(r.input_template),norm(selected.template.record),"Recipe selected template");
  same(c.actual_output_review,null,"No actual output review invented");
  same(c.independent_source_review,null,"Independent final source peer separately pending");
  same(input.operations,{builder_invocations:1,selected_builder_successes:1,actual_reader_invocations:0,old_actual_reader_invocations:0,decoder_invocations:0,native_processes:0,provider_original_requests:0,old_source_gate_invocations:0},"Only new bounded source construction");
  return {schema:"p196-critical-ancestry3-recovery382-native-actual-source-checks-v1",
    status:"PASS_SOURCE_ONLY_NO_ACTUAL_OR_SYNTHETIC_INVOCATION",check_count:checks.length,checks,
    selected:input.selected,source_input_records:Object.fromEntries(Object.entries(input.sources).map(([k,w])=>[k,norm(w.record)])),
    counts:{whole_pairs:4,stages,positions,native_originals:67,separate_originals:2,current_external_nulls:22,copy_original_fields:readerKeys.length},
    current_execution_unbound:true,current_raw_files_empty:true,operations:input.operations};
}

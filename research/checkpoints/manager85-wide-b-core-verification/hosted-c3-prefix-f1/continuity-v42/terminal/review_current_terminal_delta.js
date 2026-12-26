function reviewCurrentTerminalDelta(d,oldCode,p,bindings,H,canon){
 const checks=[],need=(v,name)=>{checks.push({name,passed:!!v});if(!v)throw Error(name);},hash=s=>H.sha256(H.utf8(s)),eq=(a,b)=>canon(a)===canon(b);
 const by=new Map(p.files.map(f=>[f.path,f])),old=new Map(oldCode.complete_code_bodies.map(f=>[f.path,f]));
 need(d.actual_run_binding===null&&p.actual_terminal_inputs===null,"actual original inputs remain unbound");
 need(p.files.length===73&&by.size===73,"exact73 unique complete members");
 const whole=canon(p);need(H.utf8(whole).length===8002375&&hash(whole)==="eea27843c04ee0164200f4d79a9462312db462bc93ba2fba833ac4e7c213837c","independent complete73 reconstruction matches frozen whole postimage");
 for(const f of p.files)need(f.encoding==="utf-8"&&H.utf8(f.body).length===f.bytes&&hash(f.body)===f.sha256,"complete current member:"+f.path);
 const changedCode=d.changed_members.filter(f=>f.path.startsWith("audit/"));
 need(eq(changedCode.map(x=>x.path).sort(),["audit/audit_custody_authority.js","audit/audit_recorded_evidence.js","audit/reproduce.js"]),"exact three auditor program changes");
 need(d.literal_groups.length===37,"exact37 positioned literal groups");
 for(const f of changedCode){
  need(old.has(f.path)&&old.get(f.path).body===f.before.body,"complete original code preimage:"+f.path);
  let forward=f.before.body;
  for(const g of d.literal_groups.filter(x=>x.path===f.path)){
   const positions=[];for(let at=0;(at=forward.indexOf(g.before,at))>=0;at+=g.before.length)positions.push(at);
   need(positions.length===g.count&&g.count===1,"single exact source role:"+g.label);
   forward=forward.split(g.before).join(g.after);
  }
  need(forward===f.after.body&&forward===by.get(f.path).body,"whole forward code identity:"+f.path);
  let inverse=f.after.body;
  for(const g of d.literal_groups.filter(x=>x.path===f.path).reverse()){
   need(inverse.split(g.after).length-1===g.count,"exact inverse source role:"+g.label);
   inverse=inverse.split(g.after).join(g.before);
  }
  need(inverse===f.before.body,"whole inverse code identity:"+f.path);
 }
 for(const f of d.unchanged_generic_sources)need(old.has(f.path)&&by.get(f.path).body===old.get(f.path).body&&hash(by.get(f.path).body)===f.sha256,"unchanged generic implementation:"+f.path);
 need(d.unchanged_generic_sources.length===9&&d.removed_members.length===0&&d.added_members.length===3,"generic source and evidence cardinalities");
 const inverse=new Map(p.files.map(f=>[f.path,f]));for(const c of d.changed_members){if(c.before===null)inverse.delete(c.path);else inverse.set(c.path,c.before);}
 const oldPrep={...d.metadata_before,files:d.original_file_order.map(path=>{if(!inverse.has(path))throw Error("Missing original "+path);return inverse.get(path);})};
 const oldBody=canon(oldPrep);need(oldPrep.files.length===70&&H.utf8(oldBody).length===7775948&&hash(oldBody)==="05eba01850d333d26b802ce827779c13dc0f5eeda31cb5afa0a6b8b3897cf636","independent whole70 preparation inverse");
 const fixed=JSON.parse(by.get("fixed/ng9-remaining3-terminal-contract.json").body),producer=JSON.parse(by.get("fixed/actual-terminal-producer-contract.json").body),m=JSON.parse(by.get("fixed/input-manifest.inactive.json").body);
 need(fixed.executor===257&&fixed.fence===2&&fixed.source_allocation_event===8753,"current257 f2 allocation8753 exact");
 need(fixed.accepted_input_count===89&&fixed.new_module_count===3&&fixed.endpoint_count===12&&fixed.full_audit_argument_count===154&&fixed.new_native_stage_count_max===9,"exact original remaining3 mathematical scope");
 need(producer.current_packet_members===51&&producer.selected_readiness_records===53&&fixed.selected_readiness_record_count===53,"current51 packet and53 selected records");
 need(producer.actual_attempt_id===null&&producer.actual_run===null&&producer.final_grant===null&&producer.terminal_observation_event===null&&producer.terminal_release_event===null,"producer actual slots remain unbound");
 need(producer.final_binding_fields===33&&producer.handoff_fields===15&&fixed.staging_paths.length===7,"exact33 grant15 handoff7 staging roles");
 need(eq(fixed.protocol,oldCode.fixed_contract.protocol),"historical protocol schema literals unchanged");
 need(by.get("fixed/input-manifest.inactive.json").body===bindings.manifest,"literal current manifest equality");
 need(by.get("fixed/prefix83_readiness_validator.js").body===bindings.validator&&fixed.validator_sha256===hash(bindings.validator),"literal actual current R1 equality");
 need(by.get("transport/prefix83_terminal_export.py").body===bindings.exporter&&fixed.exporter_sha256===hash(bindings.exporter),"literal actual current exporter equality");
 need(by.get("transport/prefix83_protocol.json").body===bindings.protocol,"literal unchanged transport protocol");
 need(hash(canon({...m,activation_enabled:true}))===fixed.active_manifest_sha256&&hash(canon(m))===fixed.inactive_manifest_sha256,"Boolean-only active manifest binding");
 need(hash(by.get("fixed/gate.py").body)===fixed.controller_sha256&&hash(by.get("fixed/native_authority_adapter.py").body)===fixed.authority_sha256,"exact current controller and authority bindings");
 need(hash(by.get("fixed/actual-terminal-producer-contract.json").body)===fixed.actual_producer_contract_sha256,"closed current producer contract digest");
 const reproduce=Function(by.get("audit/reproduce.js").body+";return reproducePrefix83TerminalIntake;")();
 const absent=reproduce(p,null);
 need(absent.accepted_module_count===0&&absent.accepted_endpoint_count===0&&absent.accepted_modules.length===0&&absent.native_invocations_by_auditor===0,"actual complete-source null input cannot accept proofs");
 need(absent.carrier_member_integrity.length===73&&absent.carrier_member_integrity.every(x=>x.passed),"actual complete-source73 integrity checks");
 need(absent.status==="FAILED_OR_BLOCKED_NG9_REMAINING3_NO_NEW_ACCEPTANCE"&&absent.blockers.includes("Genuine future original terminal inputs remain unbound"),"precise absent original rejection boundary");
 return {schema:"manager257-independent-terminal-successor-source-review-v1",status:"PASS_SOURCE_ONLY_EXACT_CURRENT_TERMINAL_DELTA_ORIGINAL_RUN_UNBOUND",checks,check_count:checks.length,failed_checks:checks.filter(x=>!x.passed).length,whole_preparation_digest:hash(whole),whole_preparation_inverse_digest:hash(oldBody),null_input_result:absent,actual_original_audit_performed:false,actual_native_invocations:0,accepted_modules:0,accepted_endpoints:0,provider_acquisitions:0,blockers:[]};
}
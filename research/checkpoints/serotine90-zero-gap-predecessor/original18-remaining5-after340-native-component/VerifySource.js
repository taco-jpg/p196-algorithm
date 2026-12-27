function verifyRemainingFiveAfter340Source(input,U) {
  const checks=[];const need=(v,label)=>{if(!v)throw Error(label);checks.push(label);};
  const canonical=x=>Array.isArray(x)?x.map(canonical):x&&typeof x==="object"?Object.fromEntries(Object.keys(x).sort().map(k=>[k,canonical(x[k])])):x;
  const eq=(a,b)=>JSON.stringify(canonical(a))===JSON.stringify(canonical(b));
  const pin=r=>{const n=r.bytes??r.size;if(r.bytes!==undefined&&r.size!==undefined&&r.bytes!==r.size)throw Error("conflicting byte counts");return{bytes:n,sha256:r.sha256,git_blob:r.git_blob??r.computed_git_blob};};
  for(const [name,f]of Object.entries(input.files)){U.assertIdentity(U.rawIdentity(U.utf8Encode(f.body)),{bytes:f.record.bytes,computed_git_blob:f.record.computed_git_blob??f.record.git_blob,sha256:f.record.sha256},name);need(true,"whole bytes "+name);}
  const files=input.files,old=JSON.parse(files.scope_before.body),now=JSON.parse(files.scope_after.body),binding=JSON.parse(files.inactive_after.body),inverse=JSON.parse(files.inverse.body);
  let restored=files.controller_after.body;
  for(const [i,h]of inverse.controller_ordered_edits.slice().reverse().entries()){need(restored.slice(h.offset,h.offset+h.after.length)===h.after,"positioned inverse "+i);restored=restored.slice(0,h.offset)+h.before+restored.slice(h.offset+h.after.length);}
  need(restored===files.controller_before.body,"complete controller inverse");
  need(inverse.files.scope_before.body===files.scope_before.body&&inverse.files.scope_after.body===files.scope_after.body,"complete scope inverse literals");
  need(inverse.files.inactive_after.body===files.inactive_after.body,"complete inactive inverse literal");
  need(now.targets.length===5&&now.targets.every(t=>t.module!==old.targets[0].module),"accepted first module excluded from fresh target list");
  need(eq(now.targets.map(t=>t.module),old.targets.slice(1).map(t=>t.module)),"remaining dependency order unchanged");
  need(eq(now.targets.map(t=>t.full_statements),old.targets.slice(1).map(t=>t.full_statements)),"all remaining full public callers unchanged");
  need(eq(now.targets.map(t=>t.audit),old.targets.slice(1).map(t=>t.audit)),"all remaining audit bytes unchanged");
  need(now.targets.slice(1).every((t,i)=>eq(t,old.targets[i+2])),"four unaffected target descriptors literal");
  need(now.targets[0].source.git_blob==="e3837a5299663c371103f6357341724c203c3f27"&&old.targets[1].source.git_blob==="d1f140f1034e85047d3d9d053500c12c9b85b035","only reviewed NextCell source selected");
  need(eq(now.targets.map(t=>t.full_statements.map(s=>s.explicit_arguments)),[[18],[18],[0,6,18],[18],[18]]),"full7 endpoints96 arguments");
  need(eq(now.counts,{fresh_modules:5,new_full_endpoints:7,explicit_arguments:96,source_compiles:5,same_object_replays:5,full_audit_files:5,native_stages:15,retained_base_parent_objects:25,retained_base_parent_context_files:60,additional_existing_objects:4,additional_existing_context_files:14,retained_parent_objects:29,retained_parent_context_files:74,new_fixed_source_audit_files:10,initial_context_files:84,final_context_objects:34,final_context_files:89,accepted_dependency_compiles:0,accepted_dependency_replays:0,accepted_dependency_audits:0,infrastructure_compiles:0,canonical_ledger_entries_added:0}),"exact native and context counts");
  for(const key of ["runtime","limits","exporter_limits","allowed_axioms","parent_contract","parent_context","admitted_parent","accepted_suppliers_manifest","merged_parent_context","merged_parent_objects","duplicate_audit_observation"]){need(eq(now[key],old[key]),"unchanged "+key);}
  need(eq(now.original329_history,old.retry_history)&&eq(now.original329_budget,old.retry_budget),"whole original329 source history preserved");
  need(eq(now.retry_budget.aggregate_debit,{wall_seconds:221,cpu_seconds:202})&&eq(now.retry_budget.cumulative_native_group_caps,{wall_seconds:1200,cpu_seconds:1200}),"whole cumulative340 prior debit under finite1200");
  need(now.retry_budget.original329_doublecounted===false&&now.retry_budget.accepted_prefix_cost_refunded===false&&now.retry_budget.prior_cpu_is_measured===false,"cost qualification no refund no doublecount");
  need(eq(now.accepted340.retained_target,old.targets[0]),"accepted first target source full18 and audit literal");
  const first=old.targets[0],root=JSON.parse(files.root.body),peer=JSON.parse(files.peer.body),attempt=U.parseLosslessJSON(files.attempt.body).value;
  need(root.status==="ROOT_SCOPED_ONE_MODULE_FULL18_NATIVE_ACCEPTANCE"&&root.original_terminal_outcome==="FAILURE"&&root.full_six_accepted===false,"scoped Root acceptance retains failed batch");
  need(peer.status==="PASS_SCOPED_ONE_MODULE_FULL18_NATIVE_ORIGINAL_REVIEW"&&peer.conclusion.full_six_acceptance===false,"focused peer authority retained");
  need(eq(pin(root.object),now.accepted340.object)&&eq(pin(peer.conclusion.object),now.accepted340.object),"Root peer object identity schemas join");
  need(eq(root.full_statement,first.full_statements[0]),"Root complete original full18 caller");
  need(eq(Object.keys(attempt.accepted_fresh_modules),[first.module])&&attempt.status==="FAILED_NO_FULL_SIX_MODULE_ACCEPTANCE","original attempt admits only first module");
  need(eq(attempt.accepted_fresh_modules[first.module].full_statements,first.full_statements),"actual complete caller equals frozen retained target");
  let prior=null;
  for(const kind of ["compile","replay","audit"]){const stage=U.parseLosslessJSON(files[kind].body).value;need(stage.status==="PASS"&&stage.module===first.module&&stage.process.returncode===0,"genuine completed "+kind);need(eq(pin(stage.context_after[first.context_object]),now.accepted340.object),"same original object "+kind);if(prior)need(eq(stage.context_before,prior)&&eq(stage.context_after,prior),"complete epoch unchanged "+kind);prior=stage.context_after;}
  need(Object.keys(now.accepted340.restored_context).length===74&&Object.keys(now.accepted340.restored_objects).length===29,"strict retained29/74 projection");
  for(const [path,record]of Object.entries(now.accepted340.restored_context)){need(eq(pin(prior[path]),record),"actual retained path "+path);}
  const difference=Object.keys(now.accepted340.restored_context).filter(p=>!(p in old.merged_parent_context));
  need(eq(difference.sort(),[first.context_source,first.context_audit,first.context_object].sort()),"only three accepted first-module files added");
  const costs=attempt.retry_cumulative_costs,decimal=x=>typeof x==="object"?x.source:String(x);
  need(decimal(costs.cumulative_charged_wall_seconds)==="220.072965109"&&decimal(costs.cumulative_charged_cpu_seconds)==="201.831761","genuine cumulative340 decimal charges");
  need(Math.ceil(Number(decimal(costs.cumulative_charged_wall_seconds)))===221&&Math.ceil(Number(decimal(costs.cumulative_charged_cpu_seconds)))===202,"conservative ceiling221/202");
  need(eq(costs.conservative_prior_debit,{wall_seconds:76,cpu_seconds:76})&&costs.prior_debit_is_measurement===false&&costs.prior_completed_child_cpu_seconds===null,"original329 CPU qualification retained");
  need(eq(pin(binding.controller_record),pin(files.controller_after.record))&&eq(pin(binding.scope_record),pin(files.scope_after.record)),"inactive exact derived pins");
  for(const key of ["source_commit","base_commit","run_id","job_id","root_input_review","whole_current_carrier_custody"])need(binding[key]===null,"future binding null "+key);
  for(const key of ["current_source_commit","root_directory","relative_path","carrier_artifact_id","carrier_custody_review"])need(binding.accepted340_object[key]===null,"future accepted object null "+key);
  need(now.accepted340.current_object_location===null&&now.accepted340.current_carrier===null,"source contract future custody unbound");
  const c=files.controller_after.body,h=files.prefix_helper_added.body;
  need(c.includes("prefix340.validate(g, self, HERE")&&c.includes("prefix340.restore(g, self, HERE")&&!c.includes("p.restore(g, self, HERE"),"helper is not shadowed by local parent contract");
  need(c.indexOf('self.prefix340_validation = prefix340.restore')<c.indexOf('for row in s["targets"]:',c.indexOf('self.prefix340_validation = prefix340.restore')),"restore accepted object before fresh source installation");
  need(c.includes('and duplicate["module"] == spec["targets"][1]["module"]')===false&&c.includes('duplicate["module"] == spec["targets"][1]["module"]'),"Fifteen duplicate qualification moved by module to second remaining target");
  need(h.includes('size = r["bytes"] if "bytes" in r else r["size"]')&&h.includes('raise ValueError("Conflicting byte counts in original record")'),"exact raw identity and fingerprint size projection");
  need(h.includes('stage["context_before"] == before and stage["context_after"] == before'),"complete historical epoch comparisons remain");
  need(!/subprocess|os\.system|Popen|requests\.|urllib/.test(h),"prefix helper starts no process or provider");
  need(h.includes('"accepted_prefix_compiles": 0')&&h.includes('"accepted_prefix_replays": 0')&&h.includes('"accepted_prefix_audits": 0'),"retained prefix native zero operations");
  return{schema:"p196-original18-remaining5-after340-source-checks-v1",status:"PASS_SOURCE_ONLY_UNCOMPILED_NO_FUTURE_CUSTODY",checks_passed:checks.length,checks,scope:now.counts,controller:pin(files.controller_after.record),scope_record:pin(files.scope_after.record),helper:pin(files.prefix_helper_added.record),future_execution:null,provider_actions:0,native_actions:0};
}
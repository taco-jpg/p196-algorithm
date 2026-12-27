function review(input) {
 const H=new Function(input.hash_source)(), checks=[];
 const ok=(name,pass,evidence)=>{checks.push({name,pass:!!pass,...(evidence===undefined?{}:{evidence})});if(!pass)throw Error(name);};
 const same=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
 const pinOK=(s,p)=>{const q=H.textPin(s);return q.bytes===p.bytes&&q.sha256===p.sha256&&q.git_blob===(p.git_blob??p.computed_git_blob);};
 const objects={};
 for(const [k,v] of Object.entries(input.records)){ok("whole input pin "+k,pinOK(v.body,v.pin));objects[k]=JSON.parse(v.body);}
 const I=objects.retryIndex,V=objects.retryInverse,O=objects.oldOwnerControls,P=objects.retryPeerReport;
 ok("existing owner356 full review reused",O.passed===366&&O.failed===0&&O.owner_control_field==="owner_review_356");
 ok("baseline exact",same(I.baseline,{index:"ac150631557f7d9a255a2260036ad383f2dc2d64",controller:"89d0c96efd1e209c5730eb9c564379dda5c1ba97",scope:"6ee47fc6b84f1a0c56f1e8ae58479d2b570e7ab3",binding:"973283f4606bcb7d4e2788973b01876f6d3e08b3"}));
 ok("focused peer complete",objects.retryReview.independent_passed===83&&Array.isArray(objects.retryReview.source_corrections_requested)&&objects.retryReview.source_corrections_requested.length===0);
 ok("whole peer report exact",pinOK(input.records.retryPeerReport.body,objects.retryReview.review));
 const pairs=new Map(V.pairs.map(p=>[p.path,p]));
 ok("thirteen exact inverse pairs",pairs.size===13&&same(V.counts,{pairs:13,changed:7,literal:6,stages:22,positions:22}));
 for(const p of V.pairs){
  let text=p.before.body;
  ok("before and after pins "+p.path,pinOK(text,p.before.record)&&pinOK(p.after.body,p.after.record));
  for(const s of p.stages){
   if(!pinOK(text,s.before_record)||text.slice(s.offset_utf16,s.offset_utf16+s.before.length)!==s.before)throw Error("Forward patch boundary "+p.path);
   text=text.slice(0,s.offset_utf16)+s.after+text.slice(s.offset_utf16+s.before.length);
   if(!pinOK(text,s.after_record))throw Error("Forward patch identity "+p.path);
  }
  ok("exact forward "+p.path,text===p.after.body);
  for(const s of [...p.stages].reverse()){
   if(text.slice(s.offset_utf16,s.offset_utf16+s.after.length)!==s.after)throw Error("Inverse boundary "+p.path);
   text=text.slice(0,s.offset_utf16)+s.before+text.slice(s.offset_utf16+s.after.length);
  }
  ok("exact inverse "+p.path,text===p.before.body);
 }
 const cp=pairs.get("fresh2.py"),sp=pairs.get("scope.json"),bp=pairs.get("run-binding.inactive.json");
 const old=JSON.parse(sp.before.body),now=JSON.parse(sp.after.body),binding=JSON.parse(bp.after.body);
 for(const [k,s] of [["retryController",cp.after.body],["oldController",cp.before.body],["retryScope",sp.after.body],["oldScope",sp.before.body],["retryBinding",bp.after.body]])
  ok("direct whole-read join "+k,pinOK(s,input.direct_read_bindings[k]));
 const permitted=new Set(["status","targets","fixed_input_files","qualification","retry_history","retry_budget"]);
 ok("all unrelated scope fields unchanged",Object.keys({...old,...now}).every(k=>permitted.has(k)||same(old[k],now[k])));
 ok("native counts unchanged",same(old.counts,now.counts)&&now.counts.native_stages===6&&now.counts.explicit_arguments===16&&now.counts.accepted_dependency_compiles===0&&now.counts.accepted_dependency_replays===0);
 ok("caps unchanged",same(old.limits,now.limits)&&now.limits.overall_wall_seconds===1800&&now.limits.overall_cpu_seconds===1800&&now.limits.per_audit_wall_seconds===60&&now.limits.cleanup_wall_seconds===3&&now.limits.virtual_memory_bytes===8589934592);
 for(let i=0;i<2;i++){
  const a=old.targets[i],b=now.targets[i];
  const allowed=new Set(i===0?["bytes","sha256","git_blob","source","selected_repair_packet","source_repair_peer","source_owner_review","source_current_owner","prior_native_debit"]:["prior_native_debit"]);
  ok("only permitted target delta "+i,Object.keys({...a,...b}).every(k=>allowed.has(k)||same(a[k],b[k])));
  ok("full interfaces unchanged "+i,same(a.full_statements,b.full_statements)&&same(a.endpoints,b.endpoints)&&same(a.audit,b.audit));
  ok("module limits unchanged "+i,same(a.module_limits,b.module_limits)&&b.module_limits.native_wall_seconds===1190&&b.module_limits.native_cpu_seconds===1190);
 }
 ok("exact repaired N4 selected",now.targets[0].git_blob==="3d02955862ed2cd7ce231e2959026833ff5b79ff");
 ok("spatial source and full9 audit unchanged",now.targets[1].git_blob==="07931447f45f57d19d32a7da3333c0e3693cab30"&&now.targets[1].audit.git_blob==="a950288f604f1985e57e0dfbf9a7ebf030f76125");
 const src=pairs.get(now.targets[0].source.path);
 ok("N4 only three literal proof insertions",src.stages.length===3&&same(src.stages.map(s=>s.after.startsWith(s.before)?s.after.slice(s.before.length):null),["  simp only [Nat.reduceAdd, hL1] at hLow2\n","  simp only [Nat.reduceAdd] at hEmit2\n","  simp only [Nat.reduceAdd] at hEmit3\n"])&&H.textPin(src.after.body).bytes-H.textPin(src.before.body).bytes===118);
 const unchangedPaths=[now.targets[0].audit.path,now.targets[1].source.path,now.targets[1].audit.path,"helpers/standalone_gate.py","helpers/export_stage_bytes.py","helpers/exact_r95.py"];
 for(const path of unchangedPaths){const p=pairs.get(path);ok("literal protected file "+path,!!p&&p.before.body===p.after.body&&p.stages.length===0);}
 ok("same prior debits",same(now.retry_budget.per_module_debits,[{module:now.targets[0].module,wall_seconds:2,cpu_seconds:1},{module:now.targets[1].module,wall_seconds:0,cpu_seconds:0}])&&same(now.retry_budget.aggregate_debit,{wall_seconds:10,cpu_seconds:1}));
 ok("conservative original326 charges",Number(I.exact_original326_cost_literals.module_wall_including_stage_evidence_seconds)<2&&Number(I.exact_original326_cost_literals.module_measured_child_cpu_seconds)<1&&Number(I.exact_original326_cost_literals.attempt_aggregate_wall_seconds)<10);
 ok("old spatial failure retained",I.spatial_history.cause==="UNKNOWN"&&I.spatial_history.elapsed_seconds_literal==="28.735116752002796"&&I.spatial_history.local_owner_charge_reset===false);
 ok("spatial did not start in326",now.retry_history.original_outcome.spatial_started===false&&now.retry_history.original_outcome.accepted_fresh_modules===0);
 const code=cp.after.body;
 const required=['wall -= prior["wall_seconds"]','cpu -= prior["cpu_seconds"]','module["native_wall_seconds"] - prior_module["wall_seconds"]','module["native_cpu_seconds"] - prior_module["cpu_seconds"] - used_cpu','self.active_module_debit = row["prior_native_debit"]','"charged_native_wall_seconds": self.active_module_debit["wall_seconds"] + wall_elapsed','"charged_native_cpu_seconds": self.active_module_debit["cpu_seconds"] + cpu_elapsed'];
 for(const x of required)ok("cumulative debit code "+x,code.includes(x));
 ok("complete controller edit scope",cp.stages.length===14&&cp.stages.every(s=>/retry purpose|retry scope|retained debits|prior debit|prior aggregate|prior N4|frozen debit|prior charge|current module interval|current measurements|module selection|prior history/.test(s.label)));
 ok("no activated execution",["source_commit","base_commit","run_id","job_id","attempt","root_input_review","whole_current_carrier_custody"].every(k=>binding[k]===null));
 ok("exact null binding joins controller/scope",pinOK(cp.after.body,binding.controller_record)&&pinOK(sp.after.body,binding.scope_record));
 ok("future host remains separate",I.future.activation===null&&I.future.carrier===null&&I.future.host===null&&P.host_readiness_claimed===false);
 return {schema:"p196-root356-retry-owner-control-delta-review.v1",status:"PASS_FOCUSED_SOURCE_CONTROL_ONLY",owner_control_field:"owner_review_356",passed:checks.length,failed:0,checks,inputs:Object.fromEntries(Object.entries(input.records).map(([k,v])=>[k,v.pin])),selected_controller:input.direct_read_bindings.retryController,selected_scope:input.direct_read_bindings.retryScope,selected_binding:input.direct_read_bindings.retryBinding,old366_repeated:false,source_control_correction_required:false,authorization:"Existing logical356 spatial source/scope controls apply to exact retry component6a9fd397 with controllera28b31 and scope03d79. Root179 retains current-carrier, concrete host, other-owner, activation, original-custody and native-admission responsibilities.",pending:["Exact later host and current-carrier binding","Other required owner controls","Actual Python syntax preflight","Compile, same-object replay and complete imported audits","Original evidence intake and separate admission"],execution:{cloud_javascript:true,host:false,python:false,native:0,provider_originals:0,ref_mutations:0}};
}

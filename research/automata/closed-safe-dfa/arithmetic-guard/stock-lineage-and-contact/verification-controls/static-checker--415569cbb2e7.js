function checkObserver36(D,H){
 const checks=[],ok=(label,pass)=>{checks.push({label,pass:!!pass});},eq=(label,a,b)=>ok(label,H.equal(a,b));
 const sorted=x=>Array.isArray(x)?x.map(sorted):x&&typeof x==="object"?Object.fromEntries(Object.keys(x).sort().map(k=>[k,sorted(x[k])])):x;
 const p=D.plan,m=D.manifest,a=D.authority,b=D.parentPlan,c=D.closed35,f=D.failed35;
 eq("Current source identity",H.textPin(D.source),D.sourcePin);
 eq("Current plan identity",H.textPin(JSON.stringify(p,null,2)+"\n"),D.planPin);
 eq("Current schema immutable plan",D.schema.expected_plan,D.planPin);
 eq("Parent source identity",H.textPin(D.parentSource),D.inverse.before);
 eq("Inverse current source",D.inverse.after,D.sourcePin);
 let text=D.parentSource;
 for(const [i,r] of D.inverse.regions.entries()){ok("Forward source region "+i,text.slice(r.offset,r.offset+r.before.length)===r.before);text=text.slice(0,r.offset)+r.after+text.slice(r.offset+r.before.length);}
 ok("Complete forward source equality",text===D.source);
 for(const [i,r] of [...D.inverse.regions].reverse().entries()){ok("Reverse source region "+i,text.slice(r.offset,r.offset+r.after.length)===r.after);text=text.slice(0,r.offset)+r.before+text.slice(r.offset+r.after.length);}
 ok("Complete reverse source equality",text===D.parentSource);
 ok("Exactly ten source regions",D.inverse.regions.length===10);
 const begin=" const restored=[],ready=new Set();",end=" const savedRestored=[...restored];";
 const cut=(s,x,y)=>s.slice(s.indexOf(x),s.indexOf(y));
 ok("All58 restoration readers literal",cut(D.source,begin,end)===cut(D.parentSource,begin,end));
 const loop=" for(const t of P.targets){",tail="\n if(!complete){";
 const oldLoop=cut(D.parentSource,loop,tail),newLoop=cut(D.source,loop,tail);
 ok("Whole source/type/disposition loop literal except generation",oldLoop.replaceAll("/p196-original-guard35-","/p196-original-guard36-").replaceAll("ORIGINAL_GUARD35_SOURCE_BUILD","ORIGINAL_GUARD36_SOURCE_BUILD")===newLoop);
 ok("Hash/UTF8 helpers literal",D.source.slice(0,D.source.indexOf("async function observeOriginalGuard36"))===D.parentSource.slice(0,D.parentSource.indexOf("async function observeOriginalGuard35")));
 ok("No obsolete current entry/command/origin",!D.source.includes("observeOriginalGuard35(")&&!D.source.includes("/p196-original-guard35-")&&!D.source.includes('origin:"ORIGINAL_GUARD35_SOURCE_BUILD"'));
 ok("Current plan literal embedded",D.source.includes(" const pp="+JSON.stringify(D.planPin)+";"));
 const fp=JSON.parse(JSON.stringify(b));for(const op of D.planInverse.operations){if(op.after_present)fp[op.field]=op.after;else delete fp[op.field];}
 eq("Complete plan forward reconstruction",fp,p);
 const rp=JSON.parse(JSON.stringify(p));for(const op of [...D.planInverse.operations].reverse()){if(op.before_present)rp[op.field]=op.before;else delete rp[op.field];}
 eq("Complete plan reverse reconstruction",rp,b);
 for(const key of Object.keys(b).filter(k=>!D.planInverse.operations.some(op=>op.field===k)))eq("Literal parent plan field "+key,p[key],b[key]);
 eq("Current frozen triple",p.frozen,D.frozen);
 eq("Plan manifest identity",p.manifest,D.manifestPin);eq("Plan selection identity",p.selection,D.selectionPin);eq("Plan interface identity",p.interface,D.interfacePin);
 eq("Plan complete freeze",p.current_control_review.freeze,D.freezePin);
 eq("Native counts literal",m.counts,b.counts);eq("Plan counts literal",p.counts,b.counts);
 eq("Native source rows literal",m.build_order,D.parentManifest.build_order);
 eq("Native type descriptors literal",m.public_type_audits_by_module,D.parentManifest.public_type_audits_by_module);
 eq("Plan targets literal",p.targets,b.targets);
 for(const [i,t] of m.build_order.entries()){
  const pt=p.targets[i],d=H.textPin(JSON.stringify(sorted(t)));
  eq("Complete original target digest "+i,pt.whole_target_digest,{sha256:d.sha256,bytes:d.bytes});
  eq("Exact source row "+i,pt.source,t.source);eq("Exact full type driver "+i,pt.driver,t.public_type_audit);
 }
 ok("Same58/19/75/61 scope",p.counts.restored_qualified_objects===58&&p.targets.length===19&&p.targets.reduce((n,t)=>n+t.driver.public_type_count,0)===75&&p.targets.reduce((n,t)=>n+t.ordered_audits.length,0)===61);
 ok("Same source/driver bytes",p.targets.reduce((n,t)=>n+t.source.bytes,0)===232310&&p.targets.reduce((n,t)=>n+t.driver.source.bytes,0)===99038);
 eq("Exact historical35 snapshot",{closure:D.closed35Pin,controller_failure:D.failed35Pin},p.guard35_pre_entry_snapshot);
 eq("Manifest historical35 snapshot",m.guard35_pre_entry_snapshot,p.guard35_pre_entry_snapshot);
 eq("Authority historical35 snapshot",a.guard35_pre_entry_snapshot,p.guard35_pre_entry_snapshot);
 eq("Interface historical35 snapshot",D.interface.historical35_pre_entry_binding.snapshot,p.guard35_pre_entry_snapshot);
 eq("History full paths",p.historical_guard35_pre_entry_failure.paths,{closure:"ROOT_ORIGINAL35_PRE_ENTRY_CLOSURE.json",controller_failure:"ORIGINAL35_CONTROLLER_FAILURE.json"});
 ok("Root history schema and status",c.schema==="P196_ROOT_ORIGINAL35_PRE_ENTRY_CLOSURE_V1"&&c.status==="CLOSED_ORIGINAL35_PRE_ENTRY_FAILURE_ZERO_SOURCE_OR_TYPE_ENTRY");
 ok("Root history original run",c.run_id===53101158695&&c.job_id===164434244347&&c.attempt===1&&c.workflow_run_number===1);
 ok("Historical35 has no complete source partition",c.source_result_partition_complete===false&&p.historical_guard35_pre_entry_failure.source_result_partition_complete===false);
 eq("Historical35 zero-entry facts",c.execution_facts,{failed_in_validate_inputs_before_restoration:true,official_sdk_install_started:false,source_processes:0,provider_processes:0,imported_type_processes:0,consumed_source_ids:[],new_object_admissions:0,new_full_type_admissions:0,actual_result_observer_invocations:0});
 ok("Root history closed27/0",c.comparisons===27&&c.checks.length===27&&c.checks.every(x=>x.ok===true)&&c.findings.length===0);
 eq("History current960 context",c.unchanged_consumption_context,p.current_consumption_context);
 eq("History unchanged pool",c.unchanged_qualified_pool,p.historical_guard35_pre_entry_failure.qualified_pool);
 eq("History failure linkage",c.controller_failure,D.failed35Pin);
 ok("Failure exact no-entry schema",f.schema==="P196_ORIGINAL_GUARD_CONTROLLER_FAILURE_V1"&&f.error_type==="RuntimeError"&&f.confirmed_process_starts.length===0&&f.consumed_markers.length===0&&f.automatic_retry_allowed===false&&f.historical_registry_or_ledger_writes===0);
 eq("Historical19 unentered rows",c.unentered_selected_sources,p.targets.map(t=>({index:t.index,module:t.module,source:t.source,driver:t.driver.source,status:"NOT_STARTED_DUE_TO_PRE_ENTRY_CONTROLLER_FAILURE"})));
 ok("Native retains both historical records",D.validate.includes('(OUT/"ROOT_ORIGINAL35_PRE_ENTRY_CLOSURE.json").write_bytes(preentry35_raw)')&&D.validate.includes('(OUT/"ORIGINAL35_CONTROLLER_FAILURE.json").write_bytes(failure35_raw)'));
 ok("Native and observer bind input snapshot",D.validate.includes('"guard35_pre_entry_snapshot":m["guard35_pre_entry_snapshot"]')&&D.source.includes("  guard35_pre_entry_snapshot:P.guard35_pre_entry_snapshot,"));
 ok("Native main intentionally has no35 batch/cache snapshot",!D.main.includes("guard35_pre_entry_snapshot"));
 ok("Observer intentionally has no35 batch/cache snapshot",!D.source.includes("record.guard35_pre_entry_snapshot")&&!D.source.includes("batch.guard35_pre_entry_snapshot")&&!D.source.includes("cache.guard35_pre_entry_snapshot"));
 ok("Exact history bytes required",D.source.includes("await json(h35.paths.closure,P.guard35_pre_entry_snapshot.closure)")&&D.source.includes("await json(h35.paths.controller_failure,P.guard35_pre_entry_snapshot.controller_failure)"));
 ok("No new35 copy helper or admission snapshot",!Object.hasOwn(p,"adopted_guard35")&&!Object.hasOwn(p,"guard35_consumption_snapshot"));
 eq("Copied34 schema literal",p.adopted_guard34.expected_result.schema,"P196_GUARD35_ADOPTED_GUARD34_COPY_RESULT_V1");
 eq("Old38 omission catalogue literal",p.prior_carrier_catalog,b.prior_carrier_catalog);
 eq("Uppercase selectors literal",p.declaration_schema_adapters,b.declaration_schema_adapters);
 eq("Complete schema current counts",D.schema.current_scope,D.parentSchema.current_scope);
 ok("Recorded six cases reused without current execution",D.caseRecord.added_reader.cases===6&&D.caseRecord.added_reader.passed===6&&D.caseRecord.post_rebind_case_executions===0);
 return{schema:"P196_GUARD36_OBSERVER_CURRENT_STATIC_CHECKS_V1",status:checks.every(x=>x.pass)?"PASS":"FINDINGS",comparisons:checks.length,findings:checks.filter(x=>!x.pass),checks,preservation:{reader_bytes:H.textPin(cut(D.source,begin,end)).bytes,source_type_disposition_bytes:H.textPin(newLoop).bytes,source_regions:D.inverse.regions.length,plan_fields:D.planInverse.operations.length},execution:{actual_observer_calls:0,synthetic_case_reruns:0,native_source_provider_type_or_controller_calls:0,original_endpoint_requests:0,ref_changes:0}};
}

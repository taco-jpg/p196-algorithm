/* Focused current329 source/data checks. No Python, Lean, provider or native execution. */
function verifyN4SpatialRetained329Host(input,U) {
 const checks=[],ok=(c,s)=>{if(!c)throw Error("Retained329: "+s);checks.push({check:s,status:"PASS"});};
 const canon=x=>x===null||typeof x!=="object"?JSON.stringify(x):Array.isArray(x)?"["+x.map(canon).join(",")+"]":"{"+Object.keys(x).sort().map(k=>JSON.stringify(k)+":"+canon(x[k])).join(",")+"}";
 const eq=(a,b)=>canon(a)===canon(b),pin=x=>({bytes:x.bytes,computed_git_blob:x.computed_git_blob||x.git_blob,sha256:x.sha256});
 const identity=b=>U.rawIdentity(U.utf8Encode(b,U.LIMITS.logical_record_bytes));
 const checked=(e,s)=>{U.assertIdentity(identity(e.body),e.record,s);ok(true,s);return e.body;};
 function replay(before,after,stages,label){
  let b=before;for(const t of stages)for(const p of (t.positions_utf16||[t.position_utf16]).slice().reverse()){if(b.slice(p,p+t.before.length)!==t.before)throw Error(label+" forward "+t.label);b=b.slice(0,p)+t.after+b.slice(p+t.before.length);}
  ok(b===after,label+" full forward");
  for(const t of stages.slice().reverse()){const ps=t.positions_utf16||[t.position_utf16],d=t.after.length-t.before.length;for(let j=ps.length-1;j>=0;j--){let p=ps[j]+j*d;if(b.slice(p,p+t.after.length)!==t.after)throw Error(label+" inverse "+t.label);b=b.slice(0,p)+t.before+b.slice(p+t.after.length);}}
  ok(b===before,label+" full inverse");
 }
 const inv=input.inverse,map={};for(const p of inv.files){checked(p.before,"before "+p.path);checked(p.after,"after "+p.path);replay(p.before.body,p.after.body,p.stages,p.path);map[p.path]=p.after;}
 const dir=input.directory,host=map[dir+"/n4_spatial_host.py"].body,s=JSON.parse(map[dir+"/host-spec.json"].body),wf=map[dir+"/workflow.inactive.yml"].body,act=JSON.parse(map[dir+"/run-activation.json"].body),p=s.parent,q=JSON.parse(map[s.component.directory+"/scope.json"].body);
 ok(inv.file_pairs===15&&inv.changed_pairs===4&&inv.literal_pairs===11&&inv.main_stages===23&&inv.main_positions===86,"15 complete runtime pairs /23 stages/86 positions");
 const d=inv.authority_derivation;replay(d.before,d.after,d.stages,"failed329 reader derivation");
 ok(host.includes(d.after)&&d.stage_count===23&&d.position_count===162,"complete authority inserted,23 stages162 positions");
 const old=JSON.parse(checked(input.prior_failed_spec,"actual329 producer spec")),producer=checked(input.prior_failed_controller,"actual329 producer controller");
 checked(input.prior_failed_workflow,"actual329 producer workflow");checked(input.baseline_controller,"prior N4 host");
 ok(s.source_files.length===11&&s.source_files.every(r=>eq(pin(r),map[r.path].record)),"all current source pins resolve to complete bodies");
 ok(map[s.component.directory+"/fresh2.py"].record.computed_git_blob==="a28b31b54072046def6b68ccf7a9bbf61a966e19"&&map[s.component.directory+"/scope.json"].record.computed_git_blob==="03d79e54bf631bbcd67315577418bbf428cd5405","unchanged reviewed retry controller/scope");
 ok(map[s.component.directory+"/run-binding.inactive.json"].record.computed_git_blob==="9c86f199e1d415435e3f273d253c6cf7cd05b2d2","unchanged inactive retry binding");
 ok(s.component.index==="6a9fd39790d284b165d69d12d66eac497415e5c7"&&s.component.independent_review_index==="ef2603c9c95aa97dd9125eae3a6d6c7e3dd5f85f","exact retry author and peer");
 ok(q.targets[0].source.git_blob==="3d02955862ed2cd7ce231e2959026833ff5b79ff"&&q.targets[1].source.git_blob==="07931447f45f57d19d32a7da3333c0e3693cab30","exact repaired N4 and unchanged spatial");
 ok(q.targets[0].audit.git_blob==="aec016117c26f5c24601173be1af376c776f2804"&&q.targets[1].audit.git_blob==="a950288f604f1985e57e0dfbf9a7ebf030f76125","literal full7/full9 audits");
 ok(eq(s.native_limits,q.limits)&&eq(s.preparation_limits,q.preparation_limits)&&eq(s.component.retry_budget,q.retry_budget),"literal finite caps and prior326 budgets");
 ok(eq(q.retry_budget.aggregate_debit,{wall_seconds:10,cpu_seconds:1})&&eq(q.retry_budget.per_module_debits.map(x=>[x.wall_seconds,x.cpu_seconds]),[[2,1],[0,0]]),"conservative326 aggregate/module debits preserved");
 ok(q.retry_budget.earlier_spatial_minus_nine_charge_reset===false&&q.retry_budget.original326_spatial_not_started===true,"earlier spatial history not reset");
 ok(s.counts.parent_objects===25&&s.counts.parent_context_files===60&&s.counts.new_source_compiles===2&&s.counts.new_object_replays===2&&s.counts.new_full_audits===2&&s.counts.explicit_arguments===16&&s.counts.native_stages===6&&s.counts.final_objects===27&&s.counts.final_context_files===66,"exact2/full2/16/6 and25/60→27/66");
 ok(s.counts.canonical_ledger_entries_added===0&&s.counts.accepted_dependency_compiles===0&&s.counts.accepted_dependency_replays===0,"no accepted-prefix replay/build or ledger entries");
 const observed={};for(const[k,e]of Object.entries(input.actual)){checked(e,"saved329 "+k);observed[k]=k==="log"?e.body:JSON.parse(e.body);}
 const terminal=observed.terminal,custody=observed.custody,decoded=observed.decoded,originalAct=observed.activation;
 ok(terminal.run.id===p.run_id&&terminal.run.head_sha===p.source_commit&&terminal.run.conclusion==="failure"&&terminal.run.run_attempt===1,"actual329 terminal source/run/failure");
 ok(terminal.jobs.jobs.length===1&&terminal.jobs.jobs[0].id===p.job_id&&terminal.jobs.jobs[0].conclusion==="failure","actual numeric job");
 const art=terminal.artifacts.artifacts.find(x=>x.id===p.artifact.id);
 ok(art&&art.size_in_bytes===p.artifact.bytes&&art.digest==="sha256:"+p.artifact.sha256&&art.name===p.artifact_name,"actual current329 provider descriptor");
 ok(p.artifact.id===17955152834&&p.artifact.bytes===3921399371&&p.artifact.sha256==="a6bc4ff08d3c17282455e2765c16a0de7812cfc4a760a285183efe764e60a23b","exact sole329 carrier");
 ok(eq(pin(p.binding),custody.console.binding_record)&&p.payload_files===439&&p.regular_files===440,"artifact-only binding and439+1 closure");
 ok(custody.console.status==="COMPLETE_OUTPUT_INVENTORY"&&custody.console.custody_errors===0&&custody.console.unverified_files===0&&eq(custody.console.fallback_upload_paths,[])&&!custody.console.native_acceptance,"complete custody distinct from native acceptance");
 ok(custody.console.whole_current326_verified&&custody.console.retained_compact320_verified,"actual nested326 and compact verified observations");
 ok(observed.log.includes(custody.exact_custody_line)&&observed.log.includes(custody.upload_root_line)&&p.upload_root_observation.line===custody.upload_root_line&&p.upload_prefix===old.paths.output_directory+"/","exact original upload root and fixed producer prefix");
 ok(eq(p.retained_current326.artifact,old.parent.artifact)&&eq(p.retained_current326.binding,old.parent.binding)&&p.retained_current326_member===old.paths.archive&&p.retained_compact_member===old.paths.compact_archive,"nested326 and compact identities/paths preserved");
 ok([17954721593,17953300472,17951617177].every(n=>s.forbidden_artifact_ids.includes(n))&&!s.forbidden_artifact_ids.includes(p.artifact.id),"all historical endpoints forbidden");
 ok(eq(p.workflow,old.workflow)&&p.root_host_review===originalAct.root_host_review&&p.fresh_carrier_clearance===originalAct.fresh_carrier_clearance&&p.base_commit===originalAct.base_commit,"actual329 prior activation bindings");
 const expected={};for(const r of old.source_files)expected[r.path]=pin(r);expected[old.workflow.controller_path]=input.prior_failed_controller.record;expected[old.workflow.spec_path]=input.prior_failed_spec.record;expected[old.workflow.inactive_path]=input.prior_failed_workflow.record;
 ok(Object.keys(expected).length===43&&eq(expected,p.reviewed_source_records),"complete43 original source records");
 ok(p.current_jobs_metadata_member===old.current_job_metadata.raw_receipt_member&&p.current_job_member==="receipts/current-job-binding.json","actual current-job member paths");
 ok(producer.includes('schema="'+p.source_gate_schema+'"')&&producer.includes('"schema": "'+p.collector_schema+'"')&&producer.includes('"schema": "'+p.original_host_result_schema+'"'),"exact producer source/collector/result schema literals");
 const raw={};for(const f of decoded.files){const bytes=U.decodeCanonicalBase64(f.base64,U.LIMITS.logical_record_bytes);U.assertIdentity(U.rawIdentity(bytes),f.record);const body=U.utf8Decode(bytes);raw[f.member]={record:f.record,body,value:f.member.endsWith(".json")?U.parseLosslessJSON(body).value:null};ok(eq(p.observed_raw_records["child/evidence/"+f.member],f.record),"genuine raw member "+f.member);}

 ok(Object.keys(raw).length===14&&decoded.file_count===14&&decoded.raw_bytes===244059&&decoded.errors.length===0&&input.decoder_reproduction.exact&&eq(input.decoder_reproduction.record,input.actual.decoded.record),"lossless saved raw14 reconstruction");
 const attempt=raw["attempt-result.json"].value,stage=raw["stage-results/01-compile.json"].value,si=raw["stage-inputs/01-compile.json"].value,proc=raw["stages/01-compile/process-result.json"].value,restored=raw["compact25-validation.json"].value,merged=raw["accepted28-validation.json"].value;
 ok(attempt.schema==="p196-original18-six-return-oldest-attempt-v1"&&attempt.status===p.original_host_result_status&&eq(attempt.failure,p.observed_native_failure),"genuine failedSix attempt");
 ok(["source_commit","base_commit","run_id","job_id","attempt"].every(k=>eq(attempt[k],p[k])),"actual failedSix source/run/job tuple");
 ok(eq(attempt.accepted_fresh_modules,{})&&eq(attempt.present_fresh_objects,{})&&attempt.last_started_stage==="01-compile"&&attempt.completed_stage_records.length===1,"one attempted compile and zero accepted/present objects");
 ok(eq(pin(attempt.completed_stage_records[0].record),raw["stage-results/01-compile.json"].record),"failed stage receipt join");
 ok(stage.process===null&&stage.context_after===null&&stage.observed_axioms===null&&stage.canonical_replay_key===null&&!stage.ledger_written&&!stage.trace_synthesized,"no invented post-stage process/context/axioms/key");
 ok(stage.module===p.failed_native.module&&si.source.git_blob===p.failed_native.source&&eq(si.context_before,stage.context_before),"actual failed source and input snapshot");
 ok(Object.keys(stage.context_before).length===83&&Object.keys(stage.context_before).filter(k=>k.endsWith(".olean")).length===28,"genuine28-object83-file pre-stage context");
 ok(proc.returncode===1&&proc.status==="FAILED"&&!proc.timed_out&&!proc.warning_seen&&!proc.stream_limit_exceeded&&proc.raw_streams_complete&&proc.cleanup_error===null,"genuine process failure flags");
 ok(proc.elapsed_seconds.source===p.failed_native.elapsed_seconds_literal&&eq(proc.command,stage.command),"elapsed literal and exact command");
 for(const stream of ["stdout","stderr"])ok(eq(pin(proc[stream]),raw["stages/01-compile/"+stream+".bin"].record),"actual failed compiler "+stream);
 ok(!raw["n4-ilean-original.json"]&&!raw["fresh2-acceptance.json"]&&!raw["original18-six-acceptance.json"],"no invented N4 sidecar or success receipt in current329");
 ok(restored.schema==="p196-original18-six-base-parent-validation-v1"&&restored.retained_objects===25&&restored.retained_context_files===60&&eq(restored.native_parent,q.admitted_parent),"actual historical25 restoration");
 ok(merged.schema==="p196-original18-six-accepted-supplier-merge-v1"&&Object.keys(merged.merged_context).length===71&&Object.keys(merged.merged_objects).length===28,"actual historical28 supplier merge");
 ok(eq(merged.base_parent_context,restored.parent_context_epoch)&&eq(merged.base_parent_objects,restored.parent_object_epoch),"historical25→28 exact epoch join");
 ok(Object.entries(merged.merged_context).every(([k,v])=>eq(v,stage.context_before[k]))&&Object.entries(merged.merged_objects).every(([k,v])=>eq(v,stage.context_before[k.replace(/\./g,"/")+".olean"])),"module-keyed objects match physical pre-stage paths");
 ok([merged.accepted_source_compiles,merged.accepted_object_replays,merged.accepted_audit_reruns,merged.canonical_entries_added,merged.new_mathematical_credit,merged.provider_requests].every(n=>n===0),"historical supplier merge carries zero new credit or rerun");
 ok(host.includes('gate = self.component.FreshTwo(')&&!host.includes('gate = self.component.OriginalSix(')&&host.includes('component_spec["retry_budget"] == spec["component"]["retry_budget"]'),"only unchanged retry component and prior-cost guard");
 ok(host.includes('p["current326_validation_member"]')&&host.includes('"p196-original18-six-current326-transport-validation-v1"')&&producer.includes('"WHOLE326_ALL_BOUND_MEMBERS_AND_CARRIED323_COMPACT320_AUTHENTICATED"'),"literal old326 validation constructor");
 ok(host.includes('and prior["original326_post_failed_stage_context_claim"] is None')&&host.includes('and prior["N4_partial_ilean_installed"] is False'),"old N4 failure remains diagnostic");
 ok(host.includes('for module in [p["failed_native"]["module"], *p["failed_native"]["unstarted_modules"]]:')&&p.failed_native.unstarted_modules.length===5,"all failed/unstarted six fresh object names excluded");
 ok(host.includes('elif member == p["retained_current326_member"]:')&&host.includes('destination = None')&&host.includes('destination = nested'),"only compact extracted; nested326 streamed without copy");
 ok(host.includes('set(members) == set(binding["files"]) | {p["binding"]["member"]}')&&host.includes('records[member] = self.stream_member(archive, info, expected, destination)')&&host.includes('len(records) == p["regular_files"]'),"complete exact member set and whole-byte identity joins");
 ok(host.includes('len(p["observed_raw_records"]) == 14')&&host.includes('Current329 archive changed during complete-member authentication'),"all observed raw pins and stable archive epoch");
 ok(host.includes('"ORIGINAL317_BASE25_PLUS_THREE_SEPARATELY_ADMITTED_COMPONENT_SUPPLIERS"')&&host.includes('"new_component_dependency_scope": "EXACT_ORIGINAL317_PARENT25"'),"historical28 distinct from newly restored25");
 ok(s.paths.archive==="original/current329.zip"&&s.paths.compact_archive==="retained/compact320.zip"&&s.explicit_local_historical_archive_materializations===1&&s.recursive_history_copies===0,"one whole329 and one bounded local compact");
 ok(host.includes('path = self.acquire(token)\n        self.authenticate_current329(path)\n        self.execute_component()'),"whole parent authentication before component entry");
 ok(host.includes('ast.parse(own_raw')&&host.includes('ast.parse(body.decode("utf-8")'),"hosted AST/import gate retained");
 ok(host.includes('schema="p196-n4-spatial-retained329-source-gate-v1"')&&host.includes('"p196-n4-spatial-retained329-complete-custody-v1"')&&host.includes("N4_SPATIAL329_CUSTODY"),"distinct current329 source/custody namespace");
 ok(host.includes('"observed_N4_ilean": files.get')&&host.includes('"observed_N4_ilean_receipt": files.get')&&s.component.N4_auxiliary_ilean.part_of_strict_context===false,"N4 actual auxiliary ilean collection outside strict66");
 ok(host.indexOf("# Observe the small original counter")<host.indexOf("# Rename each owned tree")&&host.includes('UNVERIFIED_DIAGNOSTIC_BYTES'),"early counters and partial failure custody");
 ok(wf.includes("include-hidden-files: true")&&wf.includes("compression-level: 0")&&wf.includes("if: always()")&&wf.includes("timeout-minutes: 60"),"hidden files and complete failure upload retained");
 ok(wf.includes(s.workflow.active_path)&&wf.includes(s.workflow.packet_directory+"/")&&wf.includes(s.component.directory+"/"),"isolated branch/path trigger and both source directories");
 ok(wf.includes(map[dir+"/n4_spatial_host.py"].record.computed_git_blob)&&wf.includes(map[dir+"/host-spec.json"].record.computed_git_blob),"workflow exact host/spec pins");
 ok(act.workflow_git_blob===map[dir+"/workflow.inactive.yml"].record.computed_git_blob&&act.controller_git_blob===map[dir+"/n4_spatial_host.py"].record.computed_git_blob&&act.spec_git_blob===map[dir+"/host-spec.json"].record.computed_git_blob&&act.parent_artifact_id===p.artifact.id,"inactive activation exact selected pins");
 ok(["base_commit","root_host_review","fresh_carrier_clearance","owner_review_82","owner_review_295","owner_review_356"].every(k=>act[k]===null)&&act.state==="INACTIVE_SOURCE_ONLY","all future Root/owner controls unbound");
 ok(Object.values(s.future_current_execution).every(x=>x===null),"future native source/run/job/artifact all NULL");
 ok(eq(pin(s.component.controller),map[s.component.directory+"/fresh2.py"].record)&&eq(pin(s.component.spec),map[s.component.directory+"/scope.json"].record)&&eq(pin(s.component.binding_template),map[s.component.directory+"/run-binding.inactive.json"].record),"three exact component interface pins");
 ok(map[dir+"/helpers/custody_transport.py"].record.computed_git_blob==="cfacdfe98ddd58095f33d78d23ab0fdf83ac8ed5","literal safe transport helper");
 const hostClass=host.slice(host.indexOf("class N4SpatialHost("),host.indexOf("\ndef collect(spec):"));
 for(const m of ["remaining","auth_headers","current_job","response_parent","acquire","zip_members","read_member","stream_member","normalized_upload_members"])ok(!hostClass.includes("    def "+m+"("),"inherited transport unchanged "+m);
 return {schema:"p196-n4-spatial-retained329-author-source-checks-v1",status:"PASS_SOURCE_ONLY",check_count:checks.length,checks,
 selected:{controller:map[dir+"/n4_spatial_host.py"].record,spec:map[dir+"/host-spec.json"].record,workflow:map[dir+"/workflow.inactive.yml"].record,activation:map[dir+"/run-activation.json"].record},
 scope:{modules:2,endpoints:2,arguments:16,stages:6,parent_objects:25,parent_files:60,final_objects:27,final_files:66},
 actual329:{source:p.source_commit,run:p.run_id,job:p.job_id,artifact:p.artifact,raw_files:14,accepted_fresh_objects:0},
 qualification:"Pure-JS source/data checks. Current329 ZIP/binding and binaries remain unacquired. No Python, AST, controller, Lean, provider, native or ref execution; no old component/native suite rerun."};
}

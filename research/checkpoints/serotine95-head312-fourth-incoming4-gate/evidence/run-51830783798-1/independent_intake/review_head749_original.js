"use strict";
function reviewHead749Original(input, U) {
 const checks=[],stable=x=>x===null||typeof x!=="object"?JSON.stringify(x):Array.isArray(x)?"["+x.map(stable).join(",")+"]":"{"+Object.keys(x).sort().map(k=>JSON.stringify(k)+":"+stable(x[k])).join(",")+"}";
 const eq=(a,b)=>stable(a)===stable(b),check=(id,ok)=>checks.push({id,status:ok?"PASS":"FAIL"});
 const req=p=>{if(!input.members[p])throw Error("Required original member missing: "+p);return input.members[p];},data=p=>req(p).data;
 const e=input.expected,t=e.selected[0],cfg=input.carrier,accepted=data(t.members.accepted_module),cohort=data("accepted-targets.json"),result=data("native-attempt-result.json"),context=data("dependency-context.json"),scope=data("controls/scope.json"),closure=data("controls/PROJECT_CLOSURE.json"),inventory=data("actual-context-inventory.json"),runtime=data("actual-provider-files/runtime_manifest.json"),manifest=data("artifact-bindings.json"),memberMap=input.originalMembers.members,index=input.index.entries,zip=input.zip;
 check("whole_original_zip_identity",zip.bytes===cfg.bytes&&zip.sha256===cfg.sha256&&zip.git_blob===cfg.git_blob);
 check("complete_consecutive_chunk_stream",input.stream.finished===true&&input.stream.next_index===17&&input.stream.bytes===cfg.bytes&&input.stream.receipts.length===17);
 check("fixed_archive_caps",zip.bytes<=e.contract.transport_limits.archive_bytes&&zip.uncompressed_bytes<=e.contract.transport_limits.total_uncompressed_bytes&&index.length<=e.contract.transport_limits.zip_members);
 check("complete_central_member_count",index.length===224&&input.originalMembers.member_count===224&&zip.central_count===224);
 check("unique_safe_original_paths",new Set(index.map(x=>x.path)).size===224&&index.every(x=>x.path&&!x.path.startsWith("/")&&!x.path.includes("\\")&&!x.path.split("/").includes("..")));
 check("exact_manifest_count",Object.keys(manifest.files).length===223&&input.originalMembers.manifest_pin_count===223);
 check("original_manifest_pin",req("artifact-bindings.json").sha256===input.originalMembers.original_manifest_sha256);
 check("original_manifest_head_base",manifest.head===e.head&&manifest.base===scope.activation_base&&manifest.mode==="standalone");
 check("complete_manifest_coverage",eq(Object.keys(manifest.files).sort(),index.map(x=>x.path).filter(x=>x!=="artifact-bindings.json").sort()));
 check("selected_members_inflated_once",input.selectedInflations.length===30&&input.selectedInflations.length===Object.keys(input.members).length&&new Set(input.selectedInflations.map(x=>x.path)).size===30);
 for(const z of index){
  const m=memberMap[z.path],h=input.range.headers[z.path];
  check("zip_local_central_member:"+z.path,!!m&&!!h&&z.bytes===m.bytes&&z.compressed_bytes===m.compressed_bytes&&z.crc32===m.crc32&&z.method===m.compression&&z.bytes<=e.contract.transport_limits.member_bytes&&z.local_offset===h.local_offset&&z.data_offset===h.data_offset);
  check("manifest_and_carrier_pin:"+z.path,z.path==="artifact-bindings.json"?m.sha256===input.originalMembers.original_manifest_sha256:!!manifest.files[z.path]&&manifest.files[z.path].bytes===m.bytes&&manifest.files[z.path].sha256===m.sha256);
 }
 for(const p of e.contract.required_original_members)check("required_original_member:"+p,!!input.members[p]);
 for(const m of input.selectedInflations){
  const orig=memberMap[m.path],actual=req(m.path);
  check("selected_inflated_identity:"+m.path,["bytes","sha256","git_blob","crc32"].every(k=>m[k]===orig[k]&&actual[k]===m[k]));
 }
 const run=input.api.run,job=input.api.job,artifact=input.api.artifact;
 check("original_run_identity",run.id===e.run&&run.head_sha===e.head&&run.run_attempt===1&&run.status==="completed"&&run.conclusion==="success");
 check("original_job_identity",job.id===e.job&&job.run_id===e.run&&job.head_sha===e.head&&job.run_attempt===1&&job.status==="completed"&&job.conclusion==="success");
 check("original_branch_identity",run.head_branch===scope.activation_branch&&job.head_branch===scope.activation_branch);
 check("original_artifact_identity",artifact.id===e.artifact&&artifact.size_in_bytes===cfg.bytes&&artifact.digest==="sha256:"+cfg.sha256&&artifact.expired===false&&artifact.workflow_run.id===e.run&&artifact.workflow_run.head_sha===e.head);
 const identity=data("actual-run-identity.json");
 check("native_run_identity",identity.github_run_id===String(e.run)&&identity.github_run_attempt==="1"&&identity.github_job==="standalone"&&identity.source_commit===e.head&&identity.full_cohort_acceptance_present===true);
 check("original_acceptance_observation_exact",eq(accepted,t.original_accepted_observation));
 check("accepted_module_and_cohort_exact",eq(cohort.modules,{[t.module]:accepted})&&accepted.status==="STANDALONE_ACCEPTED_MODULE"&&cohort.status==="STANDALONE_ACCEPTED_ALL_TARGETS");
 check("target_origin_preserved",accepted.original_source_packet_commit===t.source.native_snapshot&&accepted.source_commit===e.head&&scope.source_commit===t.source.native_snapshot);
 check("selected_target_and_counts",scope.new_module_count===1&&scope.new_endpoint_count===1&&scope.new_native_stages===3&&scope.targets.length===1&&scope.targets[0].module===t.module&&eq(scope.targets[0].endpoints,t.endpoints));
 check("only_target_native_execution",result.native_stage_count===3&&eq(result.completed_modules,[t.module])&&Object.keys(result.produced_objects).length===1&&cohort.native_processes===3&&cohort.strict_compilations===1&&cohort.official_same_object_replays===1&&cohort.imported_audit_processes===1);
 check("native_result_complete",result.status==="STANDALONE_ACCEPTED_ALL_TARGETS"&&eq(result.receipts,accepted.stage_receipts));
 check("genuine_null_trace_and_replay_key",accepted.trace===null&&accepted.canonical_replay_key===null);
 check("zero_old_native_credit",["old_module_builds","old_module_replays","old_mathematical_credit"].every(k=>cohort[k]===0&&accepted[k]===0)&&context.old_builds===0&&context.old_replays===0&&inventory.original_dependency_native_calls===0);
 check("zero_trace_ledger_tool_synthesis",cohort.new_trace_files===0&&cohort.new_ledger_entries===0&&cohort.new_tool_builds===0&&cohort.canonical_verifier_invoked===false&&accepted.ledger_written===false&&context.lake_trace_synthesized===false&&context.ledger_written===false);
 for(const [kind,path,pin] of [["source",t.members.source,t.source],["source_original",t.members.original_source,t.source],["audit",t.members.audit,t.audit],["audit_original",t.members.original_audit,t.audit]])check("original_"+kind+"_identity",["bytes","sha256","git_blob"].every(k=>req(path)[k]===pin[k]));
 check("source_original_copy_equal",req(t.members.source).content===req(t.members.original_source).content);
 check("audit_original_copy_equal",req(t.members.audit).content===req(t.members.original_audit).content);
 check("original_object_identity",req(t.members.object).bytes===t.object.bytes&&req(t.members.object).sha256===t.object.sha256&&eq(accepted.object,{bytes:t.object.bytes,sha256:t.object.sha256})&&eq(result.produced_objects[t.module],accepted.object));
 const source=req(t.members.source).content,audit=req(t.members.audit).content;
 check("actual_direct_imports",eq(Array.from(source.matchAll(/^import\s+(\S+)\s*$/gm),m=>m[1]),t.imports));
 const short=t.endpoints[0].split(".").pop(),smark="theorem "+short,si=source.indexOf(smark),extracted=si<0?null:source.slice(si+smark.length,source.indexOf(":=",si)).trim(),ai=audit.indexOf("\nexample\n"),auditType=ai<0?null:audit.slice(ai+"\nexample\n".length,audit.indexOf(":=",ai)).trim();
 check("complete_public_type_exact",extracted===t.full_public_types[t.endpoints[0]]&&U.utf8encode(extracted).length===629);
 check("complete_imported_type_exact",auditType===extracted);
 check("full_audit_application",audit.includes(t.endpoints[0]+"\n    s L ha h0 h1 h2"));
 check("source_audit_axiom_commands",eq(Array.from(source.matchAll(/^#print axioms\s+(\S+)\s*$/gm),m=>m[1]),t.endpoints)&&eq(Array.from(audit.matchAll(/^#print axioms\s+(\S+)\s*$/gm),m=>m[1]),t.endpoints));
 check("no_unverified_kernel_bypass",!/\b(sorry|admit|native_decide|implemented_by)\b/.test(source+"\n"+audit));
 const review=req("controls/reviews/Head749.COMBINED_REVIEW.json"),rv=review.data;
 check("genuine_source_review_bytes",["bytes","sha256","git_blob"].every(k=>review[k]===t.source_api_review[k]));
 check("genuine_source_review_origin",rv.schema==="p196-independent-source-api-review-v1"&&rv.reviewed_commit===t.source.origin_commit&&rv.source.path===t.source.origin_path&&rv.audit.path===t.audit.origin_path&&rv.checks_failed===0&&rv.blockers.length===0);
 check("source_review_full_types",eq(rv.full_public_types,t.full_public_types)&&eq(rv.full_expanded_types,t.full_public_types)&&eq(data("controls/FULL_TYPE_INVENTORY.json").types,t.full_public_types));
 const root=req("controls/actual-root-control-review.json"),rootPin=scope.root_control_review;
 check("genuine_original_control_review_bytes",["bytes","sha256","git_blob"].every(k=>root[k]===rootPin[k]));
 check("original_control_review_pass",root.data.checks_failed===0&&root.data.blockers.length===0&&root.data.new_native_stages===3&&root.data.old_module_count===10);
 const cm=req("controls/prepare_head312_fourth_gate.py");
 check("original_controller_pin",cm.bytes===52793&&cm.sha256==="38286a5759ca55f632384928e239bcd6654cc0778041a3e55385319a3975c450"&&cm.git_blob==="fb3d5504653a41833ae17db5a70d9b68c2566f1e");
 check("actual_context_digest",req("dependency-context.json").sha256===accepted.dependency_context_sha256&&cohort.dependency_context_sha256===accepted.dependency_context_sha256);
 check("scope_digest",req("controls/scope.json").sha256===context.scope_sha256&&context.scope_sha256===cohort.scope_sha256);
 check("ten_original_project_modules",Object.keys(context.dependencies).length===10&&context.old_module_count===10&&closure.old_module_count===10&&closure.old_modules.length===10&&context.source_object_files===20&&cohort.old_source_object_files_unchanged===20);
 check("original_composite_restored_only",context.old_composite_module_count===1&&context.partial_object_count===0&&cohort.restored_composite_module_count===1&&cohort.resumed_original_compile_replay_stages===0);
 check("project_closure_digest",req("controls/PROJECT_CLOSURE.json").sha256===context.project_closure_sha256);
 for(const old of closure.old_modules){
  const dep=context.dependencies[old.module];
  check("old_context_identity:"+old.module,!!dep&&dep.source.bytes===old.source_bytes&&dep.source.sha256===old.source_sha256&&dep.object.bytes===old.object_bytes&&dep.object.sha256===old.object_sha256&&eq(inventory.files[dep.source_relative_path],dep.source)&&eq(inventory.files[dep.object_relative_path],dep.object));
 }
 check("same_new_target_inventory",eq(inventory.files[t.module.replace(/\./g,"/")+".lean"],{bytes:t.source.bytes,sha256:t.source.sha256})&&eq(inventory.files[t.module.replace(/\./g,"/")+".olean"],accepted.object));
 check("runtime_toolchain_identity",runtime.schema==="p196-runtime-export-v1"&&runtime.toolchain==="leanprover/lean4:v4.19.0"&&runtime.checker_sha256===context.toolchain.checker.sha256&&runtime.lean_sha256===context.toolchain.lean.sha256);
 for(const standard of context.standard_imports){
  const rr=runtime.files.find(x=>x.path==="runtime/toolchain/lib/lean/"+standard.module+".olean");
  check("preserved_standard_object:"+standard.module,!!rr&&rr.sha256===standard.sha256&&standard.path.endsWith("/"+rr.path));
 }
 const composite=req("controls/continuation/HEAD74_COMPOSITE_INTAKE.json"),comp=composite.data,special=e.contract.special_dependency_provenance.Head74;
 check("original_head74_descriptor_bytes",["bytes","sha256","git_blob"].every(k=>composite[k]===special.existing_descriptor[k])&&context.head74_composite_binding_sha256===composite.sha256);
 check("head74_composite_schema",comp.schema==="p196-head74-composite-intake-bound-v1"&&comp.trace===null&&comp.canonical_replay_key===null);
 check("head74_object_preserved",eq(context.dependencies[t.imports[0]].object,special.current_original_dependency_object)&&eq(context.original_composite.object,special.current_original_dependency_object));
 const oc=context.original_composite;
 check("head74_separate_original_runs",oc.original_compile_replay_run===51812133932&&oc.corrected_audit_run===51821057275&&oc.original_compile_replay_head==="0bdecf294837b0a0b832667d4cd336b687209385"&&oc.corrected_audit_head==="04136fe07f83ae13b013f92237f71671a257a3fa");
 check("head74_no_reexecution",["new_audits","new_compilations","new_replays","new_mathematical_credit"].every(k=>oc[k]===0));
 check("head74_three_original_receipts",eq(oc.original_stage_receipts,[{name:"03-compile",sha256:"57b3394559a6696cff1714ca03ab027953da8049b38fea9c8e49cd176a33c4ff",status:"PASS"},{name:"03-replay",sha256:"41f3ee3f7a3ae2db93f110e37068b3eede1083c9154397d5999e8751a1bfdf58",status:"PASS"},{name:"01-audit",sha256:"5262ab9444ff6cbf46ae63f05b11eea654687857831b30d91b521270a569819e",status:"PASS"}]));
 check("head74_failed_audit_preserved",oc.original_failed_audit.status==="FAILED"&&oc.original_failed_audit.sha256==="5b4f4ab3108775f04bb7e20f00378b0b0edea5870fe5e1f00ed65cc816e38854"&&oc.original_cohort_status==="FAILED");
 check("head74_existing_intake_reused",oc.original_intake_review.commit==="1651a11050065747ef6a1b5f4a24628778de89aa"&&oc.original_intake_review.checks_failed===0&&oc.original_intake_review.sha256==="90590455f6c614a06e58a55225a09953f30e799aa44cfd30d9d73366ce54d503");
 const expectedAxioms=["Classical.choice","Quot.sound","propext"];
 let priorStart=data("native-attempt-started.json").started_at_epoch,priorAggregate=0;
 check("original_attempt_start_identity",data("native-attempt-started.json").head===e.head&&data("native-attempt-started.json").scope_sha256===context.scope_sha256);
 for(let i=0;i<3;i++){
  const q=t.members.stages[i],rec=req(q.receipt),r=rec.data,start=data(q.started),log=req(q.log),obs=t.original_stage_observations[i];
  check("original_receipt_digest:"+r.name,rec.sha256===q.sha256&&accepted.stage_receipts[i].sha256===rec.sha256);
  check("original_receipt_observation:"+r.name,eq(r,obs));
  check("strict_stage_success:"+r.name,r.module===t.module&&r.kind===["compile","replay","audit"][i]&&r.status==="PASS"&&r.returncode===0&&r.timed_out===false&&r.interrupted===false&&r.failure===null&&r.warning_seen===false);
  check("exact_started_receipt:"+r.name,["command","cwd","environment","direct_dependency_bindings","source_hashes_before","object_hashes_before","kind","module"].every(k=>eq(start[k],r[k]))&&start.source_sha256===t.source.sha256);
  check("strict_limits:"+r.name,eq(r.cpu_affinity,[0])&&r.address_space_limit_bytes===8589934592&&start.timeout_seconds>0&&start.timeout_seconds<=1200&&r.elapsed_seconds>=0&&r.elapsed_seconds<1200&&r.aggregate_wall_seconds<1200);
  check("serial_original_stages:"+r.name,start.started_at_epoch>=priorStart&&r.aggregate_wall_seconds>=priorAggregate);
  priorStart=start.started_at_epoch;priorAggregate=r.aggregate_wall_seconds;
  check("strict_environment:"+r.name,r.environment.LEAN_NUM_THREADS==="1"&&r.environment.KERNEL_REPLAY_JOBS==="1"&&r.environment.KERNEL_REPLAY_BATCH_SIZE==="1"&&r.environment.LC_ALL==="C");
  check("original_same_context:"+r.name,r.dependency_context_sha256===req("dependency-context.json").sha256&&eq(r.direct_dependency_bindings,{[t.imports[0]]:special.current_original_dependency_object}));
  check("original_source_unchanged:"+r.name,eq(r.source_hashes_before,{[t.module]:t.source.sha256})&&eq(r.source_hashes_after,r.source_hashes_before));
  check("original_same_object:"+r.name,eq(r.object_hashes_after,{[t.module]:accepted.object})&&(i===0?r.object_hashes_before[t.module]===null:eq(r.object_hashes_before,r.object_hashes_after)));
  check("original_log_digest:"+r.name,log.sha256===r.log_sha256&&!/\b(sorryAx|warning:|error:)\b/.test(log.content));
  if(i===1){
   check("official_checker_command",eq(r.command,[context.toolchain.checker.path,"-v",t.module])&&accepted.checker.sha256===context.toolchain.checker.sha256);
   check("official_replay_log",log.content==="replaying "+t.module+"\n");
  }else{
   check("strict_lean_flags:"+r.name,eq(r.command.slice(0,5),[context.toolchain.lean.path,"-j1","-DautoImplicit=false","-DElab.async=false","-DwarningAsError=true"]));
   const parsed=Array.from(log.content.matchAll(/'([^']+)' depends on axioms: \[([^\]]*)\]/g),m=>({endpoint:m[1],axioms:m[2].split(",").map(x=>x.trim()).sort()}));
   check("actual_axiom_inventory:"+r.name,parsed.length===1&&parsed[0].endpoint===t.endpoints[0]&&eq(parsed[0].axioms,expectedAxioms)&&eq(accepted.observed_axioms[t.endpoints[0]],expectedAxioms));
  }
 }
 const failed=checks.filter(x=>x.status!=="PASS");
 return {schema:"p196-head749-original-member-native-validation-v1",status:failed.length?"ORIGINAL_BYTE_VALIDATION_FAILED":"ORIGINAL_BYTES_AND_NATIVE_RECEIPTS_VALIDATED",checks_passed:checks.length-failed.length,checks_failed:failed.length,checks,original_module:t.module,endpoints:t.endpoints,full_public_types:t.full_public_types,full_expanded_types:t.full_public_types,observed_axioms:accepted.observed_axioms,original_native_stage_receipts:accepted.stage_receipts,original_dependency_context_sha256:req("dependency-context.json").sha256,original_receipt_validator_invocations:1,new_native_calls:0,accepted_proof_replays:0,original_artifact_endpoint_requests:0,prior_intake_validator_reexecutions:0,blockers:failed.map(x=>x.id)};
}

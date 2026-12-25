"use strict";
function reviewBoundary3Original(I,U){
 const stable=x=>x===null||typeof x!=="object"?JSON.stringify(x):Array.isArray(x)?"["+x.map(stable).join(",")+"]":"{"+Object.keys(x).sort().map(k=>JSON.stringify(k)+":"+stable(x[k])).join(",")+"}";
 const eq=(a,b)=>stable(a)===stable(b),checks=[],C=(id,p)=>checks.push({id,status:p?"PASS":"FAIL"}),M=p=>{if(!I.members[p])throw Error("Missing original member "+p);return I.members[p];},J=p=>M(p).data;
 const E=I.expected,A=J("accepted-targets.json"),N=J("native-attempt-result.json"),D=J("dependency-context.json"),S=J("controls/scope.json"),P=J("controls/DEPENDENCY_CLOSURE.json"),R=J("actual-provider-files/runtime_manifest.json"),V=J("actual-context-inventory.json"),F=J("artifact-bindings.json"),Z=I.index.entries;
 C("fixed_original_case",E.run===51844442989&&E.job===160282493031&&E.head==="043c5f4ed16ac4cdb6ff27e296ab05565c4f4b73"&&E.artifact===17871995210&&E.archiveBytes===54681896&&E.archiveSHA==="3dbf76a7b9157f057285e9c486e01f1d5e3929faff9472699343da69306394fa");
 const storage=reviewBoundary3ChunkStorage(I,U);checks.push(...storage.checks);
 C("whole_original_zip",I.zip.bytes===54681896&&I.zip.sha256===E.archiveSHA&&I.carrierZipGit===null&&I.zip.git_blob===I.chunks.computed_original_zip_git_blob);
 C("27_chunks_completed_once",I.stream.finished&&I.stream.next_index===27&&I.stream.receipts.length===27&&I.stream.bytes===54681896&&I.binaryRequests.length===27&&I.binaryRequests.every((r,i)=>r.index===i&&r.status==="VERIFIED_AND_STREAMED"));
 C("fixed_chunk_map",I.chunks.schema==="p196-exact-consecutive-zip-chunks-v2"&&I.chunks.bytes===54681896&&I.chunks.sha256===E.archiveSHA&&I.chunks.original_zip_git_blob===null&&I.chunks.original_zip_path===null&&I.chunks.computed_original_zip_git_blob===I.zip.git_blob&&I.chunks.chunk_bytes===2097152&&I.chunks.chunk_count===27&&I.chunks.chunks.length===27&&I.chunks.chunks.every((p,i)=>p.bytes===(i===26?155944:2097152)));
 for(let i=0;i<27;i++){const p=I.chunks.chunks[i],r=I.stream.receipts[i];C("consecutive_chunk_identity:"+i,p.index===i&&p.offset===i*2097152&&r.index===i&&r.offset===p.offset+p.bytes&&["bytes","sha256","git_blob"].every(k=>r[k]===p[k]));}
 C("actual_complete_directory_and_manifest",Z.length===I.map.member_count&&Z.length>0&&Z.length<=255&&Object.keys(F.files).length===Z.length-1);
 C("uploader_observation_is_separate",E.observed_uploader_file_count===255&&E.actual_directory_count===null);
 C("fixed_caps",I.zip.bytes<=67108864&&I.zip.uncompressed_bytes<=268435456&&Z.length<=255);
 C("complete_manifest_coverage",eq(Object.keys(F.files).sort(),Z.map(x=>x.path).filter(x=>x!=="artifact-bindings.json").sort()));
 C("unique_outer_member_names",new Set(Z.map(x=>x.path)).size===Z.length);
 C("manifest_digest_and_head",M("artifact-bindings.json").sha256===I.originalManifest.sha256&&F.head===E.head&&F.base===S.activation_base&&F.mode==="standalone");
 C("65_selected_inflations_once",I.inflations.length===65&&Object.keys(I.members).length===65&&new Set(I.inflations.map(x=>x.path)).size===65&&eq(I.inflations.map(x=>x.path).sort(),E.required_members.slice().sort())&&eq(Object.keys(I.members).sort(),E.required_members.slice().sort()));
 C("original_failed_stage_and_target_trace_members_absent",E.required_absent_members.every(p=>!Z.some(x=>x.path===p)));
 for(const z of Z){
  const m=I.map.members[z.path],h=I.range.headers[z.path],f=z.path==="artifact-bindings.json"?I.originalManifest:F.files[z.path];
  C("outer_directory_join:"+z.path,!!m&&!!h&&m.bytes===z.bytes&&m.compressed_bytes===z.compressed_bytes&&m.compression===z.method&&m.crc32===z.crc32&&h.local_offset===z.local_offset&&h.data_offset===z.data_offset);
  C("original_manifest_identity:"+z.path,!!f&&f.bytes===m.bytes&&f.sha256===m.sha256);
 }
 for(const m of I.inflations){
  const pin=I.map.members[m.path],actual=M(m.path);
  C("inflated_original_identity:"+m.path,["bytes","sha256","crc32"].every(k=>m[k]===pin[k]&&actual[k]===m[k])&&actual.git_blob===m.git_blob&&m.git_blob===pin.git_blob);
 }
 const API=I.apiArtifact,job=I.apiJob,ID=J("actual-run-identity.json");
 C("immutable_original_artifact_metadata",API.id===E.artifact&&API.size_in_bytes===54681896&&API.digest==="sha256:"+E.archiveSHA&&!API.expired&&API.workflow_run.id===E.run&&API.workflow_run.head_sha===E.head);
 C("immutable_original_job_success",job.id===E.job&&job.run_id===E.run&&job.status==="completed"&&job.conclusion==="success");
 C("original_acceptance_root_identity",I.originalAcceptance.activation===E.head&&I.originalAcceptance.run_id===E.run&&I.originalAcceptance.job_id===E.job&&I.originalAcceptance.attempt===1);
 C("actual_native_identity",ID.source_commit===E.head&&ID.github_run_id===String(E.run)&&ID.github_run_attempt==="1"&&ID.github_job==="standalone"&&ID.mode==="standalone"&&ID.full_cohort_acceptance_present===true&&ID.canonical_verifier_invoked===false&&ID.canonical_ledger_written===false);
 C("fixed_three_targets_three_endpoints_nine_stages",S.targets.length===3&&S.new_module_count===3&&S.new_endpoint_count===3&&S.new_native_stage_count===9&&A.native_processes===9&&A.strict_compilations===3&&A.official_same_object_replays===3&&A.endpoint_count===3&&A.explicit_imported_types===3&&N.native_stage_count===9);
 C("three_original_audits_present",E.selected.every((t,i)=>t.members.stages[2].receipt==="stages/0"+(i+1)+"-audit.json"&&J(t.members.stages[2].receipt).kind==="audit"&&J(t.members.stages[2].receipt).status==="PASS"));
 C("accepted_cohort_and_result",A.status==="STANDALONE_ACCEPTED_ALL_TARGETS"&&N.status==="STANDALONE_ACCEPTED_ALL_TARGETS"&&eq(N.completed_modules,E.selected.map(t=>t.module))&&Object.keys(A.modules).length===3);
 C("cohort_origin_identity",A.source_commit===E.head&&A.original_source_packet_commit===S.source_commit&&E.selected.every(t=>t.source.native_snapshot===S.source_commit));
 C("no_original_proof_repetition",A.old_module_builds===0&&A.old_module_replays===0&&A.old_mathematical_credit===0&&D.old_builds===0&&D.old_replays===0&&V.original_dependency_native_calls===0);
 C("no_synthetic_trace_or_ledger",A.new_trace_files===0&&A.new_ledger_entries===0&&A.new_tool_builds===0&&A.canonical_verifier_invoked===false&&A.canonical_replay_ledger_used===false&&D.lake_trace_synthesized===false&&D.ledger_written===false);
 C("original_context_digest",M("dependency-context.json").sha256===A.dependency_context_sha256&&A.dependency_context_sha256===E.context_sha256&&D.head===E.head&&D.status==="RESTORED_ORIGINAL_ACCEPTED_CONTEXT");
 C("exact_saved_original_frozen_scope",eq(S,E.scope_expected)&&eq(S,I.originalAcceptance.scope));
 for(const [path,pin] of Object.entries(E.control_pins))C("immutable_original_control:"+path,["bytes","sha256","git_blob"].every(k=>M(path)[k]===pin[k]));
 C("scope_digest",M("controls/scope.json").sha256===D.scope_sha256&&D.scope_sha256===A.scope_sha256&&S.status==="FROZEN");
 C("eight_original_project_context",D.old_module_count===8&&Object.keys(D.dependencies).length===8&&P.old_modules.length===8&&P.old_module_count===8&&D.source_object_files===16&&A.old_source_object_files_unchanged===16&&eq(P.old_modules,E.old_project_modules.map(x=>x.module))&&eq(S.selected_old_modules,P.old_modules));
 C("project_closure_digest",M("controls/DEPENDENCY_CLOSURE.json").sha256===D.full_closure_sha256&&D.full_closure_sha256===S.full_closure_sha256);
 C("original_two_closure_digest",M("controls/original-two-dependency-closure.json").sha256===D.closure_sha256);
 for(const [path,key] of [["ORIGINAL_TWO_INTAKE.json","intake_sha256"],["ALIGNMENT_INTAKE.json","alignment_intake_sha256"],["ADDITIONAL_INTAKES.json","additional_intakes_sha256"]])C("unchanged_existing_intake_binding:"+path,M("controls/"+path).sha256===D[key]);
 for(const old of E.old_project_modules){
  const d=D.dependencies[old.module];
  C("old_context_identity:"+old.module,!!d&&eq(d.source,old.source)&&eq(d.object,old.object)&&eq(V.files[d.source_relative_path],d.source)&&eq(V.files[d.object_relative_path],d.object));
 }
 C("original_toolchain_identity",R.toolchain==="leanprover/lean4:v4.19.0"&&R.checker_sha256===D.toolchain.checker.sha256&&R.lean_sha256===D.toolchain.lean.sha256&&D.checker_source_commit==="e11f65c651edd58d68ba260015d2bfde5102cd7f");
 const std=R.files.find(x=>x.path==="runtime/toolchain/lib/lean/Std.olean"),standard={};
 for(const d of D.standard_imports){
  const r=R.files.find(x=>x.path==="runtime/toolchain/lib/lean/"+d.module+".olean");C("standard_object:"+d.module,!!r&&r.sha256===d.sha256&&d.path.endsWith("/"+r.path));if(r)standard[d.module]={bytes:r.bytes,sha256:r.sha256};
 }
 C("exact_Std_runtime_object",std&&std.bytes===17800&&std.sha256==="7d3771da25b893da62564bf8198487ff28f01af5cbd410be88d493a4921b2bb1");
 const rc=M("controls/ROOT_CONTROL_REVIEW.json"),rp=S.root_control_review;
 C("genuine_original_root_control_review",["bytes","sha256","git_blob"].every(k=>rc[k]===rp[k])&&rc.data.status==="PASS"&&rc.data.checks_failed===0&&rc.data.blockers.length===0&&rc.data.reviewed_source_snapshot===S.source_commit);
 C("exact_original_controller",M("controls/prepare_fourth_producers4_gate.py").bytes===89832&&M("controls/prepare_fourth_producers4_gate.py").sha256==="2cbb8140c8e7f84d4acd89d9d6f0bdfb7e25f9d1cc8dfd5b6f2999b6af35720d"&&M("controls/prepare_fourth_producers4_gate.py").git_blob==="af681321dd095043a1646517244b040987ff2127"&&["bytes","sha256"].every(k=>M("controls/prepare_fourth_producers4_gate.py")[k]===rc.data.controller[k]));
 let priorStart=J("native-attempt-started.json").started_at_epoch,priorAggregate=0;
 C("attempt_start_identity",J("native-attempt-started.json").head===E.head&&J("native-attempt-started.json").scope_sha256===D.scope_sha256);
 const fulltypes={},observed={};
 const allSources=Object.fromEntries(E.selected.map(t=>[t.module,t.source.sha256]));
 for(let ti=0;ti<3;ti++){
  const t=E.selected[ti],accepted=J(t.members.accepted_module),target=S.targets[ti],obj={bytes:t.object.bytes,sha256:t.object.sha256},src=M(t.members.source),audit=M(t.members.audit);
  C("accepted_original_observation:"+t.module,eq(accepted,t.original_accepted_observation)&&eq(A.modules[t.module],accepted)&&eq(N.produced_objects[t.module],obj));
  C("original_source_origin:"+t.module,target.source_origin_commit===t.source.origin_commit&&target.source_origin_path===t.source.origin_path&&target.audit_origin_commit===t.audit.origin_commit&&target.audit_origin_path===t.audit.origin_path&&accepted.original_source_packet_commit===t.source.native_snapshot);
  C("null_trace_key:"+t.module,accepted.trace===null&&accepted.canonical_replay_key===null);
  C("zero_old_credit_in_module:"+t.module,accepted.old_module_builds===0&&accepted.old_module_replays===0&&accepted.old_mathematical_credit===0&&accepted.canonical_verifier_invoked===false&&accepted.ledger_written===false);
  for(const [role,path,pin]of[["source",t.members.source,t.source],["source_origin_copy",t.members.original_source,t.source],["audit",t.members.audit,t.audit],["audit_origin_copy",t.members.original_audit,t.audit]])C(role+"_exact:"+t.module,["bytes","sha256","git_blob"].every(k=>M(path)[k]===pin[k]));
  C("source_and_audit_original_copies:"+t.module,src.content===M(t.members.original_source).content&&audit.content===M(t.members.original_audit).content);
  C("original_object_exact:"+t.module,M(t.members.object).bytes===obj.bytes&&M(t.members.object).sha256===obj.sha256&&eq(accepted.object,obj));
  C("actual_source_imports:"+t.module,eq(Array.from(src.content.matchAll(/^import\s+(\S+)\s*$/gm),m=>m[1]),t.imports)&&eq(target.imports,t.imports));
  const review=M("controls/"+t.source_api_review.local_file);
  C("genuine_source_review_bytes:"+t.module,["bytes","sha256","git_blob"].every(k=>review[k]===t.source_api_review[k]));
  C("genuine_source_review_origin:"+t.module,review.data.schema==="p196-independent-source-api-review-v1"&&review.data.reviewed_commit===t.source.origin_commit&&review.data.source.path===t.source.origin_path&&review.data.audit.path===t.audit.origin_path&&review.data.checks_failed===0&&review.data.blockers.length===0);
  for(const fqn of t.endpoints){
   const marker="theorem "+fqn.split(".").pop(),at=src.content.indexOf(marker),type=at<0?null:src.content.slice(at+marker.length,src.content.indexOf(":=",at)).trim(),a=Array.from(audit.content.matchAll(/\bexample\s+([\s\S]*?)\s*:=/g),m=>m[1].trim());
   C("full_public_type:"+fqn,type===t.full_public_types[fqn]&&review.data.full_public_types[fqn].trim()===type&&target.public_source_type.slice(target.public_source_type.indexOf("\n")+1).trim()===type);
   C("full_imported_type:"+fqn,a.includes(type)&&review.data.full_expanded_types[fqn].trim()===type);
   const typeBytes=U.utf8encode(type);C("full_type_original_pin:"+fqn,typeBytes.length===t.full_type_pins[fqn].bytes&&U.sha256(typeBytes)===t.full_type_pins[fqn].sha256);fulltypes[fqn]=type;
  }
  C("complete_source_audit_axiom_queries:"+t.module,eq(Array.from(src.content.matchAll(/^#print axioms\s+(\S+)\s*$/gm),m=>m[1]),t.endpoints)&&eq(Array.from(audit.content.matchAll(/^#print axioms\s+(\S+)\s*$/gm),m=>m[1]),t.endpoints));
  const direct={};for(const n of t.imports){
   if(D.dependencies[n])direct[n]=D.dependencies[n].object;
   else if(standard[n])direct[n]=standard[n];
   else{const earlier=E.selected.slice(0,ti).find(x=>x.module===n);if(!earlier)throw Error("Unbound or non-earlier genuine import "+n);const earlierAccepted=J(earlier.members.accepted_module),originalObject=M(earlier.members.object);direct[n]={bytes:originalObject.bytes,sha256:originalObject.sha256};C("same_run_earlier_accepted_dependency:"+t.module+"<-"+n,earlierAccepted.status==="STANDALONE_ACCEPTED_MODULE"&&eq(earlierAccepted.object,direct[n])&&eq(earlierAccepted.stage_receipts,N.receipts.slice(3*(earlier.target_index-1),3*earlier.target_index))&&earlierAccepted.dependency_context_sha256===M("dependency-context.json").sha256);}
  }
  const receiptPins=[];
  for(let k=0;k<3;k++){
   const s=t.members.stages[k],record=M(s.receipt),r=record.data,start=J(s.started),log=M(s.log),name=s.receipt.replace(/^stages\//,"").replace(/\.json$/,""),kind=["compile","replay","audit"][k],observation=t.original_stage_observations[k],projected={...observation};delete projected.name;
   C("wrapper_path_and_original_json:"+name,observation.name===name&&r.kind===kind&&!Object.prototype.hasOwnProperty.call(r,"name")&&eq(r,projected));
   C("original_receipt_digest:"+name,record.sha256===s.sha256&&accepted.stage_receipts[k].name===name&&accepted.stage_receipts[k].sha256===record.sha256);
   C("strict_original_stage:"+name,r.module===t.module&&r.status==="PASS"&&r.returncode===0&&r.failure===null&&!r.timed_out&&!r.interrupted&&!r.warning_seen);
   C("started_matches_original:"+name,["command","cwd","environment","kind","module","source_hashes_before","object_hashes_before","direct_dependency_bindings"].every(x=>eq(start[x],r[x]))&&start.source_sha256===t.source.sha256);
   C("unchanged_limits:"+name,eq(r.cpu_affinity,[0])&&r.address_space_limit_bytes===8589934592&&r.elapsed_seconds>=0&&r.elapsed_seconds<1200&&r.aggregate_wall_seconds<1200&&start.timeout_seconds>0&&start.timeout_seconds<=1200);
   C("strict_threads_and_context:"+name,r.environment.LEAN_NUM_THREADS==="1"&&r.environment.KERNEL_REPLAY_JOBS==="1"&&r.environment.KERNEL_REPLAY_BATCH_SIZE==="1"&&r.environment.LC_ALL==="C"&&r.environment.LEAN_PATH===r.cwd);
   C("original_serial_stage_order:"+name,start.started_at_epoch>=priorStart&&r.aggregate_wall_seconds>=priorAggregate);priorStart=start.started_at_epoch;priorAggregate=r.aggregate_wall_seconds;
   C("all_target_sources_unchanged:"+name,eq(r.source_hashes_before,allSources)&&eq(r.source_hashes_after,allSources));
   C("same_target_object:"+name,eq(r.object_hashes_after[t.module],obj)&&(kind==="compile"?r.object_hashes_before[t.module]===null:eq(r.object_hashes_before,r.object_hashes_after)));
   C("other_target_objects_unchanged:"+name,Object.keys(r.object_hashes_before).filter(n=>n!==t.module).every(n=>eq(r.object_hashes_before[n],r.object_hashes_after[n])));
   C("same_original_dependency_context:"+name,r.dependency_context_sha256===M("dependency-context.json").sha256&&accepted.dependency_context_sha256===r.dependency_context_sha256&&eq(r.direct_dependency_bindings,direct));
   C("original_log_hash_and_no_warning:"+name,log.sha256===r.log_sha256&&!/\b(sorryAx|warning:|error:)\b/.test(log.content));
   const command=kind==="replay"?[D.toolchain.checker.path,"-v",t.module]:[D.toolchain.lean.path,"-j1","-DautoImplicit=false","-DElab.async=false","-DwarningAsError=true",...(kind==="compile"?["-o",t.module.replace(/\./g,"/")+".olean",t.module.replace(/\./g,"/")+".lean"]:["ImportedAudit"+(ti+1)+".lean"])];
   C("exact_strict_command:"+name,eq(r.command,command)&&eq(accepted.checker,D.toolchain.checker));
   if(kind==="replay")C("official_replay_log:"+name,log.content==="replaying "+t.module+"\n");
   else{
    const axes=Object.fromEntries(Array.from(log.content.matchAll(/'([^']+)' depends on axioms: \[([^\]]*)\]/g),m=>[m[1],m[2].split(",").map(x=>x.trim()).filter(Boolean).sort()]));
    C("exact_observed_axioms:"+name,eq(axes,accepted.observed_axioms));Object.assign(observed,axes);
   }
   receiptPins.push({name,sha256:record.sha256,status:"PASS"});
  }
  C("cohort_slice_receipts:"+t.module,eq(accepted.stage_receipts,receiptPins)&&eq(N.receipts.slice(3*ti,3*ti+3),receiptPins));
 }
 C("finite1_genuine_Std_dependency",eq(E.selected[2].imports,["Std"])&&["compile","replay","audit"].every(k=>eq(J("stages/03-"+k+".json").direct_dependency_bindings,{Std:{bytes:17800,sha256:"7d3771da25b893da62564bf8198487ff28f01af5cbd410be88d493a4921b2bb1"}})));
 C("boundary_genuine_Foundation_dependency",eq(E.selected[0].imports,["P196.Foundations.LychrelDigitSums"])&&["compile","replay","audit"].every(k=>eq(J("stages/01-"+k+".json").direct_dependency_bindings,{"P196.Foundations.LychrelDigitSums":D.dependencies["P196.Foundations.LychrelDigitSums"].object})));
 C("forward17_exact_original_project_dependencies",eq(E.selected[1].imports,["P196.Actual196NongrowthAdjacency.OuterElevenNine010aThirdAlignment","P196.Actual196NongrowthAdjacency.OuterElevenNineFifthColumnPhysical","P196.Actual196NongrowthAdjacency.OuterElevenNineFifthColumnArithmetic"])&&E.selected[1].imports.every(m=>!!D.dependencies[m]));
 C("exact_three_full_types",Object.keys(fulltypes).length===3&&eq(Object.fromEntries(E.selected.flatMap(t=>Object.entries(t.full_public_types))),fulltypes));
 C("original_preflight_context",J("preflight.json").status==="PASS"&&J("preflight.json").head===E.head&&J("preflight.json").base===S.activation_base&&J("preflight.json").scope_sha256===D.scope_sha256&&eq(J("preflight.json").new_modules,E.selected.map(t=>t.module))&&eq(J("preflight.json").new_endpoints,E.selected.flatMap(t=>t.endpoints)));
 C("observed_axioms_standard_only",Object.values(observed).every(xs=>xs.every(x=>["Classical.choice","Quot.sound","propext"].includes(x))));
 const failed=checks.filter(c=>c.status!=="PASS");
 return{schema:"p196-boundary3-original-native-validation-v1",status:failed.length?"FAILED":"ORIGINAL_BYTES_AND_NINE_NATIVE_RECEIPTS_VERIFIED",checks_passed:checks.length-failed.length,checks_failed:failed.length,checks,blockers:failed.map(c=>c.id),full_public_types:fulltypes,full_expanded_types:fulltypes,observed_axioms:observed,core_validator_invocations:1,original_artifact_requests:0,new_native_calls:0,old_validator_reexecutions:0,consumer_limitations:[{module:E.selected[2].module,imports:["Std"],standard_object:standard.Std,legacy_project_only_reader_compatible:false,required:"A separately reviewed Std standard-import reader branch before downstream restoration; preserve exact source imports and runtime object."}]};
}

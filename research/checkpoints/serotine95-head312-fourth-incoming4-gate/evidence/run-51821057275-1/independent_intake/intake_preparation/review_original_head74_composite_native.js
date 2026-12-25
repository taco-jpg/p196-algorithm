function reviewCompositeHead74Evidence(input) {
  const {archive,priorArchive,priorNative,priorReport,rootRecord,expected}=input;
  const {texts,observations:members}=archive;
  const checks=[];
  const stable=x=>Array.isArray(x)?x.map(stable):x&&typeof x==="object"?Object.fromEntries(Object.keys(x).sort().map(k=>[k,stable(x[k])])):x;
  const eq=(a,b)=>JSON.stringify(stable(a))===JSON.stringify(stable(b));
  const ck=(id,ok,details)=>checks.push({id,status:ok?"PASS":"FAIL",details});
  const read=p=>{if(!(p in texts))throw Error("Missing authenticated original text: "+p);return JSON.parse(texts[p]);};
  const pin=p=>{if(!(p in members))throw Error("Missing authenticated original member: "+p);return members[p];};
  const bare=p=>({bytes:pin(p).bytes,sha256:pin(p).sha256});
  const identity=x=>({bytes:x.bytes,sha256:x.sha256,git_blob:x.git_blob,crc32:x.crc32});
  const mp=(m,s)=>m.replaceAll(".","/")+s;
  const axioms=log=>Object.fromEntries([...log.matchAll(/'([^']+)' depends on axioms:\s*\[([^\]]*)\]/g)].map(m=>[m[1],m[2].split(",").map(x=>x.trim()).filter(Boolean).sort()]));
  const manifest=read("artifact-bindings.json"),dep=read("dependency-context.json"),run=read("actual-run-identity.json"),out=read("native-attempt-result.json");
  const scope=read("controls/scope.json"),continuation=read("controls/continuation/ORIGINAL_CONTINUATION.json"),project=read("controls/PROJECT_CLOSURE.json"),closure=read("controls/minimal-dependency-closure.json"),inventory=read("controls/FULL_TYPE_INVENTORY.json");
  const M=expected.module,N=expected.failed_module,pp="original-partial/"+M+"/",sourcePath="actual-target-files/"+mp(M,".lean"),objectPath="actual-target-files/"+mp(M,".olean"),auditPath="actual-imported-audits/ImportedAudit1.lean.txt";
  const acceptedPath="accepted-modules/"+M+".json",accepted=read(acceptedPath),progress=read("original-partial-restoration.json");
  const oldDep=JSON.parse(priorArchive.texts["dependency-context.json"]),oldRun=JSON.parse(priorArchive.texts["actual-run-identity.json"]);
  const oldPartial=priorNative.results.find(x=>x.module===M);
  ck("archive_completed_once",archive.status==="PASS"&&archive.checks_failed===0&&archive.index.count===209,{status:archive.status,count:archive.index.count});
  ck("prior_intake_reused",priorNative.status==="PASS"&&priorNative.checks_failed===0&&priorReport.checks_failed===0&&priorReport.partial_full_acceptance===false,{module:M,prior_status:oldPartial.status});
  ck("manifest_run",manifest.head===expected.head&&manifest.mode==="standalone",{head:manifest.head,mode:manifest.mode});
  ck("manifest_208_exact_pins",Object.keys(manifest.files).length===208&&eq(Object.keys(manifest.files).sort(),Object.keys(members).filter(p=>p!=="artifact-bindings.json").sort()),208);
  for(const [p,v] of Object.entries(manifest.files))ck("manifest:"+p,v.bytes===pin(p).bytes&&v.sha256===pin(p).sha256,{bytes:v.bytes,sha256:v.sha256});
  ck("current_original_identity",run.source_commit===expected.head&&run.github_run_id===String(expected.run_id)&&run.github_run_attempt==="1"&&run.mode==="standalone",run);
  ck("original_root_identity",rootRecord.run_id===expected.run_id&&rootRecord.job_id===expected.job_id&&rootRecord.head===expected.head&&rootRecord.whole_run_status==="FAILED",{run:rootRecord.run_id,job:rootRecord.job_id,head:rootRecord.head});
  ck("no_current_canonical_credit",run.canonical_verifier_invoked===false&&run.canonical_ledger_written===false&&run.full_cohort_acceptance_present===false,false);
  ck("scope_exact_execution_plan",scope.status==="FROZEN"&&scope.source_commit===expected.source_packet_commit&&scope.targets.length===2&&scope.new_module_count===2&&scope.new_endpoint_count===3&&scope.old_module_count===9&&scope.new_native_stages===4&&scope.partial_object_count===1,{status:scope.status,source_commit:scope.source_commit,modules:scope.new_module_count,endpoints:scope.new_endpoint_count,old:scope.old_module_count,stages:scope.new_native_stages});
  ck("scope_audit_then_new_module",eq(scope.phase_schedule,[{module:M,stages:["audit"]},{module:N,stages:["compile","replay","audit"]}])&&scope.strict_compilations===1&&scope.official_same_object_replays===1&&scope.imported_audit_processes===2,scope.phase_schedule);
  ck("scope_original_ready",scope.original_progress_ready===true&&scope.original_run_id===expected.prior_run_id&&scope.original_head===expected.prior_head&&scope.authentic_original_receipt_binding===true,true);
  ck("scope_no_old_execution",scope.old_builds===0&&scope.old_replays===0&&scope.new_tool_builds===0&&scope.new_trace_files===0&&scope.new_ledger_entries===0&&scope.canonical_verifier_invoked===false,0);
  ck("scope_context_hash",dep.scope_sha256===pin("controls/scope.json").sha256,dep.scope_sha256);
  ck("continuation_context_hash",dep.original_continuation_sha256===pin("controls/continuation/ORIGINAL_CONTINUATION.json").sha256,dep.original_continuation_sha256);
  ck("continuation_original_identity",continuation.ready===true&&continuation.status==="ORIGINAL_BYTES_INDEPENDENTLY_ACCEPTED_FOR_CONTINUATION"&&continuation.original_run.id===expected.prior_run_id&&continuation.original_run.head_sha===expected.prior_head&&continuation.original_run.conclusion==="failure"&&continuation.original_cohort_status==="FAILED",{status:continuation.status,run:continuation.original_run});
  ck("prior_carrier_and_intake",continuation.actual_carrier_commit===expected.prior_carrier&&continuation.actual_intake_commit===expected.prior_intake_commit,{carrier:continuation.actual_carrier_commit,intake:continuation.actual_intake_commit});
  ck("continuation_no_preparation_execution",continuation.original_payload_downloads_in_preparation===0&&continuation.original_validator_invocations_in_preparation===0&&continuation.new_native_calls_in_preparation===0,0);
  ck("restored_context_cardinality",dep.status==="RESTORED_ORIGINAL_ACCEPTED_CONTEXT"&&dep.head===expected.head&&dep.old_module_count===9&&Object.keys(dep.dependencies).length===9&&dep.source_object_files===18&&dep.partial_object_count===1&&dep.partial_source_object_files===2,{status:dep.status,old:dep.old_module_count,files:dep.source_object_files,partial:dep.partial_object_count});
  ck("restored_context_no_new_old_proofs",dep.old_builds===0&&dep.old_replays===0&&dep.new_tool_builds===0&&dep.lake_trace_synthesized===false&&dep.ledger_written===false,0);
  const oldNames=Object.keys(oldDep.dependencies),acceptedOld=continuation.accepted_modules.map(x=>x.expected.module);
  ck("nine_old_names",eq(Object.keys(dep.dependencies).sort(),[...oldNames,...acceptedOld].sort())&&oldNames.length===7&&acceptedOld.length===2,{retained:oldNames,accepted_later:acceptedOld});
  for(const m of oldNames) {
    ck("old_context_identity:"+m,eq(dep.dependencies[m],oldDep.dependencies[m]),dep.dependencies[m]);
    const o=oldDep.original_input_provenance.find(x=>x.module===m),c=dep.original_input_provenance.find(x=>x.module===m);
    ck("old_provenance_identity:"+m,eq(c,o),{status:c?.status,trace:c?.original_trace_sha256,key:c?.canonical_replay_key});
  }
  for(const x of continuation.accepted_modules) {
    const m=x.expected.module,prior=priorNative.results.find(r=>r.module===m),c=dep.dependencies[m],cp="original-additional/"+m+"/";
    ck("accepted_dependency:"+m,prior?.full_acceptance===true&&eq(c.source,{bytes:prior.source.bytes,sha256:prior.source.sha256})&&eq(c.object,{bytes:prior.object.bytes,sha256:prior.object.sha256}),{source:c.source,object:c.object});
    ck("accepted_dependency_receipt_unchanged:"+m,eq(read(cp+"accepted-modules/"+m+".json"),JSON.parse(priorArchive.texts["accepted-modules/"+m+".json"])),prior.stage_receipts);
    ck("accepted_dependency_descriptor:"+m,x.accepted_module!==null&&x.cohort_receipt===null&&x.original_cohort_status==="FAILED"&&eq(x.expected_object,c.object),{module:m,cohort:x.original_cohort_status});
  }
  ck("runtime_unchanged",eq(dep.toolchain,oldDep.toolchain)&&dep.checker_source_commit===oldDep.checker_source_commit,dep.toolchain);
  ck("standard_runtime_unchanged",eq(dep.standard_imports,oldDep.standard_imports),dep.standard_imports);
  ck("runtime_closure_hashes",dep.checker_source_commit===closure.runtime.checker_commit&&["lean","checker"].every(k=>dep.toolchain[k].sha256===closure.toolchain[k].sha256),closure.runtime.checker_commit);
  ck("project_closure_hash",dep.project_closure_sha256===pin("controls/PROJECT_CLOSURE.json").sha256,dep.project_closure_sha256);
  ck("project_closure_old_nine",project.old_modules.length===9&&project.old_module_count===9&&eq(project.old_modules.map(x=>x.module).sort(),Object.keys(dep.dependencies).sort()),9);
  for(const x of project.old_modules)for(const role of ["source","object"])ck("project_pin:"+x.module+":"+role,eq(dep.dependencies[x.module][role],{bytes:x[role+"_bytes"],sha256:x[role+"_sha256"]}),dep.dependencies[x.module][role]);
  const copiedPrefixes=[pp,...acceptedOld.map(m=>"original-additional/"+m+"/")];
  for(const prefix of copiedPrefixes)for(const p of Object.keys(members).filter(x=>x.startsWith(prefix))) {
    const suffix=p.slice(prefix.length);
    if(suffix==="intake-review.json")ck("copied_prior_review:"+p,pin(p).bytes===expected.prior_review.bytes&&pin(p).sha256===expected.prior_review.sha256&&pin(p).git_blob===expected.prior_review.git_blob,pin(p));
    else ck("copied_prior_original:"+p,suffix in priorArchive.observations&&eq(identity(pin(p)),identity(priorArchive.observations[suffix]))&&(p in texts?texts[p]===priorArchive.texts[suffix]:true),suffix);
  }
  ck("nested_original_archive_identity",eq(bare("original-inputs/original-head749-partial-artifact.zip"),{bytes:8800225,sha256:"f0395ca3c56bc01c30db1fb3ea1918cbc1ee6a9927045e79dcd458801a90a465"})&&pin("original-inputs/original-head749-partial-artifact.zip").git_blob==="50a1ef712c6b87a779db7f675a3debd041854908","Existing original artifact; no nested validator invocation.");
  ck("progress_equal_in_all_original_records",eq(progress,dep.partial_progress)&&eq(progress,accepted.original_progress),{status:progress.status,module:progress.module});
  ck("progress_no_prior_acceptance",progress.status==="ORIGINAL_COMPILE_REPLAY_PASS_AUDIT_NOT_ACCEPTED"&&progress.prior_accepted_module_receipt===null&&progress.original_cohort_status==="FAILED"&&progress.new_compilations===0&&progress.new_replays===0&&progress.new_mathematical_credit===0,{status:progress.status});
  ck("progress_original_identity",progress.original_run_id===expected.prior_run_id&&progress.original_head===expected.prior_head&&progress.original_source_packet_commit===expected.prior_source_packet_commit&&progress.original_dependency_context_sha256===priorArchive.observations["dependency-context.json"].sha256,{run:progress.original_run_id,head:progress.original_head});
  ck("progress_prior_receipts",eq(progress.original_stage_receipts,oldPartial.stage_receipts),progress.original_stage_receipts);
  ck("progress_source_object",eq(progress.source,{bytes:oldPartial.source.bytes,sha256:oldPartial.source.sha256})&&eq(progress.object,{bytes:oldPartial.object.bytes,sha256:oldPartial.object.sha256}),progress.object);
  ck("progress_null_trace_key",progress.trace===null&&progress.canonical_replay_key===null,true);
  const oldSource=priorArchive.texts[sourcePath],oldAudit=priorArchive.texts["actual-imported-audits/ImportedAudit3.lean.txt"];
  ck("unchanged_head74_source",texts[sourcePath]===oldSource&&eq(identity(pin(sourcePath)),identity(oldPartial.source)),pin(sourcePath));
  ck("unchanged_head74_object",eq(identity(pin(objectPath)),identity(oldPartial.object)),pin(objectPath));
  ck("audit_namespace_delta_only",texts[auditPath]===oldAudit.replace("open Lychrel196 DecimalDigits FoldedDecimal\n","open Lychrel196 DecimalDigits FoldedDecimal OverflowCarryNormalization\n")&&pin(auditPath).bytes===oldPartial.audit.bytes+27,{old:oldPartial.audit.bytes,current:pin(auditPath).bytes});
  const target=scope.targets[0],failedTarget=scope.targets[1],review=read("controls/reviews/Head74AuditRepair.COMBINED_REVIEW.json");
  ck("current_target_pin",target.module===M&&target.source_origin_commit===expected.source_origin_commit&&target.audit_origin_commit===expected.source_origin_commit&&target.source_bytes===pin(sourcePath).bytes&&target.source_sha256===pin(sourcePath).sha256&&target.source_git_blob===pin(sourcePath).git_blob&&target.audit_bytes===pin(auditPath).bytes&&target.audit_sha256===pin(auditPath).sha256&&target.audit_git_blob===pin(auditPath).git_blob,{source:pin(sourcePath),audit:pin(auditPath)});
  ck("genuine_audit_review",review.schema==="p196-independent-source-api-review-v1"&&review.reviewed_commit===expected.source_origin_commit&&review.checks_failed===0&&review.blockers.length===0&&pin("controls/reviews/Head74AuditRepair.COMBINED_REVIEW.json").sha256==="0f9a80f7d17752414836eb5dd106bcf37f34734a2cc5fb575a288d6b6b4d3411",review.reviewed_commit);
  ck("target_source_imports",eq([...texts[sourcePath].matchAll(/^import (.+)$/gm)].map(x=>x[1]),target.imports),target.imports);
  ck("audit_import",eq([...texts[auditPath].matchAll(/^import (.+)$/gm)].map(x=>x[1]),[M]),M);
  ck("audit_queries",eq([...texts[auditPath].matchAll(/^#print axioms (.+)$/gm)].map(x=>x[1]),target.endpoints),target.endpoints);
  const examples=[...texts[auditPath].matchAll(/^example\b([\s\S]*?)\s*:=/gm)].map(x=>x[1].trim()),typeRecords=[];
  ck("two_full_audits",examples.length===2&&target.endpoints.length===2,2);
  for(let i=0;i<target.endpoints.length;i++){
    const fq=target.endpoints[i],name=fq.slice(M.length+1),prior=priorNative.full_type_inventory.types.find(x=>x.module===M&&x.name===name),full=inventory.types[fq];
    const re=new RegExp("^theorem "+name+"\\s+([\\s\\S]*?)\\s*:=\\s*by","m"),match=texts[sourcePath].match(re);
    ck("source_full_type:"+fq,!!match&&match[1].trim()===full.trim(),full);
    ck("audited_full_type:"+fq,examples[i]===full.trim()&&full===prior.full_public_type&&review.full_public_types[fq]===full,{bytes:prior.full_type_utf8_bytes});
    typeRecords.push({endpoint:fq,full_public_type:full,full_expanded_audit:examples[i],bytes:prior.full_type_utf8_bytes});
  }
  const sourceMap=Object.fromEntries(scope.targets.map(x=>[x.module,x.source_sha256])),objectMap={[M]:{bytes:pin(objectPath).bytes,sha256:pin(objectPath).sha256},[N]:null};
  const stageBindings=[];let aggregate=0;
  for(const [name,module,kind,status] of [["01-audit",M,"audit","PASS"],["02-compile",N,"compile","FAILED"]]){
    const stage=read("stages/"+name+".json"),start=read("stages/"+name+".started.json"),log=texts["logs/"+name+".log"],isPass=status==="PASS",starget=module===M?target:failedTarget;
    ck("stage_root_record:"+name,rootRecord.records.some(x=>x.kind==="HEAD117_STAGE"&&eq(x.data,{name,...stage})),name);
    ck("stage_identity:"+name,stage.module===module&&stage.kind===kind&&stage.status===status,{module,kind,status});
    ck("stage_outcome:"+name,isPass?stage.returncode===0&&stage.failure===null:stage.returncode===1&&stage.failure==="integrity: AssertionError: ",{returncode:stage.returncode,failure:stage.failure});
    ck("stage_no_timeout_interruption_warning:"+name,stage.timed_out===false&&stage.interrupted===false&&stage.warning_seen===false,true);
    ck("stage_resources:"+name,stage.address_space_limit_bytes===8589934592&&eq(stage.cpu_affinity,[0])&&stage.elapsed_seconds>=0&&stage.elapsed_seconds<=1200&&stage.aggregate_wall_seconds>=aggregate&&stage.aggregate_wall_seconds<=1200,{bytes:stage.address_space_limit_bytes,elapsed:stage.elapsed_seconds,aggregate:stage.aggregate_wall_seconds});
    aggregate=stage.aggregate_wall_seconds;
    ck("stage_current_context:"+name,stage.dependency_context_sha256===pin("dependency-context.json").sha256,stage.dependency_context_sha256);
    const direct=module===M?Object.fromEntries(target.imports.map(m=>[m,dep.dependencies[m].object])):{[M]:objectMap[M]};
    ck("stage_direct_imports:"+name,eq(stage.direct_dependency_bindings,direct),direct);
    ck("stage_source_preservation:"+name,eq(stage.source_hashes_before,sourceMap)&&eq(stage.source_hashes_after,sourceMap),sourceMap);
    ck("stage_object_preservation:"+name,eq(stage.object_hashes_before,objectMap)&&eq(stage.object_hashes_after,objectMap),objectMap);
    const flags=["-j1","-DautoImplicit=false","-DElab.async=false","-DwarningAsError=true"];
    const command=kind==="audit"?[dep.toolchain.lean.path,...flags,"ImportedAudit1.lean"]:[dep.toolchain.lean.path,...flags,"-o",mp(N,".olean"),mp(N,".lean")];
    ck("stage_strict_command:"+name,eq(stage.command,command),command);
    for(const key of ["command","cwd","environment","module","kind","source_hashes_before","object_hashes_before","direct_dependency_bindings"])ck("stage_started:"+name+":"+key,eq(start[key],stage[key]),key);
    ck("stage_started_pin_timeout:"+name,start.source_sha256===starget.source_sha256&&start.timeout_seconds>0&&start.timeout_seconds<=1200,{source:start.source_sha256,timeout:start.timeout_seconds});
    ck("stage_one_thread:"+name,["LEAN_NUM_THREADS","KERNEL_REPLAY_JOBS","KERNEL_REPLAY_BATCH_SIZE"].every(k=>stage.environment[k]==="1")&&stage.environment.LEAN_PATH===stage.cwd&&stage.environment.LC_ALL==="C",stage.environment);
    ck("stage_runtime_root:"+name,stage.environment.LEAN_SYSROOT===dep.toolchain.lean.path.slice(0,-9)&&stage.environment.PATH===dep.toolchain.lean.path.slice(0,-5)+":/bin:/usr/bin",{sysroot:stage.environment.LEAN_SYSROOT,path:stage.environment.PATH});
    ck("stage_log_hash:"+name,stage.log_sha256===pin("logs/"+name+".log").sha256,stage.log_sha256);
    if(isPass)ck("accepted_audit_log_clean",!/\berror:|\bwarning\s*:|declaration uses ['"]sorry/i.test(log)&&eq(axioms(log),oldPartial.observed_compile_axioms),axioms(log));
    else ck("failed_Head749_exact_diagnostic",(log.match(/error:/g)||[]).length===1&&log.includes("OuterSevenFourNinePredecessorThirds.lean:69:47: error: no goals to be solved"),log);
    stageBindings.push({name,sha256:pin("stages/"+name+".json").sha256,status});
  }
  ck("accepted_exact_original_root_record",eq(accepted,rootRecord.accepted_module)&&rootRecord.records.some(x=>x.kind==="HEAD74_RESUMED_ACCEPTANCE"&&eq(x.data,accepted)),acceptedPath);
  ck("accepted_composite_status",accepted.status==="STANDALONE_ACCEPTED_MODULE_WITH_ORIGINAL_COMPILE_REPLAY"&&accepted.module===M&&accepted.source_commit===expected.head&&accepted.original_source_packet_commit===expected.source_packet_commit,{status:accepted.status,head:accepted.source_commit});
  ck("accepted_source_object_identity",accepted.source_bytes===pin(sourcePath).bytes&&accepted.source_sha256===pin(sourcePath).sha256&&eq(accepted.object,objectMap[M]),accepted.object);
  ck("accepted_two_endpoints",eq(accepted.endpoints,target.endpoints)&&accepted.explicit_imported_types===2&&eq(accepted.observed_axioms,oldPartial.observed_compile_axioms),accepted.observed_axioms);
  ck("accepted_allowlisted_axioms",Object.values(accepted.observed_axioms).every(x=>eq(x,["Classical.choice","Quot.sound","propext"])),accepted.observed_axioms);
  ck("accepted_current_audit_only",accepted.current_strict_compilations===0&&accepted.current_official_replays===0&&accepted.current_imported_audits===1&&accepted.prior_full_acceptance===false,{compile:accepted.current_strict_compilations,replay:accepted.current_official_replays,audit:accepted.current_imported_audits});
  ck("accepted_no_old_new_credit",accepted.old_module_builds===0&&accepted.old_module_replays===0&&accepted.old_mathematical_credit===0&&accepted.canonical_verifier_invoked===false&&accepted.ledger_written===false,0);
  ck("accepted_null_trace_key",accepted.trace===null&&accepted.canonical_replay_key===null,true);
  ck("accepted_current_checker_context",eq(accepted.checker,dep.toolchain.checker)&&accepted.dependency_context_sha256===pin("dependency-context.json").sha256,accepted.checker);
  const wantedReceipts=[...oldPartial.stage_receipts.slice(0,2),stageBindings[0]];
  ck("accepted_mixed_run_receipts",eq(accepted.stage_receipts,wantedReceipts),wantedReceipts);
  ck("accepted_old_failed_audit_retained",eq(accepted.original_failed_audit,oldPartial.stage_receipts[2]),accepted.original_failed_audit);
  ck("accepted_three_provenance_records",accepted.stage_receipt_provenance.length===3,3);
  for(let i=0;i<3;i++){
    const p=accepted.stage_receipt_provenance[i],old=i<2,kind=["compile","replay","audit"][i],rp=old?pp+"stages/03-"+kind+".json":"stages/01-audit.json";
    ck("provenance_identity:"+kind,p.kind===kind&&p.execution===(old?"ORIGINAL_COMPLETED_STAGE":"CURRENT_CORRECTED_AUDIT")&&p.run_id===(old?expected.prior_run_id:expected.run_id)&&p.head===(old?expected.prior_head:expected.head)&&eq(p.receipt,wantedReceipts[i]),{run:p.run_id,head:p.head,execution:p.execution});
    ck("provenance_context:"+kind,p.dependency_context_sha256===pin(old?pp+"dependency-context.json":"dependency-context.json").sha256,p.dependency_context_sha256);
    ck("provenance_receipt_file:"+kind,old?p.receipt_file.local_evidence_path===rp&&p.receipt_file.bytes===pin(rp).bytes&&p.receipt_file.sha256===pin(rp).sha256:p.receipt_file===rp,rp);
  }
  ck("both_whole_cohorts_failed",out.status==="FAILED"&&out.mode==="standalone"&&priorNative.original_cohort_status==="FAILED"&&JSON.parse(texts[pp+"native-attempt-result.json"]).status==="FAILED",{prior:"FAILED",current:out.status});
  ck("current_two_stages_only",out.native_stage_count===2&&eq(out.receipts,stageBindings)&&eq(Object.keys(members).filter(p=>/^stages\/[^/]+\.json$/.test(p)).sort(),["stages/01-audit.json","stages/01-audit.started.json","stages/02-compile.json","stages/02-compile.started.json"].sort()),out.receipts);
  ck("only_head74_completed",eq(out.completed_modules,[M])&&eq(Object.keys(out.produced_objects),[M])&&eq(out.produced_objects[M],objectMap[M]),out.completed_modules);
  ck("no_whole_cohort_acceptance",!("accepted-targets.json" in members)&&!("accepted-modules/"+N+".json" in members),true);
  ck("no_head74_compile_or_replay_current",!Object.keys(members).some(p=>/^stages\/01-(compile|replay)/.test(p)),true);
  ck("failed_head749_no_object_no_later_stages",!("actual-target-files/"+mp(N,".olean") in members)&&!Object.keys(members).some(p=>/^stages\/02-(replay|audit)/.test(p)),true);
  const failedSource="actual-target-files/"+mp(N,".lean");
  ck("failed_head749_original_source_preserved",pin(failedSource).sha256==="d9acb58331f5ed992e80675955808dc8e30c7f6dcf5fbb6431e7433f2b63bedc"&&pin(failedSource).bytes===8677&&texts[failedSource]===priorArchive.texts[failedSource]&&texts[failedSource].includes("by rw [hone]; rfl"),{source_sha256:pin(failedSource).sha256,source_bytes:pin(failedSource).bytes});
  ck("no_target_trace_synthesis",[M,N].every(m=>!("actual-target-files/"+mp(m,".trace") in members)),true);
  const failed=checks.filter(x=>x.status!=="PASS");
  return {schema:"p196-head74-composite-native-evidence-validation-v1",status:failed.length?"FAIL":"PASS",checks_passed:checks.length-failed.length,checks_failed:failed.length,checks,original_cohort_status:"FAILED",prior_original_cohort_status:"FAILED",accepted_module:accepted,original_progress:progress,full_types:typeRecords,current_stage_receipts:stageBindings,composite_stage_receipts:wantedReceipts,accepted_original_dependencies:acceptedOld,failed_module:N,failed_module_object:null,old_validators_repeated:0,new_Lean_calls:0,canonical_trace:null,canonical_replay_key:null};
}

function validateRemaining6NativeMetadataForRecovery(load,p){
 const rows=load(p+"ORIGINAL_TREE_ROWS"),row=n=>rows.find(x=>x.relative===n),raw=n=>load(p+"META:"+row(n).blob),identity=n=>load(p+"META:"+row(n).blob+"_identity");
 const intakePlan=load(p+"PLAN"),plan={run_id:intakePlan.run.id,job_id:intakePlan.run.job_id,candidate:intakePlan.run.head,branch:intakePlan.run.branch,workflow_path:intakePlan.run.workflow,targets:intakePlan.source_records},caller=load(p+"CALLER"),basis=load(p+"BASIS"),master=raw("strict-object-verification.json"),manifest=raw("receipt_manifest.json"),publicationFailure=raw("publication-helper-status.json"),run=load(p+"RUN_META"),jobs=load(p+"JOBS_META").jobs,checks=[];
 const norm=x=>Array.isArray(x)?x.map(norm):x&&typeof x==="object"?Object.fromEntries(Object.keys(x).sort().map(k=>[k,norm(x[k])])):x,eq=(a,b)=>JSON.stringify(norm(a))===JSON.stringify(norm(b));
 function ck(label,value){checks.push({label,pass:!!value});if(!value)throw Object.assign(Error(label),{checks});}
 ck("exact authenticated run",run.id===plan.run_id&&run.run_attempt===1&&run.head_sha===plan.candidate&&run.head_branch===plan.branch&&run.path===plan.workflow_path&&run.event==="push");
 ck("run terminal",run.status==="completed"&&typeof run.conclusion==="string");
 ck("sole authenticated terminal job",jobs.length===1&&jobs[0].id===plan.job_id&&jobs[0].run_id===plan.run_id&&jobs[0].status==="completed"&&typeof jobs[0].conclusion==="string");
 ck("receipt sole exact source parent",load(p+"RECEIPT_COMMIT").parents.length===1&&load(p+"RECEIPT_COMMIT").parents[0].sha===plan.candidate);
 ck("original master source/branch/lane",master.source_commit===plan.candidate&&master.branch===plan.branch&&master.lane==="chain");
 ck("receipt run/source/attempt",manifest.source_commit===plan.candidate&&Number(manifest.run_id)===plan.run_id&&Number(manifest.run_attempt)===1&&manifest.lane==="chain");
 ck("master and receipt terminal status preserved",["passed","failed"].includes(master.status)&&manifest.status===master.status);
 ck("exact caller alias",row("source_pins.json").blob===load(p+"CALLER_identity").blob&&master.manifest_sha256===load(p+"CALLER_identity").sha256);
 ck("target order exact frozen plan",eq(master.target_order,plan.targets.map(x=>x.module))&&eq(master.target_order,caller.target_order));
 const completed=master.completed_targets;
 ck("exact completed prefix",Array.isArray(completed)&&completed.length<=6&&eq(completed,master.target_order.slice(0,completed.length))&&eq(manifest.completed_targets,completed));
 ck("passed master requires all six targets",master.status!=="passed"||completed.length===6);
 ck("no foreign target record",Object.keys(master.targets).every(n=>master.target_order.includes(n)));
 ck("target statuses cannot promote blocked or failed targets",master.target_order.every(n=>completed.includes(n)?master.targets[n]?.status==="passed":master.targets[n]?.status!=="passed"));
 const failed=master.target_order.find(n=>master.targets[n]?.status==="failed")||null;
 if(failed){ck("failed target follows accepted prefix",failed===master.target_order[completed.length]);ck("blocked suffix exact",eq(master.blocked_targets,master.target_order.slice(completed.length+1)));}
 else ck("no unstated attempted suffix",Object.keys(master.targets).every(n=>completed.includes(n)));
 ck("complete frozen source bindings",eq(master.target_source_bindings,caller.targets));
 ck("selected mixed module count398",Object.keys(basis.modules).length===398&&Object.keys(master.modules).length===398);
 ck("selected mixed file count976",Object.keys(basis.files).length===976);
 for(const [n,v]of Object.entries(basis.modules))ck("preserved old module "+n,eq(master.modules[n],v)&&eq(caller.modules[n],v));
 for(const [n,v]of Object.entries(basis.files))ck("preserved old file "+n,eq(caller.files[n],v));
 ck("no dependency recompile/replay",master.dependency_compilation===false&&master.dependency_replays_repeated===false&&caller.dependency_compilation_permitted===false&&caller.dependency_replay_repeated===false);
 ck("passed master final byte checks",master.status!=="passed"||(master.all_input_bytes_unchanged===true&&master.strict_objects_and_replayed_objects_identical===true));
 ck("compiler/checker identity",master.compiler_sha256===caller.expected_compiler_sha256&&master.checker_sha256===caller.expected_checker_sha256&&master.checker_commit===caller.checker_source_commit);
 const mixed=raw("accepted398-mixed-recovery.json"),localCopy=raw("local-scalar-COPY_RECEIPT.json");
 ck("exact mixed original recovery",mixed.status==="EXACT_396_HOSTED_PLUS_2_LOCAL_PAIRS_RESTORED_NO_PROOF_CALLS"&&mixed.accepted_context_sha256===load(p+"BASIS_identity").sha256&&mixed.hosted_accepted_pairs===396&&mixed.qualified_local_original_pairs===2);
 ck("local original warning provenance not invented",mixed.local_original_warning_as_error_flag_recorded===false&&mixed.local_hosted_receipt_invented===false);
 ck("mixed recovery contains no proof replay",mixed.dependency_compilations===0&&mixed.dependency_replays===0&&mixed.old_module_records_preserved===true&&mixed.original_receipts_not_rebound===true);
 ck("local copy closure has no new proof or original provider calls",localCopy.status==="TWO_ORIGINAL_LOCAL_SCALAR_PAIRS_COPIED_NO_PROOF_CALLS"&&localCopy.proof_calls===0&&localCopy.original_provider_reads===0&&localCopy.cloud_validator_modified===false&&localCopy.saved_carriers_reread_by_integrity_closure===false&&localCopy.staged_pairs_rehashed===true);
 ck("exact two local leaf modules",eq(localCopy.modules.map(x=>x.module),["Query22C0HighPairScalar","Query22C0HighPairEleventhScalar"]));
 for(const x of localCopy.modules){const m=basis.modules[x.module];ck("qualified local original pair preserved "+x.module,!!m&&x.source.sha256===m.source_sha256&&x.object.sha256===m.object_sha256&&x.object.bytes===m.object_bytes&&x.hosted_receipt_invented===false&&x.proof_calls===0&&x.original_provider_reads===0);}
 ck("prior selected388 prefix context authenticated",mixed.base388_context_sha256===caller.base388_context.sha256);
 ck("prior selected390 prefix context authenticated",mixed.base390_context_sha256===caller.base390_context.sha256);
 ck("prior selected393 prefix context authenticated",mixed.base393_context_sha256===caller.base393_context.sha256);
 const dual=raw("selected-hosted-dual2-copy-result.json"),dualGuard=raw("selected-hosted-dual2-copy-entered.json"),sel=caller.selected_hosted_dual_copy,selectedPlan=load(p+"SELECTED_PLAN"),dualNames=["P196.UniformSixRelaxationProbe.NinePairDualPropagation","P196.UniformSixRelaxationProbe.NinePairDualBoundary"];
 ck("selected copy status and complete closure",dual.status==="TWO_ACCEPTED_HOSTED_PAIRS_COPIED_NO_PROOF_CALLS"&&dual.all_copy_slots_closed===true&&dual.saved_selected_carriers_decoded===2);
 ck("selected copy exact fixed names",eq(dual.selected_modules,dualNames)&&eq(Object.keys(dual.pairs).sort(),dualNames.slice().sort()));
 ck("selected plan exact frozen caller binding",eq(load(p+"SELECTED_PLAN_identity"),sel.plan));
 ck("selected plan exact fresh operation and native guard",selectedPlan.copy_operation_id==="fixed-remaining6-seventeen-zero-successor-source02-dual2-copy01"&&selectedPlan.native_guard===intakePlan.native_guard_label);
 ck("selected copy exact plan and references",dual.plan_sha256===sel.plan.sha256&&eq(dual.original_group,selectedPlan.group)&&eq(dual.original_reference_context,selectedPlan.reference_context)&&eq(dual.original_basis_context,selectedPlan.original_basis));
 ck("selected copy actual384 and prior selected386 context",eq(dual.current_basis_context,caller.base384_context)&&eq(dual.final_selected_context,caller.base386_context)&&mixed.base384_context_sha256===caller.base384_context.sha256&&mixed.base386_context_sha256===caller.base386_context.sha256);
 ck("selected plan exact prior386/full398 projection",eq(selectedPlan.final_selected_context,caller.base386_context)&&eq(selectedPlan.outer_context,caller.accepted_context)&&eq(selectedPlan.projection.changed_fields,["accepted_context","modules"])&&eq(selectedPlan.projection.accepted_context,caller.base386_context)&&eq(selectedPlan.projection.modules_from,caller.base386_context)&&selectedPlan.projection.all_other_fields_exact===true);
 ck("selected copy full120 dependency qualification",dual.exact_dependency_count===120&&dual.whole_reference_context_restored===false&&dual.original_records_rebound===false&&dual.local_original_qualifications_preserved===true);
 ck("selected copy no original requests or proof actions",["original_provider_requests","original_logs_requested","original_objects_acquired","compiler_calls","replay_calls","audit_calls"].every(k=>dual[k]===0));
 ck("selected copy unchanged8534 validator",dual.unchanged_cloud_validator_sha256==="17b8dc470d73248c55e3579042a52dfea86badd773104e0cf2d48cd3bfa4d681");
 ck("mixed recovery retains exact selected result",eq(mixed.selected_dual_recovery,dual));
 ck("selected copy original exclusive guard",dualGuard.status==="COPY_ENTERED_NO_RETRY"&&dualGuard.operation_id==="fixed-remaining6-seventeen-zero-successor-source02-dual2-copy01"&&dualGuard.plan_sha256===sel.plan.sha256&&eq(dualGuard.current_basis,caller.base384_context)&&eq(dualGuard.selected,dualNames)&&dualGuard.original_provider_requests===0&&dualGuard.proof_calls===0);
 for(const n of dualNames){const d=dual.pairs[n],m=basis.modules[n];ck("selected original byte pair "+n,!!m&&d.source_sha256===m.source_sha256&&d.object_sha256===m.object_sha256&&d.object_bytes===m.object_bytes&&d.old_compiler_calls===0&&d.old_replay_calls===0&&d.selected_raw_target_and_actions_unchanged===true&&d.source_object_same_as_original_accepted_bytes===true);}
 const pf=raw("preflight.json"),guard=raw("EXECUTION_GUARD.json");
 ck("preflight exact398/982/214",pf.status==="passed"&&pf.verified_dependency_count===398&&pf.input_files===982&&pf.initial_reachable===214&&eq(pf.target_order,master.target_order));
 ck("original one-call guard",guard.status===(master.status==="passed"?"RETURNED_PASS":"RETURNED_FAILURE")&&guard.invocations===1&&guard.source_commit===plan.candidate&&Number(guard.run_id)===plan.run_id&&Number(guard.run_attempt)===1&&guard.receipt_sha256===identity("strict-object-verification.json").sha256);
 ck("all six original native targets passed before publication failure",master.status==="passed"&&completed.length===6&&master.all_input_bytes_unchanged===true&&master.strict_objects_and_replayed_objects_identical===true);
 ck("original helper failed only at measured metadata-size check",publicationFailure.exit_code===1&&publicationFailure.proof_execution===false&&publicationFailure.helper_sha256==="dc6a3e64ca95e12ddff476151d62ee91338085d60772de9459193670a06831a3"&&publicationFailure.log_sha256===identity("publication-helper.log").sha256&&identity("publication-helper.log").sha256==="8f375959fea096d5646128573bd28b37b2b9ed62a04f0e55a911f3966f0c213f");
 ck("no original accepted-object publication invented",!rows.some(x=>x.relative.startsWith("accepted-objects/")));
 ck("exact oversized caller only",load(p+"CALLER_identity").sha256==="2c8afbcc4a79d287f9529bebe7e73a74a857713d992c65b7cbd4e85091e68c5a"&&load(p+"CALLER_identity").bytes===8403803&&load(p+"CALLER_identity").bytes-8*1024*1024===15195);
 const artifact=load(p+"ARTIFACT_METADATA").artifacts;
 ck("one retained exact original archive",artifact.length===1&&artifact[0].id===17985250800&&artifact[0].size_in_bytes===151273878&&artifact[0].digest==="sha256:c1278b9bbef2b25ea98d5e037a2638ec5d547bde9950b69412c58efe1f8704cd"&&artifact[0].expired===false&&artifact[0].workflow_run.id===52130021205&&artifact[0].workflow_run.head_sha===plan.candidate);
 ck("native step passed and publication step failed",jobs[0].steps.find(x=>x.number===6)?.conclusion==="success"&&jobs[0].steps.find(x=>x.number===7)?.conclusion==="failure");
 for(const [name,sha]of Object.entries(manifest.sha256))ck("manifest raw SHA "+name,identity(name)?.sha256===sha);
 for(const r of rows.filter(x=>!x.relative.endsWith(".olean.gz.b64")))ck("original raw identity "+r.relative,identity(r.relative)?.blob===r.blob&&identity(r.relative)?.bytes===r.bytes);
 const allowed=new Set(["propext","Classical.choice","Quot.sound"]);
 for(let i=0;i<completed.length;i++){
  const spec=plan.targets[i],n=spec.module,t=master.targets[n],c=caller.targets[n];
  ck(n+": target exact raw",eq(raw("target-"+i+".json"),t));
  ck(n+": completed strict object",t.status==="passed"&&t.stage==="complete"&&t.module===n);
  ck(n+": exact source identity",t.source_sha256===spec.source.sha256&&c.source_blob===spec.source.blob&&c.source_bytes===spec.source.bytes);
  ck(n+": saved exact native source",load(p+"TARGET_SOURCE:"+i+"_identity").blob===spec.source.blob&&load(p+"TARGET_SOURCE:"+i+"_identity").sha256===spec.source.sha256&&load(p+"TARGET_SOURCE:"+i+"_identity").bytes===spec.source.bytes);
  ck(n+": exact endpoints",eq(t.endpoints,spec.endpoints)&&eq(c.endpoints,spec.endpoints));
  ck(n+": predecessor map",eq(t.completed_predecessors,master.target_order.slice(0,i))&&eq(t.predecessor_objects,Object.fromEntries(master.target_order.slice(0,i).map(x=>[x,master.targets[x].object_sha256]))));
  for(const k of["source_unchanged","object_unchanged","object_unchanged_after_replay","strict_object_and_replayed_object_identical"])ck(n+": "+k,t[k]===true);
  ck(n+": same build/imported axioms",eq(t.axioms,t.build_axioms)&&eq(Object.keys(t.axioms).sort(),spec.endpoints.slice().sort()));
  for(const ep of spec.endpoints)ck(n+": allowed axioms "+ep,Array.isArray(t.axioms[ep])&&t.axioms[ep].every(x=>allowed.has(x)));
  const auditText=load(p+"META:"+row("AuditTarget"+i+".lean").blob+"_text"),printed=[...auditText.matchAll(/^#print axioms (.+)$/gm)].map(x=>x[1].trim());
  ck(n+": imported audit selectors",eq(printed,spec.endpoints)&&auditText.includes("import "+n)&&identity("AuditTarget"+i+".lean").sha256===t.audit_source_sha256);
  for(const [key,stem]of[["build","strict-build"],["replay","official-same-object-replay"],["endpoint_audit","audit-imported-endpoints"]]){
   const a=t[key];ck(n+": "+key+"0/0/0",a.status==="passed"&&a.exit_code===0&&a.wall_timeout===false);
   ck(n+": "+key+" exact original action",eq(raw(stem+"-"+i+".json"),a)&&master.actions.some(x=>eq(x,a)));
   ck(n+": "+key+" exact log",identity(stem+"-"+i+".log").sha256===a.log_sha256);
   ck(n+": "+key+" exact limits",a.cpu_limit_seconds===1200&&a.wall_limit_seconds===1210&&a.address_space_limit_bytes===8589934592&&a.LEAN_NUM_THREADS==="1"&&a.cpu_affinity.length===1);
   if(key!=="replay")ck(n+": "+key+" strict flags",a.command.includes("-j1")&&a.command.includes("-DwarningAsError=true"));
  }
  ck(n+": exact original object path/hash awaiting byte recovery",t.object==="/home/runner/work/_temp/d13-query22-c0-fixed-remaining6-seventeen-zero-successor-source02-chain/payload/lib/"+n.replaceAll(".","/")+".olean"&&/^[0-9a-f]{64}$/.test(t.object_sha256));
  ck(n+": no object byte count inferred",!("object_bytes" in t));
 }
 return{schema:"p196.original-c0-fixed-remaining6.native-metadata-before-recovery.v1",status:"PASS_NATIVE_METADATA_ORIGINAL_PUBLICATION_FAILED_BYTES_PENDING",checks,check_count:checks.length,source_commit:plan.candidate,receipt_commit:load(p+"RECEIPT"),run_id:plan.run_id,job_id:plan.job_id,master:identity("strict-object-verification.json"),caller:load(p+"CALLER_identity"),basis:load(p+"BASIS_identity"),master_status:master.status,accepted_targets:completed,accepted_endpoint_audits:plan.targets.slice(0,completed.length).reduce((n,t)=>n+t.endpoints.length,0),failed_target:failed,blocked_targets:master.blocked_targets||[],object_bytes_pending:true,old_objects_acquired:0,archive_downloads:0,member_opens:0,original_publication_synthesized:false,proof_calls:0};
}
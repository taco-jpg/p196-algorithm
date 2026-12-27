function validateRemaining46Original(load,p){
 const rows=load(p+"ORIGINAL_TREE_ROWS"),row=n=>rows.find(x=>x.relative===n),raw=n=>load(p+"META:"+row(n).blob),identity=n=>load(p+"META:"+row(n).blob+"_identity");
 const intakePlan=load(p+"PLAN"),plan={run_id:intakePlan.run.id,job_id:intakePlan.run.job_id,candidate:intakePlan.run.head,branch:intakePlan.run.branch,workflow_path:intakePlan.run.workflow,targets:intakePlan.source_records},caller=load(p+"CALLER"),basis=load(p+"BASIS"),master=raw("strict-object-verification.json"),manifest=raw("receipt_manifest.json"),publication=raw("accepted-objects/manifest.json"),run=load(p+"RUN_META"),jobs=load(p+"JOBS_META").jobs,checks=[];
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
 ck("exact completed prefix",Array.isArray(completed)&&completed.length<=46&&eq(completed,master.target_order.slice(0,completed.length))&&eq(manifest.completed_targets,completed));
 ck("passed master requires all46 targets",master.status!=="passed"||completed.length===46);
 ck("no foreign target record",Object.keys(master.targets).every(n=>master.target_order.includes(n)));
 ck("target statuses cannot promote blocked or failed targets",master.target_order.every(n=>completed.includes(n)?master.targets[n]?.status==="passed":master.targets[n]?.status!=="passed"));
 const failed=master.target_order.find(n=>master.targets[n]?.status==="failed")||null;
 if(failed){ck("failed target follows accepted prefix",failed===master.target_order[completed.length]);ck("blocked suffix exact",eq(master.blocked_targets,master.target_order.slice(completed.length+1)));}
 else ck("no unstated attempted suffix",Object.keys(master.targets).every(n=>completed.includes(n)));
 ck("complete frozen source bindings",eq(master.target_source_bindings,caller.targets));
 ck("selected mixed module count408",Object.keys(basis.modules).length===408&&Object.keys(master.modules).length===408);
 ck("selected mixed file count996",Object.keys(basis.files).length===996);
 for(const [n,v]of Object.entries(basis.modules))ck("preserved old module "+n,eq(master.modules[n],v)&&eq(caller.modules[n],v));
 for(const [n,v]of Object.entries(basis.files))ck("preserved old file "+n,eq(caller.files[n],v));
 ck("no dependency recompile/replay",master.dependency_compilation===false&&master.dependency_replays_repeated===false&&caller.dependency_compilation_permitted===false&&caller.dependency_replay_repeated===false);
 ck("passed master final byte checks",master.status!=="passed"||(master.all_input_bytes_unchanged===true&&master.strict_objects_and_replayed_objects_identical===true));
 ck("compiler/checker identity",master.compiler_sha256===caller.expected_compiler_sha256&&master.checker_sha256===caller.expected_checker_sha256&&master.checker_commit===caller.checker_source_commit);
 const mixed=raw("accepted408-mixed-recovery.json"),localCopy=raw("local-scalar-COPY_RECEIPT.json");
 ck("exact mixed original recovery",mixed.status==="EXACT_406_HOSTED_PLUS_2_LOCAL_PAIRS_RESTORED_NO_PROOF_CALLS"&&mixed.accepted_context_sha256===load(p+"BASIS_identity").sha256&&mixed.hosted_accepted_pairs===406&&mixed.qualified_local_original_pairs===2);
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
 ck("selected plan exact fresh operation and native guard",selectedPlan.copy_operation_id==="reviewed-remaining46-seventeen-one-source02-dual2-copy01"&&selectedPlan.native_guard===intakePlan.native_guard_label);
 ck("selected copy exact plan and references",dual.plan_sha256===sel.plan.sha256&&eq(dual.original_group,selectedPlan.group)&&eq(dual.original_reference_context,selectedPlan.reference_context)&&eq(dual.original_basis_context,selectedPlan.original_basis));
 ck("selected copy actual384 and prior selected386 context",eq(dual.current_basis_context,caller.base384_context)&&eq(dual.final_selected_context,caller.base386_context)&&mixed.base384_context_sha256===caller.base384_context.sha256&&mixed.base386_context_sha256===caller.base386_context.sha256);
 ck("selected plan exact prior386/full408 projection",eq(selectedPlan.final_selected_context,caller.base386_context)&&eq(selectedPlan.outer_context,caller.accepted_context)&&eq(selectedPlan.projection.changed_fields,["accepted_context","modules","publication_helper"])&&eq(selectedPlan.projection.accepted_context,caller.base386_context)&&eq(selectedPlan.projection.modules_from,caller.base386_context)&&eq(selectedPlan.projection.publication_helper,caller.historical_publication_helper)&&selectedPlan.projection.all_other_fields_exact===true);
 ck("selected copy full120 dependency qualification",dual.exact_dependency_count===120&&dual.whole_reference_context_restored===false&&dual.original_records_rebound===false&&dual.local_original_qualifications_preserved===true);
 ck("selected copy no original requests or proof actions",["original_provider_requests","original_logs_requested","original_objects_acquired","compiler_calls","replay_calls","audit_calls"].every(k=>dual[k]===0));
 ck("selected copy unchanged8534 validator",dual.unchanged_cloud_validator_sha256==="17b8dc470d73248c55e3579042a52dfea86badd773104e0cf2d48cd3bfa4d681");
 ck("mixed recovery retains exact selected result",eq(mixed.selected_dual_recovery,dual));
 ck("selected copy original exclusive guard",dualGuard.status==="COPY_ENTERED_NO_RETRY"&&dualGuard.operation_id==="reviewed-remaining46-seventeen-one-source02-dual2-copy01"&&dualGuard.plan_sha256===sel.plan.sha256&&eq(dualGuard.current_basis,caller.base384_context)&&eq(dualGuard.selected,dualNames)&&dualGuard.original_provider_requests===0&&dualGuard.proof_calls===0);
 for(const n of dualNames){const d=dual.pairs[n],m=basis.modules[n];ck("selected original byte pair "+n,!!m&&d.source_sha256===m.source_sha256&&d.object_sha256===m.object_sha256&&d.object_bytes===m.object_bytes&&d.old_compiler_calls===0&&d.old_replay_calls===0&&d.selected_raw_target_and_actions_unchanged===true&&d.source_object_same_as_original_accepted_bytes===true);}
 const pf=raw("preflight.json"),guard=raw("EXECUTION_GUARD.json");
 ck("preflight exact408/1042/222",pf.status==="passed"&&pf.verified_dependency_count===408&&pf.input_files===1042&&pf.initial_reachable===222&&eq(pf.target_order,master.target_order));
 ck("original one-call guard",guard.status===(master.status==="passed"?"RETURNED_PASS":"RETURNED_FAILURE")&&guard.invocations===1&&guard.source_commit===plan.candidate&&Number(guard.run_id)===plan.run_id&&Number(guard.run_attempt)===1&&guard.receipt_sha256===identity("strict-object-verification.json").sha256);
 ck("publication master/caller/source",publication.original_master_sha256===identity("strict-object-verification.json").sha256&&publication.source_pins_sha256===load(p+"CALLER_identity").sha256&&publication.source_commit===plan.candidate);
 ck("publication no proof/extra credit",publication.raw_receipts_preserved===true&&publication.compiler_or_replay_invoked===false&&publication.new_mathematical_credit===false);
 ck("exact selected publication",eq(Object.keys(publication.published).sort(),completed.slice().sort())&&eq(Object.keys(publication.not_published).sort(),master.target_order.filter(n=>!completed.includes(n)).sort()));
 for(const [name,sha]of Object.entries(manifest.sha256))ck("manifest raw SHA "+name,identity(name)?.sha256===sha);
 for(const r of rows.filter(x=>!x.relative.endsWith(".olean.gz.b64")))ck("original raw identity "+r.relative,identity(r.relative)?.blob===r.blob&&identity(r.relative)?.bytes===r.bytes);
 for(const [name,pin]of Object.entries(publication.files)){const r=row("accepted-objects/"+name);ck("publication actual leaf "+name,!!r&&r.bytes===pin.bytes);if(!name.endsWith(".olean.gz.b64"))ck("publication raw file "+name,identity("accepted-objects/"+name)?.sha256===pin.sha256);}
 const runtime=load(p+"RUNTIME"),envelope=load(p+"CALLER_ENVELOPE"),adjacentPlan=load(p+"ADJACENT_PLAN"),adjacent=raw("selected-hosted-adjacent-copy-result.json"),adjacentGuard=raw("selected-hosted-adjacent-copy-entered.json"),adjacentNames=["P196.UniformSixRelaxationProbe.NinePairAdjacentBoundary"];
 ck("current exact46/84 intake specification",plan.targets.length===46&&plan.targets.reduce((n,t)=>n+t.endpoints.length,0)===84&&eq(plan.targets.map(t=>t.module),runtime.target_order));
 ck("current sole chain job name",jobs[0].name===intakePlan.run.expected_job_name&&intakePlan.run.expected_job_name==="verify (chain, "+load(p+"CALLER_identity").sha256+")");
 ck("current runtime/plan caller binding",eq(runtime.controls.caller,load(p+"CALLER_identity"))&&eq(runtime.context,load(p+"BASIS_identity"))&&eq(intakePlan.expected.caller,runtime.controls.caller));
 ck("fresh exact native guard",intakePlan.native_guard_label==="query22_reviewed_remaining46_seventeen_one_source02_native01"&&selectedPlan.native_guard===intakePlan.native_guard_label);
 ck("prior selected398/404 contexts authenticated",mixed.base398_context_sha256===caller.base398_context.sha256&&mixed.base404_context_sha256===caller.base404_context.sha256);
 ck("recovered6-only API byte identity retained",mixed.recovered6_inputs_sha256===caller.recovered6_inputs_api.sha256&&caller.recovered6_inputs_api.sha256==="b8ede8e7cc58423a3efa6fffe8e6828bc542ef161bd4da7a64076b2705af954d");
 ck("prior selected405 context authenticated",mixed.base405_context_sha256===caller.base405_context.sha256);
 ck("original49-only Inputs API exact",mixed.frozen49_inputs_sha256===caller.original49_inputs_api.sha256&&caller.original49_inputs_api.sha256==="834b49d75db99b2f8d6af0c42c5dc0e4aef1df73c46a9d8f1c9c31d0ad324ff0");
 ck("original49-only external envelope exact",mixed.frozen49_envelope_sha256===caller.original49_caller_envelope.sha256&&caller.original49_caller_envelope.sha256==="ef44b4c234ed75708d53f5b9bd0e2f2e3047da0029c6d8b75af45c040e32d01f");
 const old49Names=["P196.UniformSixRelaxationProbe.Query22C0OneOneNineExcluded","P196.UniformSixRelaxationProbe.Query22C0ThirteenSuccessor","P196.UniformSixRelaxationProbe.Query22C0GenericDepthTwelvePrefix"],old49Groups=caller.accepted_after322_groups.filter(g=>g.original_output==="/home/runner/work/_temp/d13-query22-reviewed-successor49-chain");
 ck("one exact closed original49 group",old49Groups.length===1&&eq(old49Groups[0].modules,old49Names)&&old49Groups[0].original_receipt_commit==="0af22ac44d22c44f9cf06c8e1a3b3d88bb59acdb"&&eq(old49Groups[0].original_caller_envelope,caller.original49_caller_envelope)&&eq(old49Groups[0].original_publication_helper,caller.original49_inputs_api));
 for(const n of old49Names){const m=basis.modules[n],v=mixed.copied_additional_accepted_pairs[n];ck("original49 copied prefix pair "+n,!!m&&!!v&&v.source_sha256===m.source_sha256&&v.object_sha256===m.object_sha256&&v.object_bytes===m.object_bytes&&v.master_sha256===m.provenance.master_sha256&&v.target_sha256===m.provenance.target_sha256&&v.original_master_status==="failed"&&v.original_output===old49Groups[0].original_output&&v.selected_raw_target_and_actions_unchanged===true&&v.source_object_same_as_original_accepted_bytes===true&&v.old_compiler_calls===0&&v.old_replay_calls===0);}

 ck("actual local copy result literal in mixed receipt",eq(mixed.local_original_recovery,localCopy));
 ck("all historical native attempt metadata preserved",eq(mixed.historical_native_attempts_preserved,caller.interrupted_native_attempts));
 ck("Adjacent exact frozen plan",eq(load(p+"ADJACENT_PLAN_identity"),caller.selected_hosted_adjacent_copy.plan)&&adjacentPlan.copy_operation_id==="reviewed-remaining46-seventeen-one-source02-adjacent-copy01"&&adjacentPlan.native_guard===intakePlan.native_guard_label);
 ck("Adjacent exact one-pair completed status",adjacent.status==="ONE_ACCEPTED_HOSTED_PAIR_COPIED_NO_PROOF_CALLS"&&adjacent.all_copy_slots_closed===true&&adjacent.saved_selected_carriers_decoded===1);
 ck("Adjacent exact selected names",eq(adjacent.selected_modules,adjacentNames)&&eq(Object.keys(adjacent.pairs),adjacentNames));
 ck("Adjacent exact references",adjacent.plan_sha256===caller.selected_hosted_adjacent_copy.plan.sha256&&eq(adjacent.original_group,adjacentPlan.group)&&eq(adjacent.original_reference_context,adjacentPlan.reference_context)&&eq(adjacent.original_basis_context,adjacentPlan.original_basis));
 ck("Adjacent exact prior404 to405/full408 projection",eq(adjacent.current_basis_context,caller.base404_context)&&eq(adjacent.final_selected_context,caller.base405_context)&&eq(adjacentPlan.current_basis_context,caller.base404_context)&&eq(adjacentPlan.final_selected_context,caller.base405_context)&&eq(adjacentPlan.outer_context,caller.accepted_context)&&eq(adjacentPlan.projection,runtime.selected_hosted_adjacent_copy.projection)&&eq(adjacentPlan.projection.changed_fields,["accepted_context","modules","publication_helper"])&&eq(adjacentPlan.projection.accepted_context,caller.base405_context)&&eq(adjacentPlan.projection.modules_from,caller.base405_context)&&eq(adjacentPlan.projection.publication_helper,caller.historical_publication_helper)&&adjacentPlan.projection.all_other_fields_exact===true);
 ck("Adjacent full148 dependency qualification",adjacent.exact_dependency_count===148&&adjacent.whole_reference_context_restored===false&&adjacent.original_records_rebound===false&&adjacent.local_original_qualifications_preserved===true);
 ck("Adjacent no new original/provider/proof calls",["original_provider_requests","original_logs_requested","original_objects_acquired","compiler_calls","replay_calls","audit_calls"].every(k=>adjacent[k]===0));
 ck("Adjacent unchanged8534 validator",adjacent.unchanged_cloud_validator_sha256==="17b8dc470d73248c55e3579042a52dfea86badd773104e0cf2d48cd3bfa4d681");
 ck("Adjacent exclusive guard",adjacentGuard.status==="COPY_ENTERED_NO_RETRY"&&adjacentGuard.operation_id==="reviewed-remaining46-seventeen-one-source02-adjacent-copy01"&&adjacentGuard.plan_sha256===caller.selected_hosted_adjacent_copy.plan.sha256&&eq(adjacentGuard.current_basis,caller.base404_context)&&eq(adjacentGuard.selected,adjacentNames)&&adjacentGuard.original_provider_requests===0&&adjacentGuard.proof_calls===0);
 ck("mixed receipt retains complete Adjacent result",eq(mixed.selected_adjacent_recovery,adjacent));
 for(const n of adjacentNames){const d=adjacent.pairs[n],m=basis.modules[n];ck("Adjacent original accepted pair "+n,!!m&&d.source_sha256===m.source_sha256&&d.object_sha256===m.object_sha256&&d.object_bytes===m.object_bytes&&d.old_compiler_calls===0&&d.old_replay_calls===0&&d.selected_raw_target_and_actions_unchanged===true&&d.source_object_same_as_original_accepted_bytes===true);}
 const originalEnvelope=raw("publication-caller-envelope.json"),publicationStatus=raw("publication-helper-status.json");
 ck("original external caller envelope exact",eq(originalEnvelope,envelope)&&identity("publication-caller-envelope.json").sha256===runtime.caller_envelope.sha256&&identity("publication-caller-envelope.json").bytes===runtime.caller_envelope.bytes);
 ck("external envelope exact remaining46 contract",envelope.schema==="p196.exact-publication-caller-envelope.v1"&&envelope.status==="BOUND_EXACT_REMAINING46_CALLER"&&envelope.native_guard===intakePlan.native_guard_label&&envelope.branch===plan.branch&&eq(envelope.target_order,master.target_order)&&envelope.source_pins.sha256===load(p+"CALLER_identity").sha256&&envelope.source_pins.bytes===load(p+"CALLER_identity").bytes);
 ck("publication exact46 selected order",eq(publication.selected,master.target_order)&&publication.selected.length===46);
 ck("publication envelope metadata",publication.caller_envelope.sha256===runtime.caller_envelope.sha256&&publication.caller_envelope.bytes===runtime.caller_envelope.bytes&&publication.caller_envelope.source_pins_bytes===load(p+"CALLER_identity").bytes&&publication.caller_envelope.inventory_blob===runtime.source_records.blob&&publication.caller_envelope.selected_count===46);
 ck("original publication helper exact",publication.publication_helper_sha256===runtime.controls.publication_helper.sha256&&publicationStatus.helper_sha256===runtime.controls.publication_helper.sha256&&publicationStatus.proof_execution===false&&publicationStatus.exit_code===0&&identity("publication-helper.log").sha256===publicationStatus.log_sha256);
 const allowed=new Set(["propext","Classical.choice","Quot.sound"]);
 for(let i=0;i<completed.length;i++){
  const spec=plan.targets[i],n=spec.module,t=master.targets[n],c=caller.targets[n],pub=publication.published[n];
  ck(n+": target exact raw",eq(raw("target-"+i+".json"),t));
  ck(n+": completed strict object",t.status==="passed"&&t.stage==="complete"&&t.module===n);
  ck(n+": exact source identity",t.source_sha256===spec.source.sha256&&c.source_blob===spec.source.blob&&c.source_bytes===spec.source.bytes&&pub.source_sha256===spec.source.sha256&&pub.source_bytes===spec.source.bytes);
  ck(n+": original source alias",row("accepted-objects/"+pub.source_file).blob===spec.source.blob);
  ck(n+": exact endpoints",eq(t.endpoints,spec.endpoints)&&eq(c.endpoints,spec.endpoints));
  ck(n+": predecessor map",eq(t.completed_predecessors,master.target_order.slice(0,i))&&eq(t.predecessor_objects,Object.fromEntries(master.target_order.slice(0,i).map(x=>[x,master.targets[x].object_sha256]))));
  for(const k of["source_unchanged","object_unchanged","object_unchanged_after_replay","strict_object_and_replayed_object_identical"])ck(n+": "+k,t[k]===true);
  ck(n+": same build/imported axioms",eq(t.axioms,t.build_axioms)&&eq(pub.axioms,t.axioms)&&eq(Object.keys(t.axioms).sort(),spec.endpoints.slice().sort()));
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
  ck(n+": object identity/map",pub.module===n&&pub.object_sha256===t.object_sha256&&pub.roundtrip_sha256===t.object_sha256&&pub.object_bytes===pub.roundtrip_bytes&&pub.object_bytes>0&&pub.object_bytes<=33554432);
  ck(n+": compressed encoding",pub.encoding==="gzip-mtime0-base64-lines"&&pub.compression_level===9&&pub.gzip_bytes>0&&row("accepted-objects/"+pub.encoded_object_file).bytes===pub.base64_bytes);
  ck(n+": exact sidecar",eq(raw("accepted-objects/objects/"+n+".json"),pub));
 }
 return{schema:"p196.original-reviewed-remaining46.metadata-validation.v1",status:"PASS_ORIGINAL_METADATA_BYTE_CUSTODY_PENDING",checks,check_count:checks.length,source_commit:plan.candidate,receipt_commit:load(p+"RECEIPT"),run_id:plan.run_id,job_id:plan.job_id,master:identity("strict-object-verification.json"),caller:load(p+"CALLER_identity"),basis:load(p+"BASIS_identity"),master_status:master.status,accepted_targets:completed,accepted_endpoint_audits:plan.targets.slice(0,completed.length).reduce((n,t)=>n+t.endpoints.length,0),failed_target:failed,blocked_targets:master.blocked_targets||[],object_bytes_pending:true,old_objects_acquired:0,proof_calls:0};
}
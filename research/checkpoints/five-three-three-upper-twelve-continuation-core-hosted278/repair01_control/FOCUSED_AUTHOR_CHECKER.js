function checkNative278r1(x) {
 const rows=[],check=(id,pass,detail)=>rows.push({id,pass:!!pass,detail});
 const same=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
 const d=JSON.parse(x.delta.body),md=JSON.parse(x.metadataDelta.body),t=JSON.parse(x.template.body),oldT=JSON.parse(x.oldTemplate.body),peer=JSON.parse(x.sourcePeer.body),oldPeer=JSON.parse(x.oldControlPeer.body),failure=JSON.parse(x.failure.body),recovery=JSON.parse(x.recovery.body);
 check("actual278_baseline",d.actual_baseline.run===52766601845&&d.actual_baseline.job===163320467397&&d.actual_baseline.head==="f3f9d7641c8ac9edcc2372ad89983c605e6f3339","Actually executed failed278");
 check("prior_genuine_engine_authority",oldPeer.inputs.runner.git_blob_sha1===x.oldRunner.pin.git_blob_sha1&&oldPeer.inputs.workflow.git_blob_sha1===x.oldWorkflow.pin.git_blob_sha1&&oldPeer.comparison_count===61&&oldPeer.assessment_count===12,"Prior61/12 retained without rerun");
 check("exact_one_runner_two_workflow_groups",d.runner_edits.length===1&&d.workflow_edits.length===2,"One TARGETS span and two dependent runner hashes");
 for(const [kind,oldRec,newRec,edits] of [["runner",x.oldRunner,x.runner,d.runner_edits],["workflow",x.oldWorkflow,x.workflow,d.workflow_edits]]){
   let forward=oldRec.body;
   for(const e of edits){check(kind+"_unique_"+e.id,forward.split(e.before).length===2,"Exact contextual preimage");forward=forward.replace(e.before,e.after);}
   check(kind+"_whole_forward",forward===newRec.body,"Whole current bytes");
   let inverse=newRec.body;for(const e of [...edits].reverse())inverse=inverse.replace(e.after,e.before);
   check(kind+"_whole_inverse",inverse===oldRec.body,"Whole original bytes, including all unaffected engine code");
 }
 check("single_unchanged_target",x.targets.length===1&&x.targets[0].module===x.oldTargets[0].module,"No broadened native target");
 const target=x.targets[0],oldTarget=x.oldTargets[0];
 const changed=["source_pin","source_git_sha1","source_review_blob","source_review_publication","source_review_path","source_review_origin","source_review_scope","source_origin_publication","source_origin_root","source_status"];
 check("only_source_and_authority_target_fields",Object.keys(oldTarget).every(k=>changed.includes(k)||same(oldTarget[k],target[k]))&&Object.keys(target).length===Object.keys(oldTarget).length,changed);
 check("current_exact_source",same(target.source_pin,[x.source.pin.bytes,x.source.pin.sha256])&&target.source_git_sha1===x.source.pin.git_blob_sha1,"Exact7aee six-span repair");
 check("full_audit_unchanged",same(target.audit_pin,[x.audit.pin.bytes,x.audit.pin.sha256])&&target.audit_git_sha1===x.audit.pin.git_blob_sha1&&target.audit_git_sha1===oldTarget.audit_git_sha1,"Completefa901 full22 audit");
 check("both_import_arrays_exact",same(target.source_imports,oldTarget.source_imports)&&same(target.audit_imports,oldTarget.audit_imports),"Same actual273 and HeadTen providers");
 check("all_four_query_arrays_exact",["source_commands","source_queries","audit_commands","audit_queries"].every(k=>same(target[k],oldTarget[k])),"Source2/audit2");
 check("current_genuine_source_join",peer.status==="PASS_SOURCE_ONLY_NATIVE_REQUIRED"&&peer.source.git_blob_sha1===x.source.pin.git_blob_sha1&&peer.full_literal_audit.git_blob_sha1===x.audit.pin.git_blob_sha1&&target.source_review_blob===x.sourcePeer.pin.git_blob_sha1&&peer.counts.comparisons===125&&peer.counts.assessments===9,"Cap125/9 current source authority");
 check("source_publication_join",target.source_review_publication==="a5f746d1987ce225d228e91a873d74062a2e28fa"&&target.source_review_path==="research/checkpoints/five-three-three-upper-twelve-continuation-repair01-source278/CURRENT_SOURCE_REVIEW.json"&&target.source_origin_publication===target.source_review_publication,"Actual current immutable source/peer publication");
 check("source_peer_origin_object",target.source_review_origin.commit===target.source_review_publication&&target.source_review_origin.path===target.source_review_path&&target.source_review_origin.blob_sha===target.source_review_blob,"Complete source-peer origin");
 check("physical_source_peer_aliases",x.sourceAlias.whole_file_read&&x.peerAlias.whole_file_read&&x.sourceAlias.commit===target.source_review_publication&&x.peerAlias.commit===target.source_review_publication&&x.sourceAlias.pin.git_blob_sha1===x.source.pin.git_blob_sha1&&x.peerAlias.pin.git_blob_sha1===x.sourcePeer.pin.git_blob_sha1,"Both current publication aliases whole-read");
 check("physical_unchanged_audit_origin",x.auditAlias.whole_file_read&&x.auditAlias.commit===d.actual_baseline.head&&x.auditAlias.pin.git_blob_sha1===x.audit.pin.git_blob_sha1&&same(t.current_source_authority.audit_origin,x.auditAlias),"Audit retains its actual original physical alias; no new-root audit assertion");
 check("template_runner_workflow_pins",t.approved_runner_sha256===x.runner.pin.sha256&&t.approved_workflow_sha256===x.workflow.pin.sha256,"Current executable hashes");
 check("template_current_source_and_peer",same(t.current_source_authority.source,x.source.pin)&&same(t.current_source_authority.audit,x.audit.pin)&&same(t.current_source_peer,x.sourcePeer.pin),"Current source fields");
 check("template_source_publication",t.required_source_publication_binding.commit===target.source_review_publication&&t.required_source_publication_binding.genuine_peer_origin.blob_sha===target.source_review_blob&&same(t.required_source_publication_binding.audit_origin,x.auditAlias),"Current source/peer plus unchanged audit origin");
 check("new_scope_disabled",t.enabled===false&&t.scope_id==="278core-repair01"&&t.current_revision==="278repair01"&&t.status===oldT.status,"No activation in author packet");
 check("fresh_authority_null",["activation_id","approved_preparation_commit","current_control_review_pin","approved_task_id","task","deduplication","required_actual_actor","required_current_control_review"].every(k=>t[k]===null),"Root must bind current review, task, activation and ledger");
 check("fresh_ledger_null",t.prior_accounting.all_column50_known_lower_bound_seconds===null&&t.latest_root_accounting_observation.operative_ledger===false&&t.latest_root_accounting_observation.known_lower_bound_seconds===null,"No stale numerical ledger made operative");
 check("historical_unknown_exact",same(t.prior_accounting,oldT.prior_accounting),"70705 unknown and exact total null retained");
 check("resource_envelope_exact",same(t.limits,oldT.limits)&&t.runner_budget_seconds===oldT.runner_budget_seconds,"8GiB/600 CPU+wall/750 wrapper unchanged");
 check("provider_restoration_exact",same(t.provider_restoration,oldT.provider_restoration),"56 exact accepted objects, zero provider compile/replay");
 check("closed_manifest_pin_exact",same(t.closed_manifest_pin,oldT.closed_manifest_pin)&&same(t.closed_manifest_pin,[x.manifest.pin.bytes,x.manifest.pin.sha256]),"Original187356-byte closure");
 check("identity_pin_exact",t.physical_custody_sha256===oldT.physical_custody_sha256&&t.physical_custody_sha256===x.identities.pin.sha256,"Original70540-byte identities");
 const m=JSON.parse(x.manifest.body),ids=JSON.parse(x.identities.body);
 check("unchanged_56_60_counts",m.objects.length===56&&ids.objects.length===60&&t.required_selected_providers===56&&t.required_historical_identities===60,"Whole manifest and identities read; no provider objects retrieved");
 check("unchanged_222_parts",m.objects.reduce((n,o)=>n+o.parts.length,0)===222&&t.final_encoded_parts===222,"Original encoded-part inventory");
 check("unchanged_decoded_byte_bound",m.objects.reduce((n,o)=>n+o.expected_object.bytes,0)===122555208&&t.final_decoded_bytes===122555208,"Original admitted-byte total");
 check("standard_library_pin_exact",t.standard_pins_sha256===oldT.standard_pins_sha256,"Runtime standard pin unchanged");
 check("all_supplier_origins_exact",same(t.current_closure_origins,oldT.current_closure_origins)&&same(t.required_actual_parent273_admission,oldT.required_actual_parent273_admission)&&same(t.required_added_headten_provider_custody,oldT.required_added_headten_provider_custody),"No provider category, admission or source change");
 check("exporter_provenance_exact",same(t.zero_admission_export_provenance,oldT.zero_admission_export_provenance),"Strict finalized/runtime guards inherited unchanged");
 check("operative_peer_alias_exact",t.operative_peer_alias===oldT.operative_peer_alias,"Root must write its actual final peer at existing CURRENT_CONTROL_REVIEW.json path");
 check("original278_failure_join",t.current_executed_baseline.head===failure.head&&t.current_executed_baseline.run===failure.run_id&&t.current_executed_baseline.job===failure.job_id&&t.current_executed_baseline.runner.git_blob_sha1===x.oldRunner.pin.git_blob_sha1,"Actual original engine and failed source receipt retained");
 check("complete_failure_closure",t.required_original278_failure_closure.record.git_blob_sha1===x.failure.pin.git_blob_sha1&&t.required_original278_failure_closure.complete_log_recovery.git_blob_sha1===x.recovery.pin.git_blob_sha1&&t.required_original278_failure_closure.compiler_log.git_blob_sha1===x.log.pin.git_blob_sha1&&x.log.pin.bytes===24655,"All67 actual errors covered by source repair");
 check("historical_pending_log_not_rewritten",failure.status==="FAILED_ACTUAL_SOURCE_NO_ADMISSION_COMPLETE_LOG_RECOVERY_PENDING"&&recovery.status==="PASS_DATA_ONLY_ORIGINAL_LOG"&&recovery.original_native_cost_already_counted===true&&recovery.native_runs===0&&recovery.provider_runs===0,"Separate later DATA recovery closes the unchanged historical pending observation");
 check("original_once_cost_not_readded",t.required_original278_failure_closure.whole_seconds==="83.319456149"&&t.required_original278_failure_closure.leaf_seconds_included==="3.758744238"&&t.required_original278_failure_closure.new_charge_here===false,"Original whole charge includes leaf");
 check("original_receipt_identity_retained",same(t.required_original278_failure_closure.public_receipt,failure.public_receipt)&&same(t.current_executed_baseline.original_public_receipt,failure.public_receipt),"Complete receipt is a Root-held immutable origin, not reconstituted here");
 check("prior_source_authority_history_exact",same(t.historical_original278_source_authority,oldT.current_source_authority),"Prior188/320/18 retained, not relabeled current");
 check("prior276_baseline_history_exact",same(t.historical_actual276_baseline,oldT.current_executed_baseline),"Actual276 ancestry retained");
 let metaForward=JSON.parse(x.oldTemplate.body);for(const c of md.changes){if(c.after_present)metaForward[c.key]=c.after;else delete metaForward[c.key];}
 metaForward=Object.fromEntries(md.current_key_order.map(k=>[k,metaForward[k]]));
 check("template_whole_forward",JSON.stringify(metaForward,null,2)+"\n"===x.template.body,"Fourteen top-level value changes/additions");
 let metaInverse=JSON.parse(x.template.body);for(const c of [...md.changes].reverse()){if(c.before_present)metaInverse[c.key]=c.before;else delete metaInverse[c.key];}
 metaInverse=Object.fromEntries(md.old_key_order.map(k=>[k,metaInverse[k]]));
 check("template_whole_inverse",JSON.stringify(metaInverse,null,2)+"\n"===x.oldTemplate.body,"Original disabled template recovered exactly");
 check("metadata_fixed_scope",md.document_count===1&&md.top_level_operations===14&&md.changes.length===14,"No implicit metadata rewrite");
 return {schema:"native278r1-focused-author-controls-report-v1",rows,total:rows.length,passed:rows.filter(x=>x.pass).length,failed:rows.filter(x=>!x.pass).length,old_suite_executions:0,native_executions:0,provider_executions:0,workflow_dispatches:0,ref_mutations:0};
}

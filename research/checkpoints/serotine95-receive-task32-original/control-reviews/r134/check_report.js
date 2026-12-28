function checkTask32ControlReport(R,SC,BC,I,H){
 const rows=[],sort=v=>Array.isArray(v)?v.map(sort):v&&typeof v==="object"?Object.fromEntries(Object.keys(v).sort().map(k=>[k,sort(v[k])])):v,eq=(a,b)=>JSON.stringify(sort(a))===JSON.stringify(sort(b)),add=(id,ok)=>rows.push({id,pass:!!ok});
 const S=I.source_input,BI=I.binding_input;
 const required=["schema","status","source_commit","reviewer","checks_passed","checks_failed","receiver_sha256","validator_sha256","workflow_sha256","prepared_plan_sha256"];
 for(const k of required)add("required/"+k,Object.prototype.hasOwnProperty.call(R,k));
 add("exact-schema",R.schema==="p196-one-bundle-task32-receiver-control-review-v1");
 add("current-PASS",R.status==="PASS"&&R.checks_failed===0&&SC.checks_failed===0&&BC.checks_failed===0);
 add("actual-source-identity",R.source_commit===I.core&&R.reviewed_source_commit===I.core&&R.source_tree===I.tree&&R.source_prefix===I.prefix);
 add("current-binding-final",R.bound_commit===I.binding_commit&&R.author_final===I.author_final&&R.author_final_tree===BI.final_tree&&R.author_final_subtree===BI.final_subtree);
 add("distinct-current-nonauthor",R.reviewer===I.reviewer&&R.source_author===I.source_author&&R.reviewer!==R.source_author&&R.current_author_excluded===true);
 for(const[k,n]of [["receiver","receive_originals.py"],["validator","validate_originals.py"],["workflow","workflow_candidate.yml.txt"],["prepared_plan","RECEIVE_PLAN.json"]]){
  const p=S.references[n];add("required-exact-hash/"+k,R[k+"_sha256"]===p.sha256);add("complete-pin/"+k,eq(R[k+"_pin"],{bytes:p.bytes,sha256:p.sha256,git_blob:p.git_blob}));
 }
 add("exact-independent-counts",R.checks_passed===SC.checks_passed+BC.checks_passed&&SC.checks_passed===545&&BC.checks_passed===160&&eq(R.check_components,{current_source_custody:545,current_actual_binding:160}));
 add("whole-current-checks-pin",eq(R.current_source_checks_pin,H(JSON.stringify(SC,null,2)+"\n")));
 add("whole-binding-checks-pin",eq(R.current_binding_checks_pin,H(JSON.stringify(BC,null,2)+"\n")));
 add("fourteen-substantive-findings",R.findings_count===14&&R.findings.length===14&&new Set(R.findings.map(x=>x.id)).size===14&&R.findings.every(x=>x.finding.length>80&&x.evidence.length>0));
 add("no-blockers-or-source-correction",R.blockers.length===0&&R.current_source_correction_requested===false&&R.source_changed===false);
 add("fixed-selected-counts",R.accepted_module_count===1&&R.full_endpoint_count===1&&R.selected_member_count===10&&R.original_stage_receipt_count===3);
 add("complete-original-context",R.original_historical_provider_count===123&&R.original_source_object_count===246);
 add("whole-program-coverage",R.receiver_blocks===26&&R.literal_receiver_blocks===22&&R.validator_whole_literal&&R.stage_whole_literal&&R.reversible_receiver_frames===14&&R.reversible_workflow_frames===2&&R.whole_forward_inverse_exact);
 add("archive-unrequested",R.archive_latch.state==="UNREQUESTED0"&&R.archive_latch.requests===0&&R.archive_latch.maximum_requests===1);
 add("original-channels-closed",R.original_terminal_latch==="CLOSED_SPENT1"&&R.saved_parser_latch==="CLOSED_SPENT1");
 add("original-identity",R.original.run_id===52250630316&&R.original.job_id===161580831138&&R.original.run_attempt===1&&R.original.artifact_id===18031786794);
 add("distinct-zip-and-tar",R.original.zip_bytes===8910610&&R.original.tar_bytes===8928683&&R.original.zip_sha256!==R.original.tar_sha256);
 add("original-receipt-pins",eq(R.serialized_original_receipt_pins,SC.original_receipt_pins));
 add("selected-paths",eq(R.selected_member_paths,SC.selected_member_paths)&&R.selected_member_paths.length===10);
 add("object-pins-without-body",R.object_pin.bytes===1272328&&R.object_pin.sha256==="22682eb6196f3795741e08105ecae81860281810eeb8bc5dd23dd83e5dc034bb"&&R.object_body_read===false);
 add("actual-source-audit-origins",R.source_original_authority.commit==="eb30f5992743926c18bac411658fece69b598a22"&&R.audit_original_authority.commit==="a8b4023437003c7663f88c71febb2cac6802cf90");
 const api=R.full_original_API,endpoint=R.selected_module_order[0]+".actual196_one_six_fourteen_eight_incoming";
 add("full-API-single-endpoint",eq(api.endpoints,[endpoint])&&api.explicit_argument_counts[endpoint]===9&&api.argument_order[endpoint].length===9);
 for(const name of ["full_public_types","full_expanded_types","raw_public_types","raw_expanded_types"])add("complete-API-map/"+name,Object.keys(api[name]).length===1&&api[name][endpoint].length>1000);
 add("full-type-equality",api.full_public_types[endpoint]===api.full_expanded_types[endpoint]&&api.raw_public_types[endpoint]===api.raw_expanded_types[endpoint]&&api.raw_public_types[endpoint].trim()===api.full_public_types[endpoint]);
 add("unarmed-six-field-activation",R.prepared_unarmed&&eq(R.activation_field_allowlist,["status","activation_base","reviewed_source_commit","root_review","independent_review","prepared_plan_sha256"])&&R.two_distinct_non_author_controls_required);
 add("literal-group-v2",R.descriptor_schema==="p196-verified-original-modules-receiving-v2"&&R.original_authority_preserved&&!R.canonical_key_promotion);
 add("full-readback-count",R.all_current_core_leaves===17&&R.all_current_final_leaves===30&&R.source_leaves_preserved_in_final);
 add("complete-references",R.complete_ordinary_reference_count===45&&Object.keys(I.references).length===45&&R.complete_ordinary_reference_bytes===Object.values(I.references).reduce((n,r)=>n+r.bytes,0));
 add("author-counts-separate",R.author_counts_attributed.total===485&&R.author_counts_attributed.author_checker_executed===false&&R.author_checker_executions===0);
 for(const k of ["original_endpoint_requests","original_archive_requests","original_log_reads","original_parser_executions","opaque_body_reads","receiver_executions","native_processes","accepted_proof_replays","ref_mutations","workflow_mutations","author_checker_executions"])add("operation-zero/"+k,R[k]===0);
 add("no-native-or-receiving-credit",R.receiver_executed===false&&R.validator_executed_on_originals===false&&R.workflow_activated===false&&R.fresh_native_execution===false&&R.new_mathematical_credit===false);
 return{schema:"p196-r134-task32-receiver-report-contract-checks-v1",status:rows.every(x=>x.pass)?"PASS":"FAIL",source_commit:I.core,checks_passed:rows.filter(x=>x.pass).length,checks_failed:rows.filter(x=>!x.pass).length,rows};
}

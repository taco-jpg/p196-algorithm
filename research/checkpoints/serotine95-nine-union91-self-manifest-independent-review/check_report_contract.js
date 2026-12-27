function checkReportContract(report,E,source,P,H,R) {
 const checks=[];function check(name,pass){checks.push({name,pass:!!pass});}
 const c=JSON.parse(E.after["CONTROL_REVIEW_CONTRACT.json"].text);
 check("exact_current_schema",report.schema==="p196-r134-nine-source-union91-control-review-v1"&&report.schema===c.required_report_schema);
 check("exact_source_only_status",report.status==="CONTROL_SOURCE_PASS_NATIVE_PENDING"&&report.status===c.required_status);
 check("actual_core_reviewed",report.reviewed_commit===E.core.sha&&report.reviewed_commit==="c82286b6b691a2093f6d7350ce3b211e57945fd2");
 check("actual_binding",report.candidate_binding===E.author_binding.sha&&report.candidate_binding==="9f0c18c1142a79a136ff6c1c01490fee1f1dbfe9");
 check("actual_author_final",report.candidate_author_final===E.author_final.sha&&report.candidate_author_final==="0e7db6257e9546b1bd22d82fb47f98a41965af57");
 check("source_checks_exactly_reproduced",source.checks_passed===438&&source.checks_failed===0&&report.checks_passed===source.checks_passed&&report.checks_failed===source.checks_failed);
 check("no_blockers",Array.isArray(report.blockers)&&report.blockers.length===0);
 check("module_endpoint_stage_counts",report.new_module_count===9&&report.new_endpoint_count===9&&report.new_native_stages===27);
 check("provider_legacy_counts",report.old_module_count===91&&report.legacy_module_count===6&&report.legacy_graft_count===111);
 check("descriptor_exact",report.target_descriptor_sha256===c.target_descriptor_sha256&&report.target_descriptor_sha256==="fe45225f68a9f202f35bc20e14856fbd78ef4decd10308532fe798bcc259a10e");
 check("source_audit_approval_flags",report.source_api_reviews_preserved===true&&report.source_audit_changed===false&&report.received1912_binding_ready===true);
 check("all17_current_roles",Object.keys(c.roles).length===17);
 for(const[name,pin]of Object.entries(c.roles)){
  check("current_role_"+name,R.same(report[name],pin));
  const f=E.after[pin.path.slice(E.prefix.length+1)]||E.additional_current_role_records.find(x=>x.path===pin.path);
  check("whole_role_body_"+name,!!f&&R.pin(f)&&H(f.text).bytes===pin.bytes&&H(f.text).git_blob===pin.git_blob&&H(f.text).sha256===pin.sha256);
 }
 check("source_core_actual_parent",report.actual_source.parents.length===1&&report.actual_source.parents[0]===E.base.sha);
 check("binding_actual_parent",report.actual_author_binding.parents.length===1&&report.actual_author_binding.parents[0]===E.core.sha);
 check("author_final_actual_parent",E.author_final.parents.length===1&&E.author_final.parents[0].sha===E.author_binding.sha);
 check("publication_parent_is_current_Root_report",P.commit.sha==="4d1b569ea6ecde562bdf807a1d7703fddb7807a0"&&P.commit.parents.length===1&&P.commit.parents[0].sha===E.author_final.sha);
 check("complete_Root_report_pin",R.pin(P.report)&&P.report.git_blob==="0afe761217900d2cf4d63f7da646770fd0282fce"&&P.report.bytes===13923&&P.report.sha256==="023ae25924baa086855f48209c2a077a0319f6b83cb444d3084ae193e120f4fb");
 const root=JSON.parse(P.report.text);
 check("Root_current_report_same_core_distinct_reviewer",root.reviewed_commit===E.core.sha&&root.checks_passed===73&&root.checks_failed===0&&root.reviewer!==report.reviewer);
 check("independent_reviewer_nonempty",typeof report.reviewer==="string"&&report.reviewer.length>20&&report.reviewer.includes("Incoming"));
 check("separate_author_reproduction",report.author_reproduction.checks_passed===214&&report.author_reproduction.checks_failed===0&&report.author_reproduction.author_checks_counted_as_independent===false);
 check("author_model_qualification",report.author_reproduction.static_checks===191&&report.author_reproduction.metadata_model_cases===23&&report.author_reproduction.python_restorer_executed===false&&report.author_reproduction.tar_decoder_executed===false);
 check("findings_complete",report.findings_count===15&&report.independent_findings.length===15&&report.independent_findings.every(x=>typeof x.finding==="string"&&x.finding.length>50));
 check("whole_inverse_scope_exact",report.runtime_delta.restorer_frame_count===7&&report.runtime_delta.restorer_byte_delta===1205&&report.runtime_delta.controller_frame_count===1&&report.runtime_delta.restorer_whole_inverse===true&&report.runtime_delta.controller_whole_inverse===true);
 check("unchanged_whole_blocks",report.runtime_delta.unchanged_restorer_blocks===20&&report.runtime_delta.unchanged_controller_blocks===27);
 check("source_runtime_resources_unchanged",report.runtime_delta.source_audit_changes===0&&report.runtime_delta.workflow_changes===0&&report.runtime_delta.resource_limit_changes===0&&report.runtime_delta.provider_identity_changes===0);
 check("retained_member_inventory_counts",report.member_accounting.inventory_members===605&&report.member_accounting.physical_regular_members===606&&report.member_accounting.self_manifest_bytes===111032);
 check("current_scope_remains_inactive",report.current_scope.status==="PREPARED_INACTIVE"&&report.current_scope.source_commit===null&&report.current_scope.activation_base===null&&report.current_scope.root_control_review===null&&report.current_scope.independent_control_review===null&&report.current_scope.activation_authorized===false);
 check("all_review_operation_counters_zero",Object.values(report.operations).every(x=>x===0));
 check("no_execution_acceptance_or_activation",report.python_executed===false&&report.lean_executed===false&&report.native_acceptance===false&&report.branch_activation_authorized===false);
 check("no_saved_parser_replay",report.prior_measured_result.parser_reexecuted===false&&report.prior_measured_result.accepted_modules===0&&report.prior_measured_result.native_stages===0);
 check("historical_controls_not_fresh",report.previous_control_counts_counted_as_current===false&&report.historical_controls.every(x=>x.counts_counted_as_current===false));
 check("reviewer_corrections_disclosed",Array.isArray(report.reviewer_draft_corrections)&&report.reviewer_draft_corrections.length===2);
 check("no_general_196_claim",report.original196_status==="UNDECIDED");
 check("static_limitations_retained",report.limitations.length===4&&report.python_syntax_checked===false);
 return{schema:"p196-independent-union91-self-manifest-report-contract-v1",checks,checks_passed:checks.filter(x=>x.pass).length,checks_failed:checks.filter(x=>!x.pass).length,blockers:checks.filter(x=>!x.pass).map(x=>x.name)};
}

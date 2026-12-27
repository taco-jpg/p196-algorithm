function checkRuntimeReport(R,contract,checks,H,files,context) {
 const rows=[],ok=(name,value)=>rows.push({name,pass:!!value});
 const same=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
 ok("Native report schema",R.schema===contract.required_report_schema);
 ok("Native report status",R.status===contract.required_status);
 ok("Actual reviewed core",R.reviewed_commit===contract.reviewed_commit&&R.source_commit===context.core.sha);
 ok("Actual binding and author final",R.reviewed_binding_commit===context.binding.sha&&R.reviewed_author_final===context.final.sha);
 ok("Actual DATA identity",R.actual_data_snapshot===context.data.sha);
 ok("Fixed module and endpoint counts",R.new_module_count===9&&R.new_endpoint_count===9&&R.new_native_stages===27);
 ok("Fixed provider and graft counts",R.old_module_count===91&&R.legacy_module_count===6&&R.legacy_graft_count===111);
 ok("Exact descriptor",R.target_descriptor_sha256===contract.target_descriptor_sha256);
 for(const [name,value]of Object.entries(contract.required_literals))ok("Required literal "+name,same(R[name],value));
 for(const [role,pin]of Object.entries(contract.roles))ok("Required complete role pin "+role,same(R[role],pin));
 ok("Current independent output matches",R.checks_passed===checks.checks_passed&&R.checks_failed===0&&checks.checks_failed===0&&R.checks_passed===155);
 ok("Nonempty distinct reviewer identity",typeof R.reviewer==="string"&&R.reviewer.includes("R126")&&R.reviewer.includes("independent"));
 ok("All four source changes disclosed",R.baseline_source_files_changed===4&&R.source_bytes_added===4&&R.audit_files_changed===0&&R.public_types_or_proof_bodies_changed===false&&R.source_edits_after_reviewed_core===0);
 ok("No new source mathematical review credit",R.current_source_reviews.length===4&&R.independence.source_genuine_reviewer==="R134");
 ok("Prior checks attributed without replay",R.inherited_prior_control.independent_checks===756&&R.inherited_prior_control.report_contract_checks===44&&R.inherited_prior_control.reexecuted===false&&R.inherited_prior_control.added_to_current_count===false);
 ok("Native acceptance remains pending",R.native_acceptance===false&&R.lean_parse_verified===false&&R.python_execution_claim===false);
 ok("No forbidden operations",["lean","python","native","accepted_proof_replays","original_log_reads","original_payload_reads","original_parser_runs","workflow_edits","ref_actions"].every(k=>R.operations[k]===0));
 ok("Current full read boundaries are explicit",R.core_complete_text_versions===120&&R.binding_complete_text_versions===10&&R.final_complete_receipts===1&&R.current_unique_text_files===129);
 ok("Three complete frames and all66 callable blocks",R.runtime_change_frames===3&&R.whole_callable_blocks_unchanged===66);
 ok("Exact current cache cardinalities",R.cache_addresses===153&&R.cache_original_api_records===26&&R.opaque_metadata_entries===14&&R.cache_mappings_preserved_verbatim===145&&R.cache_addresses_replaced===8);
 ok("Findings are complete",R.findings_count===R.findings.length&&R.findings_count===12);
 ok("Sole actual publication parent",R.publication.intended_parent===context.final.sha&&R.publication.intended_parent_tree===context.final.tree.sha);
 ok("Reviewer correction is explicit",R.reviewer_harness_qualification.initial_current_result.failed===1&&R.reviewer_harness_qualification.final_current_result.failed===0&&R.reviewer_harness_qualification.candidate_corrections===0);
 return {schema:"p196-r126-nine-unused-binder-report-contract-checks-v1",checks_passed:rows.filter(x=>x.pass).length,checks_failed:rows.filter(x=>!x.pass).length,checks:rows,separate_from_runtime_checks:true};
}

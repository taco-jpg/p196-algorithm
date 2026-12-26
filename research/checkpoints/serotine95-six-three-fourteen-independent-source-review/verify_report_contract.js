function verifySixThreeFourteenReport(report,I,result){
 const checks=[],eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b),check=(id,ok)=>checks.push({id,status:ok?"PASS":"FAIL"});
 check("standard schema",report.schema==="p196-independent-source-api-review-v1");
 check("source/API native-pending status",report.status==="SOURCE_API_PASS_NATIVE_PENDING");
 check("exact current paired origin",report.reviewed_commit===I.config.pair&&report.source.commit===I.config.pair&&report.audit.commit===I.config.pair);
 for(const role of ["source","audit"]){const b=report[role],h=result.hashes[role];check("complete role "+role,b.path===I.files[role].path&&b.bytes===h.bytes&&b.sha256===h.sha256&&b.git_blob===h.git_blob&&b.git_blob_sha1===h.git_blob&&eq(report.input_roles[role],b));}
 check("genuine source independence",report.reviewer_agent==="/root/incoming_repair_gate"&&report.source_author==="R126 / earlier_witness_source"&&report.independent_of_source_author===true);
 check("exact module and full endpoint",report.module===result.module&&eq(report.endpoints,result.endpoints)&&report.endpoints.length===1);
 check("full public and expanded types",eq(report.full_public_types,result.full_public_types)&&eq(report.full_expanded_types,result.full_expanded_types)&&report.full_expanded_audit_matches_public_type_byte_for_byte===true);
 check("complete raw type maps",eq(report.raw_public_types,result.raw_public_types)&&eq(report.raw_expanded_types,result.raw_expanded_types)&&report.raw_public_audit_types_equal===true);
 check("nine caller map and order",eq(report.public_argument_counts,result.public_argument_counts)&&eq(report.explicit_argument_counts,result.public_argument_counts)&&eq(report.argument_order,result.argument_order)&&Object.values(report.public_argument_counts)[0]===9);
 check("actual FQN print commands",eq(report.source_axiom_commands,result.endpoints)&&eq(report.audit_axiom_commands,result.endpoints)&&report.source_axiom_commands_inside_namespace===true);
 check("Foundation only",eq(report.imports,["P196.Foundations.LychrelDigitSums"]));
 check("all32 actual row fields",report.complete_same_history_fields===32&&report.history_fields.length===32&&eq(report.history_rows,result.history_rows));
 check("nineteen exact donors",report.existing_helper_reuse.length===19&&eq(report.existing_helper_reuse,result.donor_bindings));
 check("current checks and zero blockers",report.checks_passed===result.checks_passed&&report.checks_failed===0&&eq(report.blockers,[])&&result.checks_failed===0);
 check("no source correction or reviewer edit",report.source_correction_required===false&&eq(report.requested_source_changes,[])&&report.source_or_audit_edits_by_reviewer===false);
 check("runtime and axiom boundary",report.native_acceptance===false&&report.native_axiom_output_status==="UNOBSERVED_NATIVE_PENDING"&&eq(report.required_future_native_axiom_allowlist,["Classical.choice","Quot.sound","propext"]));
 check("zero native original binary or validator action",["native_executions","compiler_actions","accepted_proof_reexecutions","original_endpoint_requests","binary_reads","validator_invocations","intake_invocations","ref_mutations","census_executions"].every(k=>report.operations[k]===0));
 check("no occurrence or global exclusion",report.occurrence_claim===false&&report.global_exclusion_claim===false);
 check("manual mathematics distinct from static checks",report.findings.length===13&&report.check_accounting.independent_mathematical_findings===13&&report.check_accounting.new_or_repeated_scalar_census_executions===0);
 return{schema:"p196-six-three-fourteen-review-contract-checks-v1",checks_passed:checks.filter(x=>x.status==="PASS").length,checks_failed:checks.filter(x=>x.status==="FAIL").length,checks};
}

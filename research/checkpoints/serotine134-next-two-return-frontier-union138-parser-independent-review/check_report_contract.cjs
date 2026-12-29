"use strict";
function checkReportContract(R,I,H){
 const rows=[],add=(name,pass)=>rows.push({name,pass:!!pass});
 const stable=v=>v&&typeof v==="object"?(Array.isArray(v)?v.map(stable):Object.fromEntries(Object.keys(v).sort().map(k=>[k,stable(v[k])]))):v;
 const eq=(a,b)=>JSON.stringify(stable(a))===JSON.stringify(stable(b));
 const J=id=>JSON.parse(I.bodies[id]); const cfg=I.config,st=J("source:STATIC_INPUTS.json"),c=J("binding:binding/PARSER_CONTRACT.json");
 const origin=id=>I.references.find(x=>x.id===id);
 add("schema",R.schema==="p196-independent-original-parser-source-review-v1");
 add("status",R.status==="SOURCE_REVIEW_PASS_ACTUAL_INPUT_PENDING");
 add("distinct_reviewer",R.reviewer==="Serotine134"&&R.reviewer_agent==="/root/verification_access"&&R.source_author_agent==="/root/native117_retry"&&R.independent===true);
 for(const k of ["reviewed_commit","source_commit","source_origin","source_origin_commit"])add(k,R[k]===cfg.core);
 add("source_tree",R.source_tree===cfg.core_tree);
 add("source_parent",R.source_parent===cfg.runtime_binding&&eq(R.source_parents,[cfg.runtime_binding]));
 add("author_final",R.author_final===cfg.author_final);
 for(const [k,id] of [["source","source:native_transcript_parser.cjs"],["static_packet","source:STATIC_INPUTS.json"],["binding","binding:ACTUAL_PARSER_BINDING.json"]]) {
  const x=origin(id),p=H(I.bodies[id]);add(k+"_origin",R[k].commit===x.commit&&R[k].path===x.path);add(k+"_pin",["bytes","sha256","git_blob"].every(t=>R[k][t]===p[t]));
 }
 add("current_runtime",R.native_source===cfg.runtime_core&&R.native_binding===cfg.runtime_binding);
 add("counts",eq(R.current_counts,st.fixed_counts));
 add("full_inventory",eq(R.full_type_inventory,st.fullTypes));
 add("source_authorities",eq(R.source_authorities,J("source:SOURCE_AUTHORITY.json")));
 add("complete_maps_and_numeric_count",R.all_four_complete_type_maps===true&&R.explicit_imported_types===3);
 add("all138_objects",eq(R.expected_old_objects,st.expectedOldObjects)&&Object.keys(R.expected_old_objects).length===138);
 add("union_pin",eq(R.provider_union_pin,st.provider_union_pin));
 add("checker_and_stage",R.official_checker_sha256===st.expectedCheckerSha256&&eq(R.strict_stage_pin,st.native_stage_pin));
 add("workflow",R.workflow.path===st.expected_workflow_path&&R.workflow.name===st.expected_workflow_name&&eq(R.workflow.steps,st.expected_step_names));
 add("freeze_fields",eq(R.freeze_fields,st.freeze_fields));
 add("limits",eq(R.parser_limits,st.parser_limits));
 for(const k of ["input_schema","result_schema","wrapper_schema","static_schema"])add(k,R[k]===c[k]);
 add("export",R.current_parser_export===c.wrapper_export);
 add("findings",R.findings.length===16&&R.findings_count===16&&R.findings.every(x=>x.status==="PASS"&&typeof x.conclusion==="string"));
 add("no_blockers",R.blockers.length===0&&R.candidate_corrections_requested===0);
 add("checks_consistent",R.checks_failed===0&&R.checks_passed===430&&R.checks.length===430&&R.checks.every(x=>x.pass));
 add("complete_input_count",R.whole_input_reference_count===I.references.length&&R.whole_input_reference_bytes===I.references.reduce((s,x)=>s+x.bytes,0));
 add("author_separate",R.author_checks_separately_attributed.current_source===217&&R.author_checks_separately_attributed.credited_as_current===0&&R.author_checks_separately_attributed.reexecuted===false);
 add("historical_separate",R.baseline.historical_source_checks===584&&R.baseline.historical_contract_checks===54&&R.baseline.historical_checks_credited_as_current===0&&R.baseline.reexecuted===false);
 add("runtime_authorship_disclosed",R.participation_disclosure.current_runtime_author===true&&R.participation_disclosure.current_parser_author===false);
 add("observer_corrections_disclosed",R.documentary_notes.length===2&&R.documentary_notes.every(x=>x.candidate_change===false));
 for(const k of ["actual_parser_invocations","synthetic_parser_invocations","parser_function_evaluations","author_checker_reexecutions","old_suite_reexecutions","original_requests","archive_requests","opaque_body_reads","native_processes","accepted_proof_replays","ref_mutations","workflow_mutations"])add(k,R[k]===0);
 add("no_native_or_global_claim",R.native_acceptance_claimed===false&&R.original196_status==="UNDECIDED");
 add("pure_reproduction",R.reproduction.parser_execution_allowed===false&&R.reproduction.source_checker==="check_parser_source.cjs");
 return {schema:"p196-serotine134-next2-parser-report-contract-checks-v1",checks_passed:rows.filter(x=>x.pass).length,checks_failed:rows.filter(x=>!x.pass).length,checks:rows};
}
module.exports={checkReportContract};

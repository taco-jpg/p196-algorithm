"use strict";
function checkReport(R,I,H){
 const rows=[],add=(name,pass)=>rows.push({name,pass:!!pass});
 const stable=v=>v&&typeof v==="object"?(Array.isArray(v)?v.map(stable):Object.fromEntries(Object.keys(v).sort().map(k=>[k,stable(v[k])]))):v,eq=(a,b)=>JSON.stringify(stable(a))===JSON.stringify(stable(b));
 const api=JSON.parse(I.bodies["current-api"]),cfg=I.config;
 add("schema",R.schema==="p196-independent-source-api-review-v1");
 add("status",R.status==="SOURCE_API_PASS_NATIVE_PENDING");
 add("distinct_reviewer",R.reviewer_agent==="/root/verification_access"&&R.source_author_agent==="/root/v1_minimal_review"&&R.independent_review===true);
 for(const k of ["reviewed_commit","source_commit","source_origin","source_origin_commit","source_snapshot","audit_origin","audit_origin_commit","audit_snapshot"])add(k,typeof R[k]==="string"&&R[k]===cfg.core);
 add("actual_parent",R.author_final===cfg.author_final&&R.review_parent_commit===cfg.author_final);
 add("module_and_endpoints",R.module===cfg.module&&eq(R.endpoints,api.endpoints));
 for(const [field,id] of [["source","current-source"],["audit","current-audit"],["source_api_bindings_origin","current-api"],["actual_source_binding","current-binding"]]){
  const ref=I.references.find(x=>x.id===id),pin=H(I.bodies[id]);
  add("origin:"+field,R[field].commit===ref.commit&&R[field].path===ref.path);
  add("pin:"+field,["bytes","sha256","git_blob"].every(k=>R[field][k]===pin[k]));
 }
 add("numeric_counts",R.full_endpoint_count===3&&R.full_type_count===3&&R.explicit_imported_types===3&&typeof R.explicit_imported_types==="number");
 add("standard_representation",R.source_review_representation==="standard-endpoint-maps-trimmed"&&R.explicit_imported_types_representation==="exact-count");
 for(const k of ["raw_public_types","raw_expanded_types","full_public_types","full_expanded_types","argument_order","explicit_argument_counts"])add("full_map:"+k,eq(R[k],api[k]));
 for(const ep of R.endpoints){add("raw_public_pin:"+ep,eq(R.raw_public_type_pins[ep],H(api.raw_public_types[ep])));add("raw_expanded_pin:"+ep,eq(R.raw_expanded_type_pins[ep],H(api.raw_expanded_types[ep])));}
 add("byte_literal_audit",R.full_expanded_audit_matches_public_type_byte_for_byte===true);
 add("print_commands",eq(R.source_axiom_commands,api.source_axiom_commands)&&eq(R.audit_axiom_commands,api.audit_axiom_commands));
 add("source_checks",R.checks_passed===204&&R.checks_failed===0&&R.checks.length===204&&R.checks.every(x=>x.pass));
 add("findings",R.findings.length===16&&R.findings_count===16&&R.findings.every(x=>x.status==="PASS"));
 add("no_corrections_or_blockers",R.blockers.length===0&&R.candidate_source_corrections===0);
 add("whole_read",R.whole_source_and_audit_read===true);
 add("reference_count",R.whole_input_reference_count===I.references.length&&R.whole_input_reference_bytes===I.references.reduce((s,r)=>s+r.bytes,0));
 add("literal_donor_counts",R.literal_donor_custody.length===18&&R.declaration_accounting.all===32&&R.declaration_accounting.new_scalar_lemmas===5);
 add("dependent_genuine_boundary",R.dependency_boundary.task51.status==="SOURCE_API_PASS_NATIVE_PENDING"&&R.dependency_boundary.task51_native_acceptance_claimed===false);
 add("earlier_participation_disclosed",R.reviewer_participation.earlier_task50_whole_genuine_author===true&&R.reviewer_participation.earlier_task51_limited_three_scalar_consultation===true&&R.reviewer_participation.current_source_author===false);
 add("author_evidence_separate",R.author_evidence.author_source_checks===142&&R.author_evidence.author_returned_checks===163&&R.author_evidence.current_credit===0&&R.author_evidence.author_checks_reexecuted===0);
 add("diagnostic_not_reexecuted",R.author_evidence.saved_scalar_assignments===684&&R.author_evidence.saved_scalar_counterexamples===0&&R.author_evidence.diagnostic_reexecuted===false);
 add("observer_only_correction",R.reviewer_only_corrections.length===1&&R.reviewer_only_corrections[0].candidate_change===false);
 for(const k of ["native_acceptance","lean_compiler_invoked","lean_parse_verified","kernel_verified","axiom_output_observed","p196_resolved","source_changed_by_reviewer","audit_changed_during_review"])add(k,R[k]===false);
 add("zero_external_operations",Object.values(R.operations).every(x=>x===0));
 add("source_only_reproduction",R.reproduction.old_or_current_scalar_program_evaluation===false);
 return {schema:"p196-serotine134-nine-seven-twelve-report-contract-v1",checks_passed:rows.filter(x=>x.pass).length,checks_failed:rows.filter(x=>!x.pass).length,checks:rows};
}
module.exports={checkReport};

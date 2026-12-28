function checkReport(R,T,E,H){
const checks=[],q=(name,pass)=>checks.push({name,pass:!!pass}),A=JSON.parse(T.api),eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b),eps=A.endpoints;
q("standard_schema",R.schema==="p196-independent-source-api-review-v1"&&T.strict_contract.includes('STANDARD = "'+R.schema+'"'));
q("strict_pending_status",R.status==="SOURCE_API_PASS_NATIVE_PENDING"&&R.native_acceptance===false&&R.checks_failed===0);
q("current_candidate_identity",R.reviewed_commit==="4adbdfde1c2d3280fd6dc0026ff325f1827b8077"&&R.module===A.module&&eq(R.endpoints,eps));
for(const kind of ["source","audit"]){q("actual_origin_aliases_"+kind,[R[kind+"_origin"],R[kind+"_origin_commit"],R[kind].commit].every(x=>x===A[kind+"_origin"]));q("actual_file_"+kind,R[kind].path===A[kind].path&&["bytes","sha256","git_blob"].every(x=>R[kind][x]===H(T[kind])[x]));}
for(const key of ["full_public_types","full_expanded_types","raw_public_types","raw_expanded_types","argument_order","explicit_argument_counts"])q("complete_map_"+key,eq(R[key],A[key])&&eq(Object.keys(R[key]),eps));
q("numeric_two_counts",["full_endpoint_count","full_type_count","explicit_imported_types"].every(x=>typeof R[x]==="number"&&R[x]===2));
for(const e of eps){q("complete_imported_equality_"+e,R.raw_public_types[e]===R.raw_expanded_types[e]&&R.full_public_types[e]===R.raw_public_types[e].trim()&&R.full_expanded_types[e]===R.raw_expanded_types[e].trim());q("nine_callers_"+e,R.explicit_argument_counts[e]===9&&eq(R.argument_order[e],["k","W","d","hcanon","hW","h0","h1","h2","h3"]));}
q("distinct_current_source_reviewer",R.reviewer_agent==="/root"&&R.source_author_agent==="/root/v1_minimal_review"&&R.independent_review===true);
q("candidate_source_blockers_absent",eq(R.blockers,[])&&eq(R.candidate_source_corrections,[]));
q("reviewer_only_schema_correction_disclosed",R.reviewer_only_corrections.length===1&&R.reviewer_only_corrections[0].scope==="reviewer_only_input_schema");
q("source_count_exact",R.checks_passed===121&&R.whole_input_reference_count===15&&R.whole_input_reference_bytes===298411&&E.length===15);
q("compiler_and_kernel_pending",R.lean_compiler_invoked===false&&R.lean_parse_verified===false&&R.kernel_verified===false&&R.observed_axioms===null);
q("supplier_source_audit_historical_review_exact",R.dependency_boundary.source.commit==="8d3df72fdff1064fc0fe4ba12b3bf261945bf7bd"&&R.dependency_boundary.audit.commit==="8d3df72fdff1064fc0fe4ba12b3bf261945bf7bd"&&R.dependency_boundary.historical_genuine.commit==="38ba37f252dcf5b6a183c88a2277981030692d1e");
q("supplier_native_gate_retained",R.dependency_boundary.source_native_ready===false&&R.dependency_boundary.native_pending===true&&R.dependency_boundary.compatibility_requirements.by_contra_sites.length===4);
q("new_diagnostics_correctly_qualified",R.check_counting.new_diagnostic_models===3&&R.check_counting.new_diagnostic_assignments===192&&R.check_counting.new_diagnostics_are_not_Lean_verification===true);
for(const [k,v] of Object.entries(R.operations))q("operation_boundary_"+k,v===0);
q("global_conjecture_unresolved",R.p196_resolved===false&&R.original196_status==="UNDECIDED"&&R.dependency_boundary.global_closed_family===false);
return checks;
}
module.exports={checkReport};

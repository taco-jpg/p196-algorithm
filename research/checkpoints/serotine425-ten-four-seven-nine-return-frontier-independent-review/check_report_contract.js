function checkReportContract(report,input,result,documents,H) {
 const checks=[],add=(name,pass)=>checks.push({name,pass:!!pass}),eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
 const N=result.node;
 add("standard genuine schema/status",report.schema==="p196-independent-source-api-review-v1"&&report.status==="SOURCE_API_PASS_NATIVE_PENDING");
 add("exact subject 和 origin commit",report.module===input.subject&&report.reviewed_commit===input.reviewed_commit&&report.author_packet_final===input.author_final);
 for(const role of ["source","audit"]){
  const ref=input.references[role];
  add("complete "+role+" origin",report[role].commit===ref.ref&&report[role].path===ref.path&&report[role+"_origin_commit"]===ref.ref&&report[role+"_origin_path"]===ref.path);
  add("complete "+role+" hash",["bytes","sha256","git_blob"].every(k=>report[role][k]===H(ref.content)[k]));
 }
 add("three explicit numeric type counts",report.full_type_count===3&&report.full_endpoint_count===3&&report.explicit_imported_types===3);
 add("complete endpoint list",eq(report.endpoints,N.endpoints));
 for(const key of ["full_public_types","full_expanded_types","raw_public_types","raw_expanded_types"])
  add("entire "+key,eq(report[key],N[key]));
 add("complete argument orders 和 counts",eq(report.argument_order,N.argument_order)&&eq(report.explicit_argument_counts,N.explicit_argument_counts));
 add("exact raw byte 和 character counts",eq(report.complete_raw_type_bytes,N.endpoints.map(n=>H(N.raw_public_types[n]).bytes))&&eq(report.complete_raw_type_characters,N.endpoints.map(n=>N.raw_public_types[n].length)));
 add("whole raw source 和 expanded pins",eq(report.raw_public_type_pins,N.raw_public_type_pins)&&eq(report.raw_expanded_type_pins,Object.fromEntries(Object.entries(N.raw_expanded_types).map(([k,v])=>[k,H(v)]))));
 add("observed current genuine count",report.checks_passed===result.checks_passed&&report.checks_failed===0&&result.checks_failed===0);
 add("seventeen substantive findings",report.findings_count===17&&report.findings.length===17&&report.blockers.length===0);
 add("all complete declaration bodies",report.declaration_count===36&&report.private_declaration_count===33&&report.public_declaration_count===3&&report.whole_source_and_audit_read&&report.private_theorem_bodies_read&&report.complete_public_proofs_read);
 add("donor authorship disclosure retained",eq(report.reviewer_qualification,input.qualification)&&report.reviewer_qualification.prior_authorship.prior_module_genuine_approval_granted_here===false);
 add("no author credit transfer",report.author_checks_attributed.executed_by_reviewer===false&&report.author_checks_attributed.checks_passed===105&&report.retained_scalar_diagnostics_attributed.executed_by_reviewer===false);
 add("only accepted imports",eq(report.dependencies.direct_imports,N.direct_imports)&&report.dependencies.native_pending_direct_imports.length===0&&report.dependencies.minimal_unaccepted_closure.module_count===1&&report.dependencies.minimal_unaccepted_closure.endpoints===3);
 add("same full parent append 和 terminal transport",report.full_statement_transport.parent_pin.bytes===1682&&report.full_statement_transport.child_pin.bytes===4586&&report.full_statement_transport.append_pin.bytes===2904&&report.full_statement_transport.parent_literal_prefix&&eq(report.full_statement_transport.terminal_substitution,{k:"(((k-1)-1)-1)",d:"r",p:"s"}));
 for(const [role,path]of [["mathematical_review","MATHEMATICAL_REVIEW.md"],["reviewer_qualification","REVIEWER_QUALIFICATION.json"],["reviewer_corrections","REVIEWER_CORRECTIONS.json"]])
  add("whole review document "+path,eq(H(documents[path]),report[role+"_pin"]));
 add("source 和 audit unchanged",report.source_changed===false&&report.reviewer_source_correction_requested===false);
 add("actual fourteen unique ordinary references",report.whole_ordinary_reference_count===result.unique_ordinary_reference_count&&report.whole_ordinary_reference_count===14&&report.whole_ordinary_reference_bytes===result.unique_ordinary_reference_bytes);
 add("no native acceptance or observed axioms",report.native_acceptance===false&&report.lean_parse_verified===false&&report.observed_axioms===null&&report.original196_status==="UNDECIDED");
 add("all prohibited actions zero",["lean_compiler_executions","native_processes","accepted_proof_replays","author_checker_executions","retained_scalar_census_executions","new_graph_census","original_requests","original_log_reads","archive_requests","opaque_body_reads","ref_mutations","workflow_mutations"].every(k=>report[k]===0));
 return {schema:"p196-task44-genuine-report-contract-v1",checks_passed:checks.filter(x=>x.pass).length,checks_failed:checks.filter(x=>!x.pass).length,checks};
}

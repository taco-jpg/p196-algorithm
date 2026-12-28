
function checkCurrentNative123Report(I,B,R,C,H,Q,checker,notes,corrections){
 const out=[],ck=(name,pass)=>out.push({name,pass:!!pass});
 const can=x=>x===null||typeof x!=="object"?JSON.stringify(x):Array.isArray(x)?"["+x.map(can).join(",")+"]":"{"+Object.keys(x).sort().map(k=>JSON.stringify(k)+":"+can(x[k])).join(",")+"}",eq=(a,b)=>can(a)===can(b);
 const contract=JSON.parse(B["bound/CONTROL_REVIEW_CONTRACT.json"]);
 ck("report/schema",R.schema===contract.required_report_schema);ck("report/status",R.status===contract.required_status);
 ck("report/currentCore",R.reviewed_commit===I.core&&R.source_commit===I.core&&contract.reviewed_commit===I.core);
 ck("report/currentBinding",R.source_binding_commit===I.bound&&R.source_tree===I.core_tree&&R.source_subtree===I.core_subtree);
 ck("report/currentAuthorFinal",R.author_final===I.author_final&&R.publication_parent===I.author_final);
 for(const k of ["new_module_count","new_endpoint_count","old_module_count","new_native_stages","legacy_module_count","legacy_graft_count","target_descriptor_sha256"])ck("report/contract/"+k,eq(R[k],contract[k]));
 for(const[k,v]of Object.entries(contract.required_literals))ck("report/literal/"+k,eq(R[k],v));
 for(const[k,v]of Object.entries(contract.roles))ck("report/role/"+k,eq(R[k],v));
 for(const k of contract.required_positive_fields)ck("report/positive/"+k,typeof R[k]==="number"&&R[k]>0);
 for(const k of contract.required_nonempty_fields)ck("report/nonempty/"+k,typeof R[k]==="string"&&R[k].length>0);
 ck("report/independentIdentity",R.reviewer===Q.reviewer&&R.reviewer==="R134 /root/verification_access"&&Q.current_runtime_author==="Native117 /root/native117_retry"&&!Q.current_runtime_source_authored_by_reviewer);
 ck("report/checks",R.checks_passed===C.checks_passed&&C.checks_failed===0&&R.checks_failed===0&&eq(R.check_components,C.components));
 ck("report/noBlockers",Array.isArray(R.blockers)&&R.blockers.length===0);
 ck("report/findings",R.findings.length===18&&new Set(R.findings.map(x=>x.id)).size===18);
 ck("report/currentCheckerPin",eq(R.checker_pin,H(checker)));
 ck("report/notesPin",eq(R.review_notes_pin,H(notes)));
 ck("report/qualificationPin",eq(R.reviewer_qualification_pin,H(JSON.stringify(Q,null,2)+"\n")));
 ck("report/correctionsPin",eq(R.corrections_pin,H(JSON.stringify(corrections,null,2)+"\n")));
 ck("report/rejectedCandidatePreserved",corrections.rejected_candidate.source===I.rejected_core&&corrections.rejected_candidate.semantic_failed===3&&corrections.current_correction.source===I.core);
 ck("report/authorNotIndependent",R.author_evidence.attributed_only===true&&R.author_evidence.returned_total===2488);
 ck("report/inputCount",R.input_counts.complete_ordinary_references===Object.keys(I.references).length&&R.input_counts.complete_metadata_responses===Object.keys(I.metadata).length);
 ck("report/inputBytes",R.input_counts.ordinary_reference_bytes===Object.values(I.references).reduce((n,r)=>n+r.bytes,0)&&R.input_counts.metadata_response_bytes===Object.values(I.metadata).reduce((n,r)=>n+r.bytes,0));
 for(const k of ["original_endpoint_requests","original_parser_invocations","archive_requests","opaque_body_reads","native_processes","accepted_proof_replays","ref_mutations","workflow_activation_actions"])ck("report/noAction/"+k,R[k]===0);
 ck("report/noNativePromotion",R.native_acceptance===false&&R.original196_status==="UNDECIDED");
 return {schema:"p196-r134-native123-report-contract-checks-v1",checks_passed:out.filter(x=>x.pass).length,checks_failed:out.filter(x=>!x.pass).length,checks:out};
}

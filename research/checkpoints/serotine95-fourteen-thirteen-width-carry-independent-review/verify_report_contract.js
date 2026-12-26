function verifyFourteenWidthReport(report,i,result,H){
 const checks=[],add=(name,pass)=>checks.push({name,pass:!!pass}),eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b),pinEq=(a,b)=>["bytes","sha256","git_blob"].every(k=>a[k]===b[k]);
 add("standard source review schema",report.schema==="p196-independent-source-api-review-v1");
 add("standard source pass/native-pending status",report.status==="SOURCE_API_PASS_NATIVE_PENDING");
 add("actual repaired reviewed commit",report.reviewed_commit===i.config.pair);
 add("exact ordered full1 endpoint",eq(report.endpoints,result.endpoints)&&report.endpoints.length===1);
 for(const role of ["source","audit"]){
  add(role+" exact paired origin",report[role].commit===i.config.pair&&report[role].path===i[role].path);
  add(role+" complete actual pins and Git alias",pinEq(report[role],H(i[role].content))&&report[role].git_blob_sha1===H(i[role].content).git_blob);
 }
 for(const k of ["raw_public_types","raw_expanded_types","full_public_types","full_expanded_types"])add("literal complete "+k,eq(report[k],result[k]));
 add("full type equality flags",report.full_expanded_audit_matches_public_type_byte_for_byte===true&&report.raw_public_and_audit_byte_identical===true&&eq(report.raw_public_types,report.raw_expanded_types));
 add("literal nine-caller maps",eq(report.explicit_argument_counts,result.explicit_argument_counts)&&eq(report.argument_order,result.argument_order));
 add("actual raw and trimmed public pins",eq(report.public_type_pins,result.type_pins)&&eq(report.trimmed_public_type_pins,result.trimmed_type_pins));
 add("fresh counts exclude prior and author checks",report.checks_passed===result.checks_passed&&report.checks_failed===0&&result.checks_failed===0);
 add("no blocker or requested source change",report.blockers.length===0&&report.source_corrections_requested.length===0);
 add("eight explicit mathematical findings",report.mathematical_findings_count===8);
 add("native status remains unobserved",report.native_acceptance===false&&report.observed_native_axioms===null&&report.source_native_status==="NOT_EXECUTED_IN_THIS_REVIEW");
 add("fixed allowed axiom expectation",eq(report.expected_allowed_axioms,["propext","Classical.choice","Quot.sound"]));
 add("author and reviewer distinct with analogous repair disclosed",report.source_author===i.independence.author&&report.reviewer===i.independence.reviewer&&report.source_author!==report.reviewer&&report.independence_disclosure.includes("analogous TwoNine"));
 add("exact historical baseline report pin",report.baseline_review.commit===i.config.baseline_review&&report.baseline_review.path===i.config.baseline_review_path&&pinEq(report.baseline_review,H(i.baseline_review.content)));
 add("historical checks not accumulated",report.baseline_reuse.prior_checks_passed===50&&report.baseline_reuse.prior_mathematical_findings===7&&report.baseline_reuse.rerun===false&&report.baseline_reuse.counted_as_current_checks===false);
 add("exact local public-proof repair scope",report.proof_delta.changed_declarations===1&&report.proof_delta.unchanged_private_declarations===8&&report.proof_delta.unchanged_signatures===9&&report.proof_delta.byte_delta===118&&report.proof_delta.whole_source_forward_exact===true&&report.proof_delta.whole_source_inverse_exact===true);
 const f=JSON.parse(i.failure["ORIGINAL_ACCEPTANCE.json"].content);
 add("actual native partition retained",eq(report.observed_baseline_failure.identity,f.identity)&&eq(report.observed_baseline_failure.partition,f.partition)&&report.observed_baseline_failure.parser_checks_passed===166&&report.observed_baseline_failure.parser_checks_failed===0);
 add("actual failure text and receipt pinned",["LEAN_ERRORS.txt","ORIGINAL_ACCEPTANCE.json"].every(n=>report.observed_baseline_failure.inputs[n].commit===i.config.failure_commit&&report.observed_baseline_failure.inputs[n].path===i.failure[n].path&&pinEq(report.observed_baseline_failure.inputs[n],H(i.failure[n].content))));
 add("immutable candidate documents bind current pair",/^[0-9a-f]{40}$/.test(i.documentation.final)&&report.candidate_documentation.commit===i.documentation.commit&&report.candidate_documentation.final===i.documentation.final&&report.candidate_documentation.source_audit_unchanged===true);
 add("review restrictions maintained",report.no_scalar_census===true&&["scalar_census_invocations","accepted_proof_reexecutions","original_endpoint_actions","binary_reads","native_actions","validator_or_intake_actions","ref_mutations","source_edits"].every(k=>report[k]===0));
 add("original 196 remains undecided",report.original196_status==="UNDECIDED");
 return{checks_passed:checks.filter(x=>x.pass).length,checks_failed:checks.filter(x=>!x.pass).length,checks};
}

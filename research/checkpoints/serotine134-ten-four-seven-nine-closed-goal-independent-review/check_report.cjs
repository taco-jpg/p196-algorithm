"use strict";
function checkReport(input,report,result,H) {
  const checks=[],add=(id,ok)=>checks.push({id,ok:!!ok});
  const stable=x=>Array.isArray(x)?"["+x.map(stable).join(",")+"]":x&&typeof x==="object"?"{"+Object.keys(x).sort().map(k=>JSON.stringify(k)+":"+stable(x[k])).join(",")+"}":JSON.stringify(x);
  const eq=(a,b)=>stable(a)===stable(b),refs=Object.fromEntries(input.references.map(r=>[r.id,r]));
  const api=JSON.parse(refs["API_BINDINGS.json"].text),prior=JSON.parse(refs.baseline_genuine.text);
  add("standard-schema",report.schema==="p196-independent-source-api-review-v1");
  add("exact-source-api-status",report.status==="SOURCE_API_PASS_NATIVE_PENDING");
  add("distinct-current-reviewer",report.reviewer==="/root/verification_access"&&report.current_repair_author.includes("/root/v1_minimal_review"));
  add("exact-module-endpoints",report.module===api.module&&eq(report.endpoints,api.endpoints));
  add("strict-current-origin-aliases",[report.reviewed_commit,report.source_origin_commit,report.source_origin,report.source.commit].every(x=>typeof x==="string"&&x===api.source_origin));
  add("strict-original-audit-aliases",[report.audit_origin_commit,report.audit_origin,report.audit.commit].every(x=>typeof x==="string"&&x===api.audit_origin));
  add("complete-source-path-pin",eq(report.source,{commit:api.source_origin,...api.source})&&report.source_origin_path===api.source.path);
  add("complete-audit-path-pin",eq(report.audit,{commit:api.audit_origin,...api.audit})&&report.audit_origin_path===api.audit.path);
  add("actual-author-final",report.author_packet_final===input.author_final);
  add("standard-map-representation",report.source_review_representation==="standard-endpoint-maps-trimmed"&&report.explicit_imported_types_representation==="exact-count");
  add("numeric-three-types",report.explicit_imported_types===3&&report.full_type_count===3&&report.full_endpoint_count===3);
  for(const k of ["full_public_types","full_expanded_types","raw_public_types","raw_expanded_types"])add("complete-map:"+k,eq(report[k],api[k])&&eq(Object.keys(report[k]).sort(),api.endpoints.slice().sort()));
  add("all-argument-vectors",eq(report.argument_order,api.argument_order)&&eq(report.explicit_argument_counts,api.explicit_argument_counts));
  for(const ep of api.endpoints) {
    add("current-caller:"+ep,report.imported_callers[ep].endpoint===ep&&eq(report.imported_callers[ep].args,api.argument_order[ep]));
    add("raw-type-pins:"+ep,eq(report.raw_public_type_pins[ep],H(api.raw_public_types[ep]))&&eq(report.raw_expanded_type_pins[ep],H(api.raw_expanded_types[ep])));
  }
  add("fresh-executed-source-result",result.failed===0&&result.passed===175&&report.checks_passed===result.passed&&report.checks_failed===result.failed);
  add("exact-source-delta",report.source_byte_delta===-10&&report.declaration_count===36&&report.whole_other_declarations_literal===35&&report.public_proofs_literal===3);
  add("one-private-change",eq(report.changed_private_declarations,["incoming_ten_four_seven_nine_growing_profile"]));
  add("historical-genuine-is-attributed",report.reused_genuine_reviews.length===1&&report.reused_genuine_reviews[0].commit===refs.baseline_genuine.commit&&report.reused_genuine_reviews[0].git_blob===refs.baseline_genuine.git_blob&&report.reused_genuine_reviews[0].attributed_checks===prior.checks_passed&&report.reused_genuine_reviews[0].current_executions===0);
  add("author-results-not-independent",report.author_checks_attributed_only.focused===167&&report.author_checks_attributed_only.returned===174&&report.author_checks_attributed_only.independent_executions===0);
  add("complete-ordinary-inputs",report.complete_ordinary_input_count===input.reference_count&&report.complete_ordinary_input_bytes===input.reference_bytes);
  add("ten-findings-no-blockers",report.findings.length===10&&report.findings_count===10&&new Set(report.findings.map(f=>f.id)).size===10&&report.findings.every(f=>f.status==="PASS"&&f.statement.length>40)&&Array.isArray(report.blockers)&&report.blockers.length===0);
  add("source-and-audit-whole-read",report.whole_source_and_audit_read===true&&report.current_private_repair_body_inspected===true&&report.complete_public_types_and_callers_read===true);
  add("source-not-edited-by-reviewer",report.source_changed_during_review===false&&report.audit_changed_during_review===false);
  add("unchanged-imports-qualified",eq(report.dependencies.direct_imports,["P196.Foundations.LychrelDigitSums","P196.Drafts.ResearchMainExistenceAttempt.PrefixObstruction"])&&report.dependencies.source_imports_unchanged===true);
  add("native-pending-no-kernel-claim",report.native_acceptance===false&&report.lean_parse_verified===false&&report.kernel_verified===false&&report.axiom_output_observed===false&&report.observed_axioms===null);
  add("no-original196-resolution",report.original196_status==="UNDECIDED");
  add("all-execution-boundaries-zero",["lean_compiler_executions","native_processes","accepted_proof_replays","author_checker_executions","old_scalar_suites_executed","original_requests","original_log_reads","original_parser_invocations","archive_requests","opaque_body_reads","ref_mutations","workflow_mutations"].every(k=>report[k]===0));
  add("prior-participation-disclosed",report.reviewer_qualification.includes("downstream Task49/Task52")&&report.unchanged_private_proof_scope.includes("prior"));
  add("source-and-audit-print-authority",eq(report.source_axiom_commands,api.endpoints.map(e=>"#print axioms "+e))&&eq(report.audit_axiom_commands,report.source_axiom_commands));
  const failed=checks.filter(c=>!c.ok).length;
  return {schema:"p196-independent-source-report-contract-checks-v1",passed:checks.length-failed,failed,checks};
}
module.exports={checkReport};

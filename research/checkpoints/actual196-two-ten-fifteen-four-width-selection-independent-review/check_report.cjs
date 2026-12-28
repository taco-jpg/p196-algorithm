"use strict";
function checkReport(report,input,H,sourceResult,checkerText) {
 const checks=[];const check=(name,pass)=>checks.push({name,pass:pass===true});
 const canon=x=>x===null||typeof x!=="object"?JSON.stringify(x):Array.isArray(x)?"["+x.map(canon).join(",")+"]":"{"+Object.keys(x).sort().map(k=>JSON.stringify(k)+":"+canon(x[k])).join(",")+"}";
 const eq=(a,b)=>canon(a)===canon(b),pin=x=>({bytes:x.bytes,sha256:x.sha256,git_blob:x.git_blob}),C=input.constants,R=Object.fromEntries(input.references.map(r=>[r.role,r])),api=JSON.parse(R["API_BINDINGS.json"].content);
 check("strict_standard_schema",report.schema==="p196-independent-source-api-review-v1");
 check("source_api_native_pending",report.status==="SOURCE_API_PASS_NATIVE_PENDING"&&report.native_acceptance===false);
 check("actual_reviewed_source",report.reviewed_commit===C.core&&report.reviewed_tree===input.metadata.core.commit.tree.sha);
 check("actual_binding_and_author",report.source_binding_commit===C.binding&&report.author_final===C.author_final&&report.author_tree===input.metadata.final.commit.tree.sha);
 check("distinct_current_author",report.independent_review===true&&report.reviewer_agent==="/root/native117_retry"&&report.source_author_agent==="/root");
 check("exact_module",report.module===C.module);
 check("exact_endpoint_order",eq(report.endpoints,api.endpoints));
 check("selected_standard_representation",report.source_review_representation==="standard-endpoint-maps-trimmed"&&report.explicit_imported_types_representation==="exact-count");
 for(const role of ["source","audit"]){const expected=R[role==="source"?C.source_path:C.audit_path],entry=report[role];
  for(const key of [role+"_origin",role+"_origin_commit"])check("strict_commit_string:"+key,typeof report[key]==="string"&&report[key]===C.core);
  check("entry_current_commit:"+role,entry.commit===C.core);
  check("entry_complete_path:"+role,entry.path===api[role].path);
  check("entry_complete_pin:"+role,eq(pin(entry),pin(expected)));
 }
 check("exact_numeric_imported_two",Number.isInteger(report.explicit_imported_types)&&report.explicit_imported_types===2);
 check("exact_full_counts",report.full_type_count===2&&report.full_endpoint_count===2);
 check("complete_audit_matches_source",report.full_expanded_audit_matches_public_type_byte_for_byte===true);
 for(const key of ["full_public_types","full_expanded_types","raw_public_types","raw_expanded_types"]){
  check("complete_map_keys:"+key,eq(Object.keys(report[key]).sort(),[...api.endpoints].sort()));
  check("exact_full_map:"+key,eq(report[key],api[key])&&eq(report[key],sourceResult[key]));
 }
 check("all_argument_vectors",eq(report.argument_order,api.argument_order));
 check("all_argument_counts",eq(report.explicit_argument_counts,api.explicit_argument_counts));
 check("all_exact_audit_calls",eq(report.calls,api.calls));
 check("four_exact_imports",eq(report.imports,api.imports));
 check("exact_source_prints",eq(report.source_axiom_commands,api.endpoints));
 check("exact_audit_prints",eq(report.audit_axiom_commands,api.endpoints));
 for(const e of api.endpoints){
  check("full_raw_normalization:"+e,report.raw_public_types[e]===report.raw_expanded_types[e]&&report.raw_public_types[e].trim()===report.full_public_types[e]&&report.raw_expanded_types[e].trim()===report.full_expanded_types[e]);
  check("nine_caller_inventory:"+e,report.explicit_argument_counts[e]===9&&report.argument_order[e].length===9);
 }
 check("exact_raw_lengths",eq(report.complete_raw_type_bytes,[2098,225]));
 check("exact_trimmed_lengths",eq(report.complete_trimmed_type_bytes,[2092,219]));
 check("fresh_source_check_count",report.checks_passed===sourceResult.checks_passed&&report.checks_failed===0&&sourceResult.checks_failed===0);
 check("no_blockers",eq(report.blockers,[]));
 check("complete_checker_pin",eq(pin(report.source_checker),H(checkerText))&&report.source_checker.path==="check_source.cjs");
 check("complete_reference_accounting",report.reference_count===input.references.length&&report.reference_bytes===input.references.reduce((n,r)=>n+r.bytes,0));
 check("entire_parent_extension_accounted",report.complete_parent_raw_bytes===1956&&report.current_main_raw_bytes===2098&&report.type_extension_utf8_bytes===142);
 check("same_tuple_retention",report.retained_tuple_entries===40&&report.returned_tuple_entries===45);
 check("four_current_dependencies",eq(report.dependencies.map(d=>d.id),["c1","a0","a1b0","a1b1"]));
 for(const d of report.dependencies){const r=R["dep:"+d.id+":genuine"],s=R["dep:"+d.id+":source"],g=JSON.parse(r.content),consumed=sourceResult.consumed_dependencies[d.id];
  check("dependency_current_report:"+d.id,d.genuine_commit===r.commit&&d.genuine_path===r.path&&eq(d.genuine_pin,pin(r)));
  check("dependency_complete_consumed_type:"+d.id,d.raw===consumed.raw&&d.bytes===H(consumed.raw).bytes&&d.source_commit===g.reviewed_commit&&eq(d.source_pin,pin(s)));
  check("prior_counts_not_reexecuted:"+d.id,d.prior_source_checks===g.checks_passed&&d.checks_reexecuted===false&&d.current_native_acceptance===false);
 }
 check("twelve_substantive_findings",report.findings.length===12&&new Set(report.findings.map(f=>f.id)).size===12&&report.findings.every(f=>f.finding.length>150));
 check("limited_width_conclusion",report.scope_qualification.includes("Width eight remains conditional")&&report.scope_qualification.includes("no compiled proof"));
 check("historical_dependency_prose_qualified",report.historical_dependency_status_qualification.includes("Those bytes remain literal")&&report.historical_dependency_status_qualification.includes("not reexecuted"));
 check("author44_separate",report.author_checks_separately_attributed.source===44&&report.author_checks_separately_attributed.returned===44&&report.author_checks_separately_attributed.executed_by_this_review===false&&report.author_checks_separately_attributed.added_to_fresh_count===0);
 check("prior_dependency_review_disclosed",report.reviewer_participation.prior_whole_fifth_bound_review===true&&report.reviewer_participation.prior_whole_b30f_dependency_review===true&&report.reviewer_participation.prior_runtime_parser_receiver_participation===true);
 check("no_current_authorship_or_consultation",report.reviewer_participation.current_source_authored_by_reviewer===false&&report.reviewer_participation.current_mathematical_consultation===false);
 check("no_kernel_or_parse_claim",report.lean_compiler_invoked===false&&report.lean_parse_verified===false&&report.kernel_verified===false&&report.observed_axioms===null&&report.original196_status==="UNDECIDED");
 check("no_candidate_or_observer_change",report.candidate_source_corrections===0&&eq(report.reviewer_only_corrections,[]));
 for(const key of ["original_requests","parser_invocations","archive_requests","opaque_body_reads","native_processes","accepted_proof_replays","old_scalar_suite_replays","scalar_enumerations","author_checker_executions","ref_mutations","workflow_mutations"])check("zero_operation:"+key,report[key]===0);
 check("read_only_review_reproducer",report.reproduction.entry==="reproduce.mjs"&&report.reproduction.returned_adapter==="run_returned_review.cjs"&&report.reproduction.source_checker==="check_source.cjs"&&report.reproduction.report_checker==="check_report.cjs"&&report.reproduction.inputs==="INPUTS.json");
 const failed=checks.filter(x=>!x.pass);return{schema:"p196-native117-width-selection-report-contract-checks-v1",status:failed.length?"FAIL":"PASS",checks_passed:checks.length-failed.length,checks_failed:failed.length,checks,blockers:failed.map(x=>x.name)};
}
module.exports={checkReport};

"use strict";
function checkReport(report,input,H,sourceResult,checkerText) {
 const checks=[];const check=(name,pass)=>checks.push({name,pass:pass===true});
 const canon=x=>x===null||typeof x!=="object"?JSON.stringify(x):Array.isArray(x)?"["+x.map(canon).join(",")+"]":"{"+Object.keys(x).sort().map(k=>JSON.stringify(k)+":"+canon(x[k])).join(",")+"}";
 const eq=(a,b)=>canon(a)===canon(b),pin=x=>({bytes:x.bytes,sha256:x.sha256,git_blob:x.git_blob}),C=input.constants,refs=Object.fromEntries(input.references.map(r=>[r.role,r]));
 const api=JSON.parse(refs["API_BINDINGS.json"].content),source=refs["sources/TenThirteenTwelveEighteenFifthBound.lean.txt"],audit=refs["sources/ImportedAudit.lean.txt"];
 check("standard_source_schema",report.schema==="p196-independent-source-api-review-v1");
 check("source_only_status",report.status==="SOURCE_API_PASS_NATIVE_PENDING");
 check("current_source_snapshot",report.reviewed_commit===C.core&&report.reviewed_tree===input.metadata.core.commit.tree.sha);
 check("actual_author_final",report.author_final===C.author_final&&report.author_tree===input.metadata.final.commit.tree.sha);
 check("distinct_current_source_author",report.independent_review===true&&report.reviewer_agent==="/root/native117_retry"&&report.source_author_agent==="/root");
 check("exact_current_module_and_endpoints",report.module===C.module&&eq(report.endpoints,api.endpoints));
 for(const role of ["source","audit"]){const entry=report[role],expected=role==="source"?source:audit;
  for(const key of role==="source"?["source_origin","source_origin_commit"]:["audit_origin","audit_origin_commit"])check("strict_origin_string:"+key,typeof report[key]==="string"&&report[key]===C.core);
  check("entry_commit:"+role,entry.commit===C.core);
  check("entry_complete_path:"+role,entry.path===api[role].path);
  check("entry_complete_pin:"+role,eq(pin(entry),pin(expected)));
 }
 check("numeric_imported_three",Number.isInteger(report.explicit_imported_types)&&report.explicit_imported_types===3);
 check("complete_public_counts",report.full_type_count===3&&report.full_endpoint_count===3);
 check("whole_audit_equals_public",report.full_expanded_audit_matches_public_type_byte_for_byte===true);
 for(const key of ["full_public_types","full_expanded_types","raw_public_types","raw_expanded_types"]){
  check("exact_complete_map:"+key,eq(report[key],sourceResult[key])&&eq(report[key],api[key]));
  check("exact_endpoint_keys:"+key,eq(Object.keys(report[key]).sort(),[...api.endpoints].sort()));
 }
 check("argument_order_complete",eq(report.argument_order,api.argument_order));
 check("argument_counts_complete",eq(report.explicit_argument_counts,api.explicit_argument_counts));
 check("literal_audit_call_records",eq(report.calls,api.calls));
 check("source_imports_exact",eq(report.imports,api.imports));
 check("source_axiom_inventory",eq(report.source_axiom_commands,api.endpoints));
 check("audit_axiom_inventory",eq(report.audit_axiom_commands,api.endpoints));
 for(const e of api.endpoints){check("raw_full_type_normalization:"+e,report.raw_public_types[e]===report.raw_expanded_types[e]&&report.raw_public_types[e].trim()===report.full_public_types[e]&&report.raw_expanded_types[e].trim()===report.full_expanded_types[e]);check("caller_vector_count:"+e,report.argument_order[e].length===report.explicit_argument_counts[e]);}
 check("actual_fresh_source_checks",report.checks_passed===sourceResult.checks_passed&&report.checks_failed===0&&sourceResult.checks_failed===0);
 check("no_blockers",eq(report.blockers,[]));
 check("no_native_acceptance",report.native_acceptance===false&&report.original196_status==="UNDECIDED");
 check("full_reference_accounting",report.reference_count===input.references.length&&report.reference_bytes===input.references.reduce((n,r)=>n+r.bytes,0));
 check("source_checker_complete_pin",eq(pin(report.source_checker),H(checkerText)));
 check("twelve_findings",report.findings.length===12&&new Set(report.findings.map(f=>f.id)).size===12&&report.findings.every(f=>f.finding.length>120));
 check("source_claims_limited",report.scope_qualification.includes("No full-row obstruction")&&report.scope_qualification.includes("compiled proof"));
 check("literal_helper_reuse_separate",report.utility_reuse.literal_helpers===12&&report.utility_reuse.old_checks_executed===0&&report.utility_reuse.old_check_counts_added===0);
 check("author57_attributed_not_executed",report.author_checks_separately_attributed.source===57&&report.author_checks_separately_attributed.returned===57&&report.author_checks_separately_attributed.executed_by_this_review===false);
 check("prior_participation_disclosed",report.reviewer_participation.current_source_authored_by_reviewer===false&&report.reviewer_participation.current_scalar_consultation===false&&report.reviewer_participation.prior_b30f_whole_source_review===true);
 for(const key of ["original_requests","parser_invocations","archive_requests","opaque_body_reads","native_processes","accepted_proof_replays","old_scalar_suite_replays","scalar_enumerations","author_checker_executions","ref_mutations","workflow_mutations"])check("zero_operation:"+key,report[key]===0);
 check("pure_source_reproduction",report.reproduction.entry==="reproduce.mjs"&&report.reproduction.source_checker==="check_source.cjs"&&report.reproduction.report_checker==="check_report.cjs"&&report.reproduction.inputs==="INPUTS.json");
 const failed=checks.filter(c=>!c.pass);return{schema:"p196-native117-fifth-bound-report-contract-checks-v1",status:failed.length?"FAIL":"PASS",checks_passed:checks.length-failed.length,checks_failed:failed.length,checks,blockers:failed.map(c=>c.name)};
}
module.exports={checkReport};

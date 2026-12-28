"use strict";
function checkReport(report,texts,sourceResult,H,artifacts){
 const checks=[],ck=(name,pass)=>checks.push({name,pass:!!pass});
 const same=(a,b)=>JSON.stringify(a)===JSON.stringify(b),pin=(a,b)=>["bytes","sha256","git_blob"].every(k=>a[k]===b[k]);
 const api=JSON.parse(texts.api),origin="e5178b0bb24f28cd2aa0376d715c7c251f118151",prefix="research/checkpoints/serotine134-one-four-six-three-incoming";
 const endpoints=api.endpoints;
 ck("strict standard schema",report.schema==="p196-independent-source-api-review-v1");
 ck("strict pending-native status",report.status==="SOURCE_API_PASS_NATIVE_PENDING"&&report.native_acceptance===false&&report.checks_failed===0&&report.blockers.length===0);
 ck("exact reviewed snapshot",report.reviewed_commit===origin);
 ck("exact module and endpoint order",report.module===api.module&&same(report.endpoints,endpoints));
 ck("explicit map representation",report.source_review_representation==="standard-endpoint-maps-trimmed");
 ck("numeric imported3",Number.isInteger(report.explicit_imported_types)&&report.explicit_imported_types===3&&report.explicit_imported_types_representation==="exact-count");
 ck("exact public full counts",report.full_type_count===3&&report.full_endpoint_count===3);
 for(const role of ["source","audit"]){
  const path=prefix+"/sources/"+(role==="source"?"OneFourSixThreeIncoming.lean.txt":"ImportedAudit.lean.txt");
  ck(role+" origin string",typeof report[role+"_origin"]==="string"&&report[role+"_origin"]===origin);
  ck(role+" origin commit alias",report[role+"_origin_commit"]===origin&&report[role].commit===origin);
  ck(role+" actual path",report[role+"_origin_path"]===path&&report[role].path===path);
  ck(role+" complete pin",pin(H(texts[role]),report[role]));
 }
 for(const name of endpoints){
  for(const key of ["full_public_types","full_expanded_types","raw_public_types","raw_expanded_types"])ck("exact "+key+" "+name,report[key][name]===sourceResult[key][name]&&Object.keys(report[key]).length===3);
  ck("raw public pin "+name,pin(H(report.raw_public_types[name]),report.raw_public_type_pins[name]));
  ck("raw audit pin "+name,pin(H(report.raw_expanded_types[name]),report.raw_expanded_type_pins[name]));
  ck("explicit argument vector "+name,same(report.argument_order[name],sourceResult.argument_order[name]));
  ck("exact argument count "+name,report.explicit_argument_counts[name]===sourceResult.explicit_argument_counts[name]);
  ck("complete caller "+name,report.audit_callers[name]===name+" "+report.argument_order[name].join(" "));
 }
 ck("whole type equality",report.full_expanded_audit_matches_public_type_byte_for_byte===true&&endpoints.every(e=>report.raw_public_types[e]===report.raw_expanded_types[e]));
 ck("complete raw lengths",same(report.complete_raw_type_bytes,[1157,1230,4935]));
 ck("complete trimmed lengths",same(report.complete_trimmed_type_bytes,[1151,1224,4929]));
 ck("source check result",report.checks_passed===sourceResult.checks_passed&&report.checks_failed===sourceResult.checks_failed);
 ck("17 substantive findings",report.findings_count===17&&report.findings.length===17&&report.findings.every(f=>f.status==="SOURCE_REVIEW_PASS"&&f.evidence.length>60));
 ck("whole review scope",report.whole_source_and_audit_read===true&&report.private_theorem_bodies_read===true&&report.complete_public_proofs_read===true&&report.partial_source===false);
 ck("source unchanged",report.source_changed===false&&report.reviewer_source_correction_requested===false);
 ck("no native or axiom observation",report.lean_parse_verified===false&&report.kernel_verified===false&&report.axiom_output_observed===false&&report.observed_axioms===null);
 ck("author293 separately attributed",report.author_checks_attributed.total===293&&report.author_checks_attributed.executed_by_this_review===false&&report.author_checker_executions===0);
 ck("independent current authorship disclosure",report.reviewer_qualification.current_source_authorship===false&&report.reviewer_qualification.parent_source_authorship===false&&report.reviewer_qualification.current_mathematical_consultation===false);
 ck("math review complete pin",pin(H(artifacts["MATHEMATICAL_REVIEW.md"]),report.mathematical_review_pin));
 ck("qualification complete pin",pin(H(artifacts["REVIEWER_QUALIFICATION.json"]),report.reviewer_qualification_pin));
 ck("parent source remains native pending",report.dependencies.mathematical_parent.native_pending===true&&report.dependencies.native_pending===true);
 ck("literal15 and1014 extension",report.literal_helper_count===15&&report.parent_type_extension.insertion_bytes===1014&&report.parent_type_extension.exact_forward===true&&report.parent_type_extension.exact_inverse===true&&report.parent_type_extension.old_growing_alternatives_literal===true);
 for(const key of ["scalar_census_executions","old_arithmetic_suites","native_executions","accepted_replays","original_requests","original_log_reads","original_parser_invocations","archive_requests","opaque_body_reads","ref_mutations","workflow_mutations"])ck("zero "+key,report[key]===0);
 ck("current adapter format read",texts["strict-adapter"].includes('STANDARD = "p196-independent-source-api-review-v1"')&&texts["strict-adapter"].includes('entry["path"] == target[role + "_origin_path"]')&&texts["strict-adapter"].includes('type(reviewed["explicit_imported_types"]) is int'));
 return{schema:"p196-one-four-six-three-report-contract-checks-v1",checks_passed:checks.filter(x=>x.pass).length,checks_failed:checks.filter(x=>!x.pass).length,checks};
}
module.exports={check:checkReport};

const {H}=require("./hash_runtime.js");
function reportStable(x){return Array.isArray(x)?x.map(reportStable):x&&typeof x==="object"?Object.fromEntries(Object.keys(x).sort().map(k=>[k,reportStable(x[k])])):x;}
function checkReportContract(report,files){
 const api=JSON.parse(files["current/API_BINDINGS.json"]),contract=files["native/source_review_contract.py"],checks=[],eq=(a,b)=>JSON.stringify(reportStable(a))===JSON.stringify(reportStable(b)),check=(id,ok)=>checks.push({id,passed:!!ok});
 check("Literal native contract requires exact source status",contract.includes('reviewed["status"] == "SOURCE_API_PASS_NATIVE_PENDING"'));
 check("Current report exact native source status",report.status==="SOURCE_API_PASS_NATIVE_PENDING"&&report.checks_failed===0&&report.native_acceptance===false);
 check("Current report schema exact",report.schema==="p196-independent-source-api-review-v1");
 check("Current report module and endpoints exact",report.module===api.module&&eq(report.endpoints,api.endpoints));
 check("Reviewed snapshot and source aliases exact",report.reviewed_commit==="31142d47cb053264f0baf435107dcfe16ec932f3"&&report.source_origin_commit===report.reviewed_commit&&report.source.commit===report.reviewed_commit);
 check("Original printed audit aliases exact",report.audit_origin_commit==="c5de7bedfc04f42525c383222aef38fa60c7c1ad"&&report.audit.commit===report.audit_origin_commit);
 for(const role of ["source","audit"]){
  const body=files["current/sources/"+(role==="source"?"OneSixHighThirdIncomingBound.lean.txt":"ImportedAudit.lean.txt")],e=report[role];
  check("Current report whole "+role+" pin",eq(H(body),{bytes:e.bytes,sha256:e.sha256,git_blob:e.git_blob}));
 }
 check("Exact source-origin path",report.source.path==="research/checkpoints/actual196-one-six-high-third-binary-proof-repair/sources/OneSixHighThirdIncomingBound.lean.txt");
 check("Exact original audit path",report.audit.path==="research/checkpoints/actual196-one-six-high-third-axiom-print-adapter/sources/ImportedAudit.lean.txt");
 for(const key of ["full_public_types","full_expanded_types","raw_public_types","raw_expanded_types","argument_order","explicit_argument_counts"])check("Current report complete "+key,eq(report[key],api[key]));
 check("Exact count representation",typeof report.explicit_imported_types==="number"&&report.explicit_imported_types===2&&report.full_type_count===2&&report.full_endpoint_count===2);
 check("Trimmed map representation and complete equality",report.source_review_representation==="standard-endpoint-maps-trimmed"&&report.full_expanded_audit_matches_public_type_byte_for_byte===true);
 check("Current source review no blockers",Array.isArray(report.blockers)&&report.blockers.length===0);
 check("Source-only review boundary",report.source_only===true&&report.lean_parse_verified===false&&report.observed_axioms===null);
 check("Current116 source checks separately attributed",report.checks_passed===116&&report.author_checks_attribution.source_checks===47&&report.author_checks_attribution.original_math_checks===130&&report.author_checks_attribution.original_print_adapter_checks===66);
 check("Reviewer-only generic-status correction disclosed",report.reviewer_documentary_corrections?.[0]?.retired_report==="4fe14b37049fc735122e5cb729ba76cbac2a32b5");
 return checks;
}
module.exports={checkReportContract};

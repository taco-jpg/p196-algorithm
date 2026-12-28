
function checkReportContract(report,I,result,H){
 const checks=[],C=(name,pass)=>checks.push({name,pass:pass===true}),s=I.files.current_source,a=I.files.original_audit;
 const eq=(x,y)=>JSON.stringify(x)===JSON.stringify(y),eps=Object.keys(result.full_types.full_public_types);
 C("standard schema",report.schema==="p196-independent-source-api-review-v1");
 C("exact pending status",report.status==="SOURCE_API_PASS_NATIVE_PENDING");
 C("no native/parse acceptance",report.native_acceptance===false&&report.lean_parse_verified===false);
 C("actual reviewed snapshot",report.reviewed_commit===I.source_commit);
 C("actual author final",report.source_author_final===I.author_final);
 C("all source origin aliases are exact commit strings",["source_origin_commit","source_snapshot","source_origin"].filter(k=>k in report).every(k=>typeof report[k]==="string"&&report[k]===I.source_commit)&&report.source.commit===I.source_commit);
 C("all audit origin aliases are exact commit strings",["audit_origin_commit","audit_snapshot","audit_origin"].filter(k=>k in report).every(k=>typeof report[k]==="string"&&report[k]===I.audit_commit)&&report.audit.commit===I.audit_commit);
 for(const[role,f]of[["source",s],["audit",a]])C("nested complete "+role+" identity",report[role].path===f.path&&["bytes","sha256","git_blob"].every(k=>report[role][k]===f.hash[k])&&eq(H(f.content),f.hash));
 C("exact endpoint set",eq(report.endpoints,eps));
 for(const key of["full_public_types","full_expanded_types","raw_public_types","raw_expanded_types"])C("complete literal map "+key,eq(report[key],result.full_types[key]));
 C("literal expanded audit marker",report.full_expanded_audit_matches_public_type_byte_for_byte===true);
 C("numeric explicit imported types",typeof report.explicit_imported_types==="number"&&report.explicit_imported_types===eps.length);
 C("numeric full counts",report.full_type_count===eps.length&&report.full_endpoint_count===eps.length);
 C("exact argument order",eq(report.argument_order,result.argument_order));
 C("exact argument counts",eq(report.explicit_argument_counts,result.explicit_argument_counts));
 C("independent result binding",report.checks_passed===result.checks_passed&&report.checks_failed===result.checks_failed&&result.checks_failed===0);
 C("no unresolved blockers",eq(report.blockers,[]));
 C("all findings included",report.findings.length===report.findings_count&&report.findings_count===report.mathematical_findings_count);
 C("donor authorship disclosed",report.authorship_disclosure.includes("reviewer authored donor034e")&&report.reviewer_changed_source===false);
 C("separate author/native scope",report.author_checks_attribution.reported===45&&report.author_checks_attribution.executed_by_current_reviewer===0&&report.author_checks_attribution.scalar_census_replays===0);
 C("one actual correction recorded",report.compatibility_correction.exact_removed_bytes===13&&report.compatibility_correction.corrected_source===I.source_commit);
 C("original196 unresolved",report.original196_status==="UNDECIDED");
 return {schema:"p196-independent-report-contract-checks-v1",checks,checks_passed:checks.filter(c=>c.pass).length,checks_failed:checks.filter(c=>!c.pass).length};
}

if(typeof module!=="undefined")module.exports={checkReportContract};

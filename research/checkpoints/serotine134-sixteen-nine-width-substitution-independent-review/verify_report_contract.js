function verifySourceReport(report,I,H,P){
const checks=[],check=(name,pass)=>checks.push({name,pass:!!pass}),schema="p196-independent-source-api-review-v1",pub=P.declarations(I.inputs.repair_source.content).filter(x=>!x.private),ex=P.auditExamples(I.inputs.repair_audit.content);
check("schema/status",report.schema===schema&&report.status==="SOURCE_API_PASS_NATIVE_PENDING");
check("actual reviewed pair",report.reviewed_commit===I.identity.pair);
check("actual module/full1 endpoint",report.module==="P196.Actual196NongrowthAdjacency.SixteenNineSmallFivePredecessorProfile"&&report.endpoints.length===1&&report.endpoints[0]===report.module+"."+pub[0].name);
check("zero current blockers/failures",report.blockers.length===0&&report.checks_failed===0);
check("native pending",report.native_acceptance===false);
check("full expanded equality flag",report.full_expanded_audit_matches_public_type_byte_for_byte===true);
for(const role of ["source","audit"]){const a=report[role],b=I.inputs["repair_"+role],pin=H(b.content);check(role+" current origin",a.commit===I.identity.pair&&a.path===b.path);check(role+" actual bytes/SHA",a.bytes===pin.bytes&&a.sha256===pin.sha256);check(role+" both Git aliases",a.git_blob===pin.git_blob&&a.git_blob_sha1===pin.git_blob);}
const f=report.endpoints[0];
check("exact complete public map",Object.keys(report.full_public_types).length===1&&report.full_public_types[f]===pub[0].raw_type.trim());
check("exact complete audit map",Object.keys(report.full_expanded_types).length===1&&report.full_expanded_types[f]===ex[0].raw_type.trim());
check("full type equality",report.full_public_types[f]===report.full_expanded_types[f]);
check("full11 caller order",report.explicit_argument_counts[f]===11&&JSON.stringify(report.argument_order[f])===JSON.stringify(P.explicitArguments(pub[0].raw_type)));
check("all current executed checks pass",report.checks.length===116&&report.checks.every(x=>x.pass));
check("reviewer/source-author distinction disclosed",report.reviewer!==report.source_author&&!!report.prior_participation.repair_discussion);
check("no operation escalation",Object.values(report.operations).every(x=>x===0));
return {schema:"p196-static-source-report-contract-v1",checks_passed:checks.filter(x=>x.pass).length,checks_failed:checks.filter(x=>!x.pass).length,checks,production_validator_invoked:false};
}

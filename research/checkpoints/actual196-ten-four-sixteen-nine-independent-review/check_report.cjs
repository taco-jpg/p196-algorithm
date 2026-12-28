"use strict";
function verifyReport(r,a,s){
const checks=[],ck=(name,ok)=>checks.push({name,pass:!!ok});
const canon=x=>Array.isArray(x)?x.map(canon):x&&typeof x==="object"?Object.fromEntries(Object.keys(x).sort().map(k=>[k,canon(x[k])])):x;
const eq=(x,y)=>JSON.stringify(canon(x))===JSON.stringify(canon(y));
ck("standard schema/status",r.schema==="p196-independent-source-api-review-v1"&&r.status==="SOURCE_API_PASS_NATIVE_PENDING");
ck("exact source snapshot/module",r.reviewed_commit===a.reviewed_commit&&r.module===a.module);
ck("exact endpoint order",eq(r.endpoints,s.endpoints));
for(const role of ["source","audit"]){for(const k of [role+"_origin",role+"_origin_commit"])ck("commit-string alias:"+k,typeof r[k]==="string"&&r[k]===a.reviewed_commit);for(const k of ["commit","path","bytes","sha256","git_blob"])ck("origin:"+role+":"+k,r[role][k]===a[role][k]);if(r[role].git_blob_sha1!==undefined)ck("extra Git alias:"+role,r[role].git_blob_sha1===a[role].git_blob);}
for(const [k,v]of Object.entries(s.maps))ck("full type map:"+k,eq(r[k],v));
ck("exact full imported types",r.full_expanded_audit_matches_public_type_byte_for_byte===true&&eq(r.full_public_types,r.full_expanded_types));
for(const k of ["full_endpoint_count","full_type_count","explicit_imported_types"])ck("numeric count:"+k,Number.isInteger(r[k])&&r[k]===s.endpoints.length);
ck("caller vectors",eq(r.argument_order,a.argument_order));ck("caller counts",eq(r.explicit_argument_counts,a.explicit_argument_counts));
ck("actual current checks",s.status==="PASS"&&s.checks_failed===0&&r.checks_passed===s.checks_passed&&r.checks_failed===0);
ck("empty blockers/corrections",eq(r.blockers,[])&&eq(r.candidate_source_corrections,[]));
ck("distinct reviewer",r.independent_review===true&&r.reviewer_agent==="/root"&&r.source_author_agent==="/root/v1_minimal_review");
ck("complete inputs",r.whole_input_reference_count===s.reference_count&&r.whole_input_reference_bytes===s.reference_bytes);
ck("twelve findings",r.findings.length===12&&r.findings.every(f=>f.finding));
ck("native boundary",r.native_acceptance===false&&r.lean_compiler_invoked===false&&r.kernel_verified===false&&r.observed_axioms===null&&r.p196_resolved===false);
for(const [k,v]of Object.entries(r.operations))ck("zero:"+k,v===0);
return {schema:"p196-root95-ten-four-sixteen-nine-report-checks-v1",status:checks.every(x=>x.pass)?"PASS":"FAIL",checks_passed:checks.filter(x=>x.pass).length,checks_failed:checks.filter(x=>!x.pass).length,checks};
}
module.exports={verifyReport};

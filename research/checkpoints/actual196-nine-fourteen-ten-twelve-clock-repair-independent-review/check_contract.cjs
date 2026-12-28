"use strict";
function run(report,input,extract,H){
 const C=[];const ck=(name,ok)=>C.push({name,pass:!!ok});const R=Object.fromEntries(input.records.map(r=>[r.id,r]));
 const x=extract(R.source.content,R.originalAudit.content,report.module),same=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
 ck("standard schema",report.schema==="p196-independent-source-api-review-v1");ck("exact pending status",report.status==="SOURCE_API_PASS_NATIVE_PENDING");
 ck("zero source failures",report.checks_failed===0);ck("native false",report.native_acceptance===false);ck("blockers empty",same(report.blockers,[]));
 ck("actual reviewed snapshot",report.reviewed_commit===input.source_core);ck("exact module",report.module==="P196.Actual196NongrowthAdjacency.NineFourteenTenTwelveReturnFrontier");
 ck("explicit trimmed-map representation",report.source_review_representation==="standard-endpoint-maps-trimmed");
 for(const role of ["source","audit"]){
  const r=role==="source"?R.source:R.originalAudit,e=report[role];
  const aliases=role==="source"?["source_origin_commit","source_snapshot","source_origin"]:["audit_origin_commit","audit_snapshot","audit_origin"];
  const values=aliases.filter(k=>k in report).map(k=>report[k]);if("commit" in e)values.push(e.commit);
  ck(role+" exact string origin aliases",values.length>0&&values.every(v=>typeof v==="string"&&v===r.ref));
  ck(role+" exact path",e.path===r.path);ck(role+" exact bytes",e.bytes===r.hash.bytes);ck(role+" exact SHA256",e.sha256===r.hash.sha256);
  const blobs=["git_blob","git_blob_sha1"].filter(k=>k in e).map(k=>e[k]);
  ck(role+" exact Git aliases",blobs.length>0&&blobs.every(v=>v===r.hash.git_blob));
 }
 ck("endpoints exact",same(report.endpoints,x.endpoints));
 for(const key of ["full_public_types","full_expanded_types","raw_public_types","raw_expanded_types","argument_order","explicit_argument_counts"])ck("complete current "+key,same(report[key],x[key]));
 ck("complete source/imported equality",same(x.full_public_types,x.full_expanded_types)&&report.full_expanded_audit_matches_public_type_byte_for_byte===true);
 ck("numeric imported2",Number.isInteger(report.explicit_imported_types)&&report.explicit_imported_types===2);
 for(const key of ["full_type_count","full_endpoint_count"])ck(key,Number.isInteger(report[key])&&report[key]===2);
 ck("complete caller records",same(report.audit_callers,x.calls));
 ck("raw byte pins",same(report.complete_raw_type_bytes,x.endpoints.map(n=>H(x.raw_public_types[n]).bytes)));
 ck("trimmed byte pins",same(report.complete_trimmed_type_bytes,x.endpoints.map(n=>H(x.full_public_types[n]).bytes)));
 ck("author actual final",report.author_packet_final===input.author_final);
 ck("prior distinct genuine exact",report.baseline_genuine.commit===R.priorReview.ref&&report.baseline_genuine.git_blob===R.priorReview.hash.git_blob&&report.baseline_genuine.reexecuted===false&&report.baseline_genuine.new_check_credit===0);
 ck("new reviewer author distinction",report.reviewer==="v1_minimal_review"&&report.source_author==="Root95");
 ck("all findings included",report.findings_count===report.findings.length&&report.findings_count===12);
 ck("complete ordinary input count",report.whole_ordinary_reference_count===input.records.length);
 ck("complete ordinary input bytes",report.whole_ordinary_reference_bytes===input.records.reduce((n,r)=>n+r.hash.bytes,0));
 ck("new source checks separate from author",report.checks_passed===154&&report.author_checks_attributed.passed===52&&report.author_checker_executions===0);
 ck("source correction false",report.source_changed_during_review===false&&report.reviewer_source_correction_requested===false);
 ck("observer correction disclosed",report.reviewer_corrections.length===1&&report.reviewer_corrections[0].candidate_changed===false);
 ck("all prohibited executions zero",["lean_compiler_executions","native_processes","accepted_proof_replays","author_checker_executions","retained_scalar_census_executions","new_graph_census","original_requests","original_log_reads","parser_invocations","archive_requests","opaque_body_reads","ref_mutations","workflow_mutations"].every(k=>report[k]===0));
 ck("P196 unresolved",report.original196_status==="UNDECIDED");ck("no compiler or axiom claim",report.lean_parse_verified===false&&report.observed_axioms===null);
 ck("literal current strict adapter retained",R.contractHelper.content.includes('STANDARD = "p196-independent-source-api-review-v1"')&&R.contractHelper.content.includes('"standard-endpoint-maps-trimmed"'));
 return {schema:"p196-clock-repair-current-report-contract-v1",passed:C.filter(c=>c.pass).length,failed:C.filter(c=>!c.pass).length,checks:C,literal_python_adapter_executed:false};
}
module.exports={run};

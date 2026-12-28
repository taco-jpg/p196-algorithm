"use strict";
module.exports = function(R,I,S,H){
 const checks=[],c=(name,pass)=>checks.push({name,pass:!!pass}),refs=new Map(I.refs.map(x=>[x.role,x])),eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b),C=I.config;
 const source=refs.get("core:sources/TenThirteenSixteenReturnFrontier.lean.txt"),audit=refs.get("core:sources/ImportedAudit.lean.txt");
 const pubs=[...source.text.matchAll(/^theorem ([A-Za-z0-9_]+)\b/gm)],ex=[...audit.text.matchAll(/^example\b/gm)],eps=pubs.map(x=>C.module+"."+x[1]);
 const raw={},expanded={};for(let i=0;i<eps.length;i++){let start=pubs[i].index+pubs[i][0].length;raw[eps[i]]=source.text.slice(start,source.text.indexOf(":=",start));start=ex[i].index+ex[i][0].length;expanded[eps[i]]=audit.text.slice(start,audit.text.indexOf(":=",start));}
 c("actual adapter standard schema literal",refs.get("strict_source_review_adapter").text.includes('STANDARD = "p196-independent-source-api-review-v1"'));
 c("standard current genuine schema/status",R.schema==="p196-independent-source-api-review-v1"&&R.status==="SOURCE_API_PASS_NATIVE_PENDING");
 c("actual reviewed source and module",R.reviewed_commit===C.source&&R.source_commit===C.source&&R.module===C.module);
 c("exact endpoint order",eq(R.endpoints,eps));c("current source passes",S.checks_passed===279&&S.checks_failed===0&&R.checks_passed===S.checks_passed&&R.checks_failed===0);
 c("no blocker or candidate edit",eq(R.blockers,[])&&eq(R.candidate_source_corrections,[]));
 c("distinct author and reviewer",R.reviewer==="Native117"&&R.source_author==="V1 / serotine425"&&R.independent_review===true);
 for(const [role,r]of [["source",source],["audit",audit]]){
  for(const key of role==="source"?["source_origin_commit","source_origin"]:["audit_origin_commit","audit_origin"])c("strict string alias "+key,R[key]===C.source&&typeof R[key]==="string");
  c(role+" exact entry commit/path",R[role].commit===C.source&&R[role].path===r.path);
  for(const key of ["bytes","sha256","git_blob"])c(role+" exact "+key,R[role][key]===r[key]);
  c(role+" plain path alias",R[role+"_path"]===r.path&&R[role+"_origin_path"]===r.path);
 }
 c("trimmed endpoint-map representation",R.source_review_representation==="standard-endpoint-maps-trimmed");
 c("numeric imported2 representation",R.explicit_imported_types_representation==="exact-count"&&typeof R.explicit_imported_types==="number"&&R.explicit_imported_types===2);
 c("exact two full counts",R.full_type_count===2&&R.full_endpoint_count===2);
 for(const n of eps){
  c("complete raw public type "+n,R.raw_public_types[n]===raw[n]);c("complete raw imported type "+n,R.raw_expanded_types[n]===expanded[n]);
  c("complete trimmed public type "+n,R.full_public_types[n]===raw[n].trim());c("complete trimmed imported type "+n,R.full_expanded_types[n]===expanded[n].trim());
  c("full raw equality "+n,raw[n]===expanded[n]);c("exact caller vector "+n,eq(R.argument_order[n],["k","W","d","hcanon","hW","h0","h1","h2"]));
  c("numeric eight caller count "+n,R.explicit_argument_counts[n]===8);
  c("complete raw source pin "+n,eq(R.raw_public_type_pins[n],H(raw[n])));c("complete raw audit pin "+n,eq(R.raw_expanded_type_pins[n],H(expanded[n])));
 }
 for(const key of ["full_public_types","full_expanded_types","raw_public_types","raw_expanded_types","argument_order","explicit_argument_counts"])c("only two exact endpoint-map keys "+key,eq(Object.keys(R[key]),eps));
 c("full source/audit type equality flag",R.full_expanded_audit_matches_public_type_byte_for_byte===true);
 const prints=eps.map(n=>"#print axioms "+n);
 c("complete source axiom commands",eq(R.source_axiom_commands,prints));c("complete audit axiom commands",eq(R.audit_axiom_commands,prints));
 c("all17 substantive findings retained",R.findings.length===17&&new Set(R.findings.map(x=>x.id)).size===17&&R.findings.every(x=>x.conclusion&&x.evidence.length));
 c("reviewer corrections preserved",R.reviewer_only_corrections.initial_passed===276&&R.reviewer_only_corrections.initial_failed===3&&R.reviewer_only_corrections.current_failed===0);
 c("author checks not counted as independent",R.author_checks_separately_attributed.total===154&&R.author_checks_separately_attributed.replayed_by_reviewer===false&&R.author_checker_executions===0);
 c("complete reference count and bytes",R.whole_input_reference_count===I.refs.length&&R.whole_input_reference_bytes===I.refs.reduce((n,x)=>n+x.bytes,0));
 c("nine actual-origin reads",R.direct_actual_origin_whole_reads===9);
 for(const [k,v]of Object.entries(R.operations))c("zero unauthorized or prior-suite operation "+k,v===0);
 for(const key of ["native_acceptance","lean_compiler_invoked","lean_parse_verified","kernel_verified","p196_resolved"])c("source-only boundary "+key,R[key]===false);
 c("no invented observed axioms",R.observed_axioms===null);
 c("same actual lower-bound dependency",R.dependency_boundary.source_origin==="52b3f378f8e5dbf507dbbb3ea7f7a0ece4ad601f"&&R.dependency_boundary.native_acceptance===false&&R.dependency_boundary.task40_imported===false);
 c("recovery has no invented pre-reset result",R.recovery.shared_runtime_reset===true&&R.recovery.pre_reset_checker_result===null);
 return {schema:"p196-ten-thirteen-sixteen-report-contract-checks-v1",checks_passed:checks.filter(x=>x.pass).length,checks_failed:checks.filter(x=>!x.pass).length,checks};
};

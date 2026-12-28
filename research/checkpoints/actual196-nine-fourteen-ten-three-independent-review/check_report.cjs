"use strict";
function run(report,I,current,H){
 const checks=[];const ck=(n,v)=>checks.push({name:n,pass:!!v});const eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
 const x=current.api,refs=Object.fromEntries(I.references.map(r=>[r.id,r]));
 ck("standard schema",report.schema==="p196-independent-source-api-review-v1");
 ck("strict pending status",report.status==="SOURCE_API_PASS_NATIVE_PENDING");
 ck("no blockers or current failures",report.checks_failed===0&&eq(report.blockers,[])&&current.failed===0);
 ck("current exact snapshot",report.reviewed_commit===I.source_commit);
 ck("whole module identity",report.module===x.endpoints[0].slice(0,x.endpoints[0].lastIndexOf("."))&&eq(report.endpoints,x.endpoints));
 for(const role of ["source","audit"]){const r=refs[role],e=report[role];
  for(const alias of [role+"_origin_commit",role+"_snapshot",role+"_origin"]){if(alias in report)ck("SHA-string origin "+alias,typeof report[alias]==="string"&&report[alias]===r.ref);}
  ck("nested exact origin "+role,e.commit===r.ref);ck("nested full path "+role,e.path===r.path);
  for(const k of ["bytes","sha256","git_blob"])ck("whole file "+role+" "+k,e[k]===r.hash[k]);
 }
 ck("selected representation",report.source_review_representation==="standard-endpoint-maps-trimmed");
 for(const key of ["full_public_types","full_expanded_types","raw_public_types","raw_expanded_types","argument_order","explicit_argument_counts"]){ck("all aliases "+key,eq(report[key],x[key]));}
 for(const key of ["explicit_imported_types","full_type_count","full_endpoint_count"])ck("numeric exact count "+key,Number.isInteger(report[key])&&report[key]===2);
 ck("byte-exact audit flag",report.full_expanded_audit_matches_public_type_byte_for_byte===true);
 for(const name of x.endpoints){ck("raw source pin "+name,eq(report.raw_public_type_pins[name],H(x.raw_public_types[name])));ck("raw audit pin "+name,eq(report.raw_expanded_type_pins[name],H(x.raw_expanded_types[name])));}
 ck("raw byte lengths",eq(report.complete_raw_type_bytes,[1023,4010]));
 ck("trimmed byte lengths",eq(report.complete_trimmed_type_bytes,[1017,4004]));
 ck("exact check count",report.checks_passed===current.passed);
 ck("all substantive findings",report.findings_count===18&&report.findings.length===18&&report.findings.every(f=>f.status==="SOURCE_REVIEW_PASS"));
 ck("complete body scope",report.declaration_count===47&&report.private_declaration_count===45&&report.public_declaration_count===2&&report.literal_helper_bindings.length===37);
 ck("independent current authorship",report.reviewer_identity==="/root/v1_minimal_review"&&report.source_author==="R134 /root/verification_access"&&report.reviewer_qualification.current_source_authored_by_reviewer===false);
 ck("author counts separately attributed",report.author_checks_attributed.source===340&&report.author_checks_attributed.binding===27&&report.author_checks_attributed.author_checker_executions_here===0);
 ck("complete ordinary inputs",report.whole_ordinary_reference_count===I.references.length&&report.whole_ordinary_reference_bytes===I.references.reduce((n,r)=>n+r.hash.bytes,0));
 ck("exact author final",report.author_packet_final===I.author_final);
 ck("complete current source read",report.whole_source_and_audit_read&&report.private_theorem_bodies_read&&report.complete_public_proofs_read);
 ck("remaining both branches",report.residual_obligations.length===2);
 for(const key of ["native_acceptance","lean_parse_verified","kernel_verified","axiom_output_observed","source_changed"])ck("not asserted "+key,report[key]===false);
 ck("unknown actual axiom output",report.observed_axioms===null);
 ck("P196 remains unresolved",report.original196_status==="UNRESOLVED");
 for(const [key,value]of Object.entries(I.execution_boundary))ck("zero execution boundary "+key,value===0&&report[key]===0);
 return {schema:"p196-nine-fourteen-ten-three-independent-report-checks-v1",passed:checks.filter(x=>x.pass).length,failed:checks.filter(x=>!x.pass).length,checks,failures:checks.filter(x=>!x.pass)};
}
module.exports={run};

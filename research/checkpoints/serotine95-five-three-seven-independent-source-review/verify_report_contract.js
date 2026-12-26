function verifyFiveThreeSevenReport(report,i,result,H){
 const out=[],add=(name,pass)=>out.push({name,pass:!!pass});
 const stable=x=>JSON.stringify(x&&typeof x==="object"?(Array.isArray(x)?x.map(y=>JSON.parse(stable(y))):Object.fromEntries(Object.keys(x).sort().map(k=>[k,JSON.parse(stable(x[k]))]))):x);
 const same=(a,b)=>stable(a)===stable(b),api=JSON.parse(i.docs["API_BINDINGS.json"].content);
 add("standard source schema",report.schema==="p196-independent-source-api-review-v1");
 add("standard source-pass/native-pending status",report.status==="SOURCE_API_PASS_NATIVE_PENDING");
 add("exact paired reviewed commit",report.reviewed_commit===i.config.pair);
 add("exact module and ordered full3",report.module===api.module&&same(report.endpoints,api.endpoints)&&report.endpoints.length===3);
 for(const role of ["source","audit"]){
  const r=report[role],p=H(i[role].content);
  add(role+" paired origin",r.commit===i.config.pair&&r.path===i[role].path);
  add(role+" complete bytes/SHA/Git aliases",r.bytes===p.bytes&&r.sha256===p.sha256&&r.git_blob===p.git_blob&&r.git_blob_sha1===p.git_blob);
 }
 for(const key of ["full_public_types","full_expanded_types","raw_public_types","raw_expanded_types"])add("complete "+key,same(report[key],result[key]));
 add("exact full-type equality flags",report.full_expanded_audit_matches_public_type_byte_for_byte===true&&report.raw_public_and_audit_byte_identical===true);
 add("raw/trimmed maps actually equal",same(result.raw_public_types,result.raw_expanded_types)&&same(result.full_public_types,result.full_expanded_types));
 add("explicit counts and literal argument order",same(report.explicit_argument_counts,result.explicit_argument_counts)&&same(report.argument_order,result.argument_order));
 add("exact all raw and trimmed type pins",same(report.public_type_pins,result.type_pins)&&same(report.trimmed_public_type_pins,result.trimmed_type_pins));
 add("executed check counts",report.checks_passed===result.checks_passed&&report.checks_failed===result.checks_failed&&result.checks_failed===0);
 add("manual findings kept separate",report.mathematical_findings_count===19);
 add("no outstanding source blocker/correction",report.blockers.length===0&&report.source_corrections_requested.length===0);
 add("explicit current native pending",report.native_acceptance===false&&report.observed_native_axioms===null);
 add("exact permitted expected axioms",same(report.expected_allowed_axioms,["propext","Classical.choice","Quot.sound"]));
 add("complete source/audit reads",report.source_read_completely===true&&report.audit_read_completely===true);
 add("exact current direct import",same(report.direct_imports,["P196.Foundations.LychrelDigitSums"]));
 add("genuine reviewer and disclosure",report.reviewer!==report.source_author&&report.independence_disclosure===i.reviewer_independence.disclosure);
 add("exact 12 donors/two adaptations/six frames",report.exact_private_donor_count===12&&report.scalar_adaptations===2&&report.complete_scalar_adaptation_frames===6);
 add("candidate docs/final identity",report.candidate_documentation.commit===i.config.docs&&report.candidate_documentation.final===i.config.final&&report.candidate_documentation.source_audit_unchanged===true);
 add("no scalar/accepted/native/original/binary/intake/ref execution",["scalar_census_invocations","accepted_proof_reexecutions","original_endpoint_actions","binary_reads","native_actions","validator_or_intake_actions","ref_mutations"].every(k=>report[k]===0));
 add("historical author diagnostic not reviewer credit",report.author_diagnostic.reviewer_reexecutions===0&&report.author_diagnostic.not_native_proof===true);
 return {schema:"p196-five-three-seven-report-contract-checks-v1",checks_passed:out.filter(x=>x.pass).length,checks_failed:out.filter(x=>!x.pass).length,checks:out};
}

function checkOneFiveSixReport(r,i,check,H,P){
 const out=[],add=(name,pass)=>out.push({name,pass:!!pass}),same=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
 const api=JSON.parse(i.author_files["API_BINDINGS.json"].content),ep=api.endpoints[0].theorem,raw=P(i.source.content).find(x=>!x.private).raw_type;
 add("standard source schema",r.schema==="p196-independent-source-api-review-v1");
 add("standard source pass native pending",r.status==="SOURCE_API_PASS_NATIVE_PENDING");
 add("exact paired reviewed commit",r.reviewed_commit===i.config.pair);
 add("exact module",r.module===i.config.module);
 add("ordered full1 endpoint",same(r.endpoints,[ep])&&r.full_type_count===1);
 for(const role of ["source","audit"]){
  const x=r[role],y=i[role],h=H(y.content);
  add(role+" actual origin",x.commit===y.commit&&x.path===y.path);
  add(role+" actual bytes",x.bytes===h.bytes);
  add(role+" actual SHA",x.sha256===h.sha256);
  add(role+" both actual Git aliases",x.git_blob===h.git_blob&&x.git_blob_sha1===h.git_blob);
 }
 add("both complete trimmed maps",same(r.full_public_types,{[ep]:raw.trim()})&&same(r.full_expanded_types,{[ep]:raw.trim()}));
 add("both complete raw maps",same(r.raw_public_types,{[ep]:raw})&&same(r.raw_expanded_types,{[ep]:raw}));
 add("required expanded equality flag",r.full_expanded_audit_matches_public_type_byte_for_byte===true);
 add("required raw equality flag",r.raw_public_and_audit_byte_identical===true);
 add("full13 argument count",same(r.explicit_argument_counts,{[ep]:13}));
 add("full13 ordered actual callers",same(r.argument_order,{[ep]:api.endpoints[0].argument_order}));
 add("raw1117 and trimmed1111",r.raw_type_bytes[ep]===H(raw).bytes&&r.trimmed_type_bytes[ep]===H(raw.trim()).bytes&&r.raw_type_bytes[ep]===1117&&r.trimmed_type_bytes[ep]===1111);
 add("direct imports exact",same(r.direct_imports,api.imports)&&same(r.imports,api.imports));
 add("current312 actual checks",r.checks_passed===check.checks_passed&&r.checks_passed===312);
 add("zero executed failures",r.checks_failed===check.checks_failed&&r.checks_failed===0);
 add("empty concrete blockers",Array.isArray(r.blockers)&&r.blockers.length===0);
 add("no source correction requested",Array.isArray(r.source_corrections_requested)&&r.source_corrections_requested.length===0);
 add("twenty separate manual findings",r.mathematical_findings_count===20);
 add("native acceptance remains false",r.native_acceptance===false);
 add("Lean parse not claimed",r.lean_parse_verified===false);
 add("observed current native axioms remain null",r.observed_native_axioms===null);
 add("expected standard axiom set",same(r.expected_allowed_axioms.slice().sort(),["Classical.choice","Quot.sound","propext"]));
 add("complete source and audit read",r.source_read_completely===true&&r.audit_read_completely===true);
 add("source and audit unchanged",r.whole_source_audit_unchanged===true&&r.candidate_documentation.source_audit_unchanged===true);
 add("actual author documentation pins",r.candidate_documentation.commit===i.config.docs&&r.candidate_documentation.final===i.config.final);
 add("twenty-two complete author documents",r.candidate_documentation.complete_author_files_read===22&&same(r.candidate_documentation.actual_source_document_receipt_additions,[2,21,1]));
 add("accepted donor origin exact",r.accepted_donor_source.commit===i.accepted_donor.commit&&r.accepted_donor_source.git_blob===i.accepted_donor.pin.git_blob&&r.accepted_private_donor_count===8);
 add("actual saved donor acceptance exact",r.accepted_donor_saved_result.commit===i.accepted_receipt.commit&&r.accepted_donor_saved_result.git_blob===i.accepted_receipt.pin.git_blob);
 add("actual Foundation digest exact",r.foundation_source.git_blob===i.foundation.pin.git_blob&&r.foundation_source.sha256===i.foundation.pin.sha256);
 add("actual reviewer and author distinct",r.reviewer===i.review_context.reviewer&&r.source_author===i.review_context.source_author&&r.reviewer!==r.source_author);
 add("shared contributions disclosed",r.independence_disclosure.includes("Root supplied")&&r.independence_disclosure.includes("one-underscore")&&r.independence_disclosure.includes("Independent discovery is not claimed"));
 add("reviewer failures preserved",r.reviewer_corrections.initial_static_result.checks_failed===2&&r.reviewer_corrections.current_static_result.checks_failed===0&&r.reviewer_corrections.candidate_edited===false);
 add("no scalar census",r.no_scalar_census===true&&r.scalar_census_invocations===0);
 add("no prohibited execution",["native_actions","original_endpoint_actions","binary_reads","archive_validator_actions","intake_actions","ref_mutations","accepted_proof_reexecutions"].every(x=>r[x]===0));
 add("open global problem preserved",r.original196_status==="UNDECIDED");
 return {schema:"p196-independent-source-review-report-contract-v1",checks_passed:out.filter(x=>x.pass).length,checks_failed:out.filter(x=>!x.pass).length,checks:out};
}

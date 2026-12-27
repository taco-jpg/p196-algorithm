function checkCompositionSourceReport(r,i,o,f,H,U){
 const checks=[],C=(name,pass)=>checks.push({name,pass:!!pass}),same=U.same,ep=i.config.endpoint;
 C("native-compatible review schema",r.schema==="p196-independent-source-api-review-v1");
 C("source/API pass with native pending",r.status==="SOURCE_API_PASS_NATIVE_PENDING");
 C("exact paired source and documentary identities",r.reviewed_commit===i.config.pair&&r.reviewed_author_documents===i.config.docs&&r.reviewed_author_final===i.config.author_final);
 C("exact module and full1 endpoint",r.module===i.config.module&&same(r.endpoints,[ep])&&r.explicit_imported_types===1);
 for(const role of["source","audit"]){const h=H(i[role].content),v=r[role];C(role+" origin and path",v.commit===i.config.pair&&v.path===i[role].path);C(role+" whole bytes and SHA256",v.bytes===h.bytes&&v.sha256===h.sha256);C(role+" both exact Git aliases",v.git_blob===h.git_blob&&v.git_blob_sha1===h.git_blob);}
 for(const n of["full_public_types","full_expanded_types","raw_public_types","raw_expanded_types"])C("complete "+n,same(r[n],o[n]));
 C("literal expanded equality flags",r.full_expanded_audit_matches_public_type_byte_for_byte===true&&r.raw_public_and_audit_byte_identical===true);
 C("complete exact caller count and order",r.explicit_argument_counts[ep]===i.config.expected_arguments.length&&same(r.argument_order[ep],i.config.expected_arguments));
 C("actual direct imports and alias",same(r.direct_imports,i.config.expected_imports)&&same(r.imports,i.config.expected_imports));
 C("source and audit fully read",r.source_read_completely===true&&r.audit_read_completely===true);
 C("current executed check records exact",r.checks_passed===o.checks_passed&&r.checks_failed===0&&same(r.checks,o.checks));
 C("no source correction or blocker",r.blockers.length===0&&r.source_corrections_requested.length===0);
 C("native and parse validation remain pending",r.native_acceptance===false&&r.lean_parse_verified===false&&r.observed_native_axioms===null);
 C("standard expected axiom set",same([...r.expected_allowed_axioms].sort(),["Classical.choice","Quot.sound","propext"]));
 C("source author and genuine reviewer distinct",r.source_author===i.config.source_author&&r.reviewer===i.config.reviewer&&r.source_author!==r.reviewer);
 C("shared preliminary direction disclosed",r.independence_disclosure.includes("Root")&&r.independence_disclosure.includes("R134")&&r.independence_disclosure.includes("not a claim"));
 C("mathematical findings exact",r.mathematical_findings_count===f.findings_count&&same(r.findings,f.findings));
 C("scope is exactly the assigned module",r.review_scope===i.config.review_scope);
 C("author counts not accumulated",r.author_checks_attributed.executed_again===false&&r.author_checks_attributed.accumulated_into_review_count===false);
 C("only static source/API operations",r.reviewer_new_scalar_diagnostics===0&&r.accepted_proof_reexecutions===0&&r.original_endpoint_actions===0&&r.binary_reads===0&&r.native_actions===0&&r.intake_invocations===0&&r.ref_mutations===0);
 C("current native scope unchanged",r.current_native_scope_modified===false);
 C("original problem undecided",r.original196_status==="UNDECIDED");
 return{checks_passed:checks.filter(x=>x.pass).length,checks_failed:checks.filter(x=>!x.pass).length,checks};
}

function checkCurrentSourceReview(report,input,sc,H){
 const checks=[],C=(id,pass)=>checks.push({id,pass:!!pass}),E=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
 C("schema",report.schema==="p196-independent-source-api-review-v1");C("source-only status",report.status==="SOURCE_API_PASS_NATIVE_PENDING");C("actual current pair",report.reviewed_commit===input.current_source.commit);
 C("module",report.module===sc.module);C("full1 ordered endpoint",E(report.endpoints,sc.endpoints));C("zero failures",report.checks_failed===0);C("zero blockers",E(report.blockers,[]));C("no requested source edits",E(report.source_corrections_requested,[]));
 C("native remains pending",report.native_acceptance===false&&report.lean_parser_execution===false);C("actual complete source read",report.source_read_completely===true);C("actual complete audit read",report.audit_read_completely===true);
 for(const role of["source","audit"]){const r=input["current_"+role],a=report[role],p=H(r.content);C(role+" exact origin",a.commit===r.commit&&a.path===r.path);C(role+" complete pin",a.bytes===p.bytes&&a.sha256===p.sha256&&a.git_blob_sha1===p.git_blob&&a.git_blob===p.git_blob);C(role+" snapshot and origin alias",report[role+"_snapshot"]===r.commit&&E(report[role+"_origin"],a));}
 const e=sc.endpoints[0];C("complete public map",E(report.full_public_types,{[e]:sc.public_type}));C("complete audit map",E(report.full_expanded_types,{[e]:sc.expanded_type}));C("complete raw public map",E(report.raw_public_types,{[e]:sc.raw_public_type}));C("complete raw audit map",E(report.raw_expanded_types,{[e]:sc.raw_expanded_type}));
 C("actual full type equality flag",report.full_expanded_audit_matches_public_type_byte_for_byte===true&&sc.public_type===sc.expanded_type);C("actual raw equality flag",report.raw_public_and_audit_byte_identical===true&&sc.raw_public_type===sc.raw_expanded_type);
 C("thirteen caller maps",report.explicit_argument_counts[e]===13&&report.public_argument_counts[e]===13&&E(report.argument_order[e],sc.argument_names));
 C("both complete import fields",E(report.imports,["P196.Foundations.LychrelDigitSums"])&&E(report.direct_imports,report.imports));
 C("axiom command resolution",E(report.source_axiom_commands,[e.split(".").pop()])&&E(report.resolved_source_axiom_commands,sc.endpoints)&&E(report.audit_axiom_commands,sc.endpoints));
 C("no source rewrite by reviewer",report.reviewer_source_edits===0);C("author and historical roles disclosed",report.independence_disclosure.historical_source_reviewer===true&&report.independence_disclosure.historical_review_missed_shared_delimiter===true&&report.independence_disclosure.current_repair_author===false);
 C("all proof bodies exact",report.proof_preservation.proof_or_definition_bodies_exact===17&&report.proof_preservation.donor_declarations_exact===12);
 C("no original native or binary operation",report.original_endpoint_actions===0&&report.binary_reads===0&&report.native_actions===0&&report.ref_mutations===0&&report.accepted_proof_reexecutions===0&&report.scalar_census_invocations===0);
 C("finding is static not runtime",report.actual_static_finding.not_a_native_failure===true&&report.actual_static_finding.old_raw_offset===500);
 return{schema:"p196-current-source-review-contract-checks-v1",checks,checks_passed:checks.filter(x=>x.pass).length,checks_failed:checks.filter(x=>!x.pass).length};
}

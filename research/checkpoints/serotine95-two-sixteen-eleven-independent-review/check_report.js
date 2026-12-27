function checkTwoSixteenElevenReport(r,i,o,findings,H,U){
 const checks=[],add=(name,pass)=>checks.push({name,pass:!!pass}),same=U.same,ep=i.config.endpoint;
 add("standard native source review schema",r.schema==="p196-independent-source-api-review-v1");
 add("standard native-pending source status",r.status==="SOURCE_API_PASS_NATIVE_PENDING");
 add("actual paired reviewed commit",r.reviewed_commit===i.config.pair);
 add("actual author documents and final",r.reviewed_author_documents===i.config.docs&&r.reviewed_author_final===i.config.author_final);
 add("exact module and endpoint",r.module===i.config.module&&same(r.endpoints,[ep]));
 for(const [role,rec]of [["source",i.source],["audit",i.audit]]){
  add(role+" exact paired origin",r[role].commit===i.config.pair&&r[role].path===rec.path);
  add(role+" exact complete bytes",r[role].bytes===H(rec.content).bytes);
  add(role+" exact complete SHA",r[role].sha256===H(rec.content).sha256);
  add(role+" both Git aliases",r[role].git_blob===H(rec.content).git_blob&&r[role].git_blob_sha1===r[role].git_blob);
 }
 add("exact full1 count",r.explicit_imported_types===1);
 for(const k of ["raw_public_types","raw_expanded_types","full_public_types","full_expanded_types"])add("exact "+k,same(r[k],o[k]));
 add("literal expanded equality flag",r.full_expanded_audit_matches_public_type_byte_for_byte===true&&r.raw_public_and_audit_byte_identical===true);
 add("exact nine callers and order",r.explicit_argument_counts[ep]===9&&same(r.argument_order[ep],["k","W","d","hk","hcanon","hW","h0","h1","h2"]));
 add("exact existing direct imports",same(r.direct_imports,i.api.direct_imports));
 add("complete source and audit reads explicit",r.source_read_completely===true&&r.audit_read_completely===true);
 add("actual current check count and records",r.checks_passed===o.checks_passed&&r.checks_failed===0&&same(r.checks,o.checks));
 add("zero source blockers or corrections",r.blockers.length===0&&r.source_corrections_requested.length===0);
 add("native and parser status remain pending",r.native_acceptance===false&&r.lean_parse_verified===false&&r.observed_native_axioms===null);
 add("expected axiom allowlist preserved",same([...r.expected_allowed_axioms].sort(),["Classical.choice","Quot.sound","propext"]));
 add("actual author and reviewer roles",r.source_author==="R126 /root/earlier_witness_source"&&r.reviewer==="Incoming /root/incoming_repair_gate");
 add("shared direction and prior donor review disclosed",r.independence_disclosure.includes("Root")&&r.independence_disclosure.includes("U9")&&r.independence_disclosure.includes("not a claim"));
 add("sixteen mathematical findings retained",r.mathematical_findings_count===16&&same(r.findings,findings.findings));
 add("ten exact private donor bindings",r.accepted_private_donors.length===10&&r.accepted_private_donors.every((x,n)=>x.name===i.reuse.literal_donors[n].name&&same(x.declaration_pin,i.reuse.literal_donors[n].body_pin)));
 add("same-row five-caller Global application",same(r.public_global_application.caller_arguments,["k-1","r","L","hcanonR","hp0"])&&r.public_global_application.positive_time_premise===false);
 add("separate selector and historical source unapproved",r.review_scope.standalone_only===true&&r.review_scope.separate_eleven_selector_approved===false&&r.review_scope.historical_joint_pair_approved===false);
 add("author counts not accumulated",r.author_checks_attributed.executed_again_by_reviewer===false&&r.author_checks_attributed.added_to_current_review_count===false);
 add("zero disallowed or duplicate execution",r.accepted_proof_reruns===0&&r.original_endpoint_requests===0&&r.binary_reads===0&&r.native_actions===0&&r.intake_invocations===0&&r.ref_mutations===0&&r.reviewer_new_scalar_diagnostics===0);
 add("original problem remains undecided",r.original196_status==="UNDECIDED");
 return{checks_passed:checks.filter(x=>x.pass).length,checks_failed:checks.filter(x=>!x.pass).length,checks};
}


function reviewReportContract(r,i,checks,H){
 const out=[],add=(name,v)=>out.push({name,pass:!!v}),eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
 add("standard source/API schema and pending status",r.schema==="p196-independent-source-api-review-v1"&&r.status==="SOURCE_API_PASS_NATIVE_PENDING");
 add("exact current paired source identity",r.reviewed_commit===i.config.pair&&r.source.commit===i.config.pair&&r.audit.commit===i.config.pair);
 add("one exact current endpoint",r.module===i.config.module&&r.endpoints.length===1&&r.endpoints[0]===i.config.module+".actual196_sixteen_nine_nine_five_predecessor_profile");
 for(const role of ["source","audit"]){const p=H(i[role].content),b=r[role];add(role+" complete hash and aliases",b.bytes===p.bytes&&b.sha256===p.sha256&&b.git_blob===p.git_blob&&b.git_blob_sha1===p.git_blob);add(role+" exact published path",b.path===i[role].path);}
 for(const name of ["full_public_types","full_expanded_types","raw_public_types","raw_expanded_types","explicit_argument_counts","argument_order"])add(name+" complete current map",eq(r[name],checks[name]));
 add("full raw expanded audit equality",r.full_expanded_audit_matches_public_type_byte_for_byte===true&&r.raw_public_and_audit_byte_identical===true&&eq(r.raw_public_types,r.raw_expanded_types));
 add("current executed checks only",r.checks_passed===164&&r.checks_failed===0&&checks.checks_passed===164&&checks.checks_failed===0);
 add("sixteen manual findings separate",r.mathematical_findings_count===16&&r.blockers.length===0&&r.source_corrections_requested.length===0);
 add("nineteen accepted private donors plus one pending scalar",r.literal_private_donor_count===19&&r.additional_source_reviewed_scalar_count===1&&r.accepted_donor_original.native_acceptance===true&&r.pending_scalar_binding.native_acceptance_inferred===false);
 add("all forty same-history fields retained",r.history_fields===40&&checks.history_fields===40&&eq(r.history_rows,checks.history_rows.map(({proof,...row})=>row))&&checks.history_rows.every(x=>x.proof.split(",").length===8));
 add("Foundation-only import",eq(r.direct_imports,["P196.Foundations.LychrelDigitSums"]));
 add("native observation remains pending",r.native_acceptance===false&&r.observed_native_axioms===null&&r.source_read_completely===true&&r.audit_read_completely===true);
 add("allowed axiom expectation fixed",eq(r.expected_allowed_axioms,["propext","Classical.choice","Quot.sound"]));
 add("source and reviewer roles disclosed",r.source_author==="Root95 /root"&&r.reviewer==="Incoming /root/incoming_repair_gate"&&r.independence_disclosure.includes("did not author this current source"));
 add("no native original binary intake census or ref action",r.no_scalar_census===true&&["scalar_census_invocations","original_endpoint_actions","binary_reads","archive_validator_actions","accepted_proof_reexecutions","native_actions","ref_mutations","intake_invocations"].every(x=>r[x]===0));
 add("original problem status unchanged",r.original196_status==="UNDECIDED");
 return {schema:"p196-independent-source-api-report-contract-checks-v1",checks_passed:out.filter(x=>x.pass).length,checks_failed:out.filter(x=>!x.pass).length,checks:out};
}

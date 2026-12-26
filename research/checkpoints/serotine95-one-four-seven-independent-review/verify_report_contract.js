function verifyReport(report,i,result,H){
 const checks=[],add=(name,pass)=>checks.push({name,pass:!!pass}),same=(a,b)=>JSON.stringify(a)===JSON.stringify(b),cfg=i.config,ep=cfg.module+"."+cfg.endpoint;
 add("native source-review schema",report.schema==="p196-independent-source-api-review-v1");
 add("source pass native pending status",report.status==="SOURCE_API_PASS_NATIVE_PENDING");
 add("current paired reviewed origin",report.reviewed_commit===cfg.pair);
 add("actual module and full endpoint",report.module===cfg.module&&same(report.endpoints,[ep]));
 for(const role of ["source","audit"]){const r=report[role],p=H(i[role].content);add(role+" paired exact origin",r.commit===cfg.pair&&r.path===i[role].path);add(role+" complete actual pin",r.bytes===p.bytes&&r.sha256===p.sha256&&r.git_blob===p.git_blob&&r.git_blob_sha1===p.git_blob);}
 for(const field of ["full_public_types","full_expanded_types","raw_public_types","raw_expanded_types"])add("complete actual "+field,same(report[field],result[field]));
 add("both complete source audit equality flags",report.full_expanded_audit_matches_public_type_byte_for_byte===true&&report.raw_public_and_audit_byte_identical===true);
 add("all nine callers in exact order",same(report.explicit_argument_counts,result.explicit_argument_counts)&&same(report.argument_order,result.argument_order));
 add("actual Foundation-only imports",same(report.direct_imports,["P196.Foundations.LychrelDigitSums"])&&same(report.imports,report.direct_imports));
 add("actual current executed checks",report.checks_passed===result.checks_passed&&report.checks_failed===result.checks_failed&&result.checks_failed===0);
 add("no current source blockers",report.blockers.length===0&&report.source_corrections_requested.length===0);
 add("current native and axioms remain unobserved",report.native_acceptance===false&&report.observed_native_axioms===null);
 add("expected standard axiom allowance",same([...report.expected_allowed_axioms].sort(),["Classical.choice","Quot.sound","propext"]));
 add("whole current source and audit read",report.source_read_completely===true&&report.audit_read_completely===true);
 add("eight actual accepted private donors",report.exact_private_reuse_count===8&&same(report.exact_private_reuse_names,result.exact_private_donors.map(x=>x.name)));
 add("accepted full donor record bound",same(report.accepted_donor_record,i.accepted_donor_record));
 add("exact author documentation origins",report.candidate_documentation.commit===cfg.docs&&report.candidate_documentation.final===cfg.final&&report.candidate_documentation.source_audit_unchanged===true);
 add("actual two-parent author final retained",same(report.candidate_documentation.actual_final_parents,i.publication.final_metadata.parents.map(x=>x.sha)));
 add("raw interval convention explicit",report.raw_type_convention.author_interval_bytes===1017&&report.raw_type_convention.literal_pre_colon_interval_bytes===1018&&report.raw_type_convention.trimmed_bytes===1012);
 add("no current native or original action",Object.values(report.operations).every(v=>v===0));
 add("original196 remains undecided",report.original196_status==="UNDECIDED");
 return {checks_passed:checks.filter(x=>x.pass).length,checks_failed:checks.filter(x=>!x.pass).length,checks};
}


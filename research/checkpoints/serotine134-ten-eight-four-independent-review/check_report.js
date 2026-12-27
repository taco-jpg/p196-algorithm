function checkReport(R,I,P,H) {
 const checks=[],c=(name,pass)=>checks.push({name,pass:!!pass});
 const S=I.candidate_files["sources/TenEightFourObstruction.lean.txt"],A=I.candidate_files["sources/ImportedAudit.lean.txt"];
 const pub=P.declarations(S).filter(x=>!x.private&&x.kind==="theorem"),aud=P.auditExamples(A);
 const ep="P196.Actual196NongrowthAdjacency.TenEightFourObstruction.actual196_ten_eight_four_impossible",raw=pub[0].raw_type;
 c("standard schema",R.schema==="p196-independent-source-api-review-v1");
 c("qualified source status",R.status==="SOURCE_API_PASS_NATIVE_PENDING");
 c("actual reviewed core",R.reviewed_commit===I.source_core);
 c("source origin exact",R.source.commit===I.source_core&&R.source_commit===I.source_core);
 c("audit origin exact",R.audit.commit===I.source_core&&R.audit_commit===I.source_core);
 c("no invented standalone pair",R.standalone_source_pair_commit===null);
 c("no invented author final",R.reviewed_author_final===null);
 for(const [label,text]of [["source",S],["audit",A]]){
  const p=H(text);c(label+" bytes",R[label].bytes===p.bytes);c(label+" sha256",R[label].sha256===p.sha256);c(label+" git alias",R[label].git_blob===p.git_blob&&R[label].git_blob_sha1===p.git_blob);
 }
 c("one endpoint",R.endpoints.length===1&&R.endpoints[0]===ep&&R.full_type_count===1&&R.explicit_imported_types===1);
 c("complete raw source map",R.raw_public_types[ep]===raw);
 c("complete raw audit map",R.raw_expanded_types[ep]===aud[0].raw_type&&aud[0].raw_type===raw);
 c("complete trimmed maps",R.full_public_types[ep]===raw.trim()&&R.full_expanded_types[ep]===raw.trim());
 c("all type equality assertions",R.raw_public_and_audit_byte_identical&&R.full_expanded_audit_matches_public_type_byte_for_byte);
 c("type bytes",R.raw_type_bytes===H(raw).bytes&&R.trimmed_type_bytes===H(raw.trim()).bytes);
 c("all seven callers",JSON.stringify(R.argument_order[ep])===JSON.stringify(I.expected_arguments)&&R.explicit_argument_counts[ep]===7);
 c("source read completely",R.source_read_completely===true);
 c("audit read completely and scope checked",R.audit_read_completely&&R.audit_importer_scope_checked);
 c("all imports match",JSON.stringify(R.imports)===JSON.stringify(I.expected_imports)&&JSON.stringify(R.direct_imports)===JSON.stringify(I.expected_imports));
 c("four public providers",R.direct_public_provider_count===4&&R.providers.length===4);
 c("ten pending private literals disclosed",R.private_declarations_copied===10&&R.private_donor_status==="REVIEWED_NATIVE_PENDING_NOT_ACCEPTED"&&!R.pending_private_donor_public_endpoint_applied);
 c("source checks really pass",R.checks_passed===R.checks.filter(x=>x.pass).length&&R.checks_failed===0&&R.checks.every(x=>x.pass));
 c("no blocker or source correction",R.blockers.length===0&&R.source_corrections_requested===0);
 c("findings count exact",R.mathematical_findings_count===R.findings.length&&R.findings.length===24);
 c("three exact SAME rows retained",JSON.stringify(R.same_history.edges.map(x=>x.prefix))===JSON.stringify([[5,4,2],[2,12,0],[1,6,0]]));
 c("terminal Global does not require positive clock",R.same_history.final_contradiction.terminal_positive_clock_required===false);
 c("author reproduction separate",R.author_checks_attributed.passed===34&&R.author_checks_attributed.failed===0&&R.author_checks_attributed.separate_from_independent_count);
 c("no native parsing or acceptance claim",!R.native_ready&&!R.native_acceptance&&!R.lean_parse_verified&&R.observed_native_axioms===null);
 c("no source/proof/census replay",R.scalar_census_runs===0&&R.accepted_proof_reexecutions===0&&Object.values(R.operations).every(x=>x===0));
 c("no current cohort mutation",R.current_native_cohort_modified===false);
 c("Root source authorship disclosed",R.source_author==="Root95"&&R.reviewer==="R134"&&R.independence_disclosure.includes("symbolic"));
 c("P196 undecided",R.original196_status==="UNDECIDED");
 return{schema:"p196-r134-ten-eight-four-report-contract-v1",checks_passed:checks.filter(x=>x.pass).length,checks_failed:checks.filter(x=>!x.pass).length,checks};
}

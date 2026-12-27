function checkThreeSixFourteenRepairContract(R,C,U,H){
 const out=[],add=(name,pass)=>out.push({name,pass:!!pass}),eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
 const M="P196.Actual196NongrowthAdjacency.ThreeSixFourteenIncomingObstruction",ep=M+".actual196_three_six_fourteen_impossible",s=C.files["ThreeSixFourteenIncomingObstruction.lean.txt"],a=C.files["ImportedAudit.lean.txt"],t=U.declarations(s).find(x=>!x.private).raw_type,ta=U.audit(a)[0].raw_type,args=U.argumentsOf(t);
 add("standard source report schema",R.schema==="p196-independent-source-api-review-v1");
 add("source-only native-pending status",R.status==="SOURCE_API_PASS_NATIVE_PENDING");
 add("current exact reviewed commit",R.reviewed_commit===C.source_commit);
 add("one module and endpoint",R.module===M&&eq(R.endpoints,[ep]));
 for(const [role,text,file] of [["source",s,"ThreeSixFourteenIncomingObstruction.lean.txt"],["audit",a,"ImportedAudit.lean.txt"]]){
  add(role+" actual origin",R[role].commit===C.source_commit&&R[role].path===C.prefix+"/"+file);
  add(role+" full byte and SHA binding",R[role].bytes===H(text).bytes&&R[role].sha256===H(text).sha256);
  add(role+" required Git alias",R[role].git_blob_sha1===H(text).git_blob&&R[role].git_blob===H(text).git_blob);
 }
 add("one literal full imported type",R.explicit_imported_types===1);
 add("complete raw source map",eq(R.raw_public_types,{[ep]:t}));
 add("complete raw imported map",eq(R.raw_expanded_types,{[ep]:ta}));
 add("complete trimmed public map",eq(R.full_public_types,{[ep]:t.trim()}));
 add("complete trimmed imported map",eq(R.full_expanded_types,{[ep]:ta.trim()}));
 add("required full-equality flag",R.full_expanded_audit_matches_public_type_byte_for_byte===true&&t===ta);
 add("required raw-equality flag",R.raw_public_and_audit_byte_identical===true);
 add("nine explicit caller count",eq(R.explicit_argument_counts,{[ep]:9})&&args.length===9);
 add("exact caller order",eq(R.argument_order,{[ep]:args}));
 add("204 raw and 198 trimmed bytes",eq(R.raw_type_bytes,{[ep]:204})&&eq(R.trimmed_type_bytes,{[ep]:198})&&H(t).bytes===204&&H(t.trim()).bytes===198);
 const im=[...s.matchAll(/^import (.+)$/gm)].map(x=>x[1]);
 add("both required import aliases exact",eq(R.direct_imports,im)&&eq(R.imports,im));
 add("full source and audit reads",R.source_read_completely===true&&R.audit_read_completely===true);
 add("154 current independent checks",R.checks_passed===154&&R.checks_failed===0);
 add("zero blockers and correction requests",eq(R.blockers,[])&&eq(R.source_corrections_requested,[]));
 add("native false and no observed current axioms",R.native_acceptance===false&&R.lean_parse_verified===false&&R.observed_native_axioms===null);
 add("approved axiom set only",eq([...R.expected_allowed_axioms].sort(),["Classical.choice","Quot.sound","propext"]));
 add("twelve findings exact",R.mathematical_findings_count===12&&R.mathematical_findings.length===12);
 add("prior source review not native approval",R.prior_review.status==="HISTORICAL_STATIC_SOURCE_API_REVIEW_LATER_NATIVE_COMPILE_FAILED");
 add("measured failed source kept distinct",R.measured_failure.old_source.git_blob_sha1===H(C.files["BEFORE_SOURCE.lean.txt"]).git_blob&&R.measured_failure.current_source_native_status==="UNCOMPILED");
 add("exact 37-byte private repair",R.repair.inserted_bytes===37&&R.repair.changed_private_declaration==="growing_three_six_fourteen_impossible"&&R.repair.public_proof_unchanged&&R.repair.audit_unchanged);
 add("accepted partition remains separate",R.measured_failure.accepted_partition.accepted.length===2&&R.measured_failure.accepted_partition.failed[0]===M&&R.measured_failure.accepted_partition.unattempted.length===13);
 add("all execution and custody counters zero",["native_actions","accepted_proof_reexecutions","scalar_census_invocations","original_endpoint_actions","original_log_requests","binary_reads","ref_mutations","intake_actions"].every(k=>R[k]===0));
 add("independence disclosure present",R.reviewer.includes("R126")&&R.source_author.includes("Root")&&R.independence_disclosure.includes("Incoming"));
 add("original196 undecided",R.original196_status==="UNDECIDED"&&R.P196_status==="UNDECIDED");
 return{schema:"p196-r126-three-six-fourteen-repair-report-contract-v1",checks:out,checks_passed:out.filter(x=>x.pass).length,checks_failed:out.filter(x=>!x.pass).length};
}

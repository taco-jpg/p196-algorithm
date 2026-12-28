const checkTask26Report = function checkTask26Report(R,C,I,H){
 const z=[],c=(name,v)=>z.push({name,pass:!!v}),eq=(x,y)=>JSON.stringify(x)===JSON.stringify(y),p=x=>({bytes:x.bytes,sha256:x.sha256,git_blob:x.git_blob});
 c("standard_schema",R.schema==="p196-independent-source-api-review-v1");
 c("exact_status",R.status==="SOURCE_API_PASS_NATIVE_PENDING");
 c("distinct_reviewer",R.reviewer==="R134 /root/verification_access"&&!R.source_author.includes("R134"));
 c("actual_reviewed_commit",R.reviewed_commit===I.core&&R.source_origin_commit===I.core&&R.source.commit===I.core);
 c("original_audit_authority",R.audit_origin_commit===I.old&&R.audit.commit===I.old&&R.audit_origin_path===I.oldp+"/sources/ImportedAudit.lean.txt");
 c("source_path_aliases",R.source.path===R.source_origin_path&&R.source_origin_path===I.prefix+"/sources/FiveTwoNineReturnFrontier.lean.txt");
 c("audit_path_aliases",R.audit.path===R.audit_origin_path);
 c("source_pin_aliases",eq(p(R.source),p(I.references.source))&&R.source_origin===R.source_origin_commit);
 c("audit_pin_aliases",eq(p(R.audit),p(I.references.audit))&&R.audit_origin===R.audit_origin_commit);
 c("actual_author_final",R.source_author_final===I.final);
 c("numeric_imported1",typeof R.explicit_imported_types==="number"&&R.explicit_imported_types===1);
 c("one_full_endpoint",R.full_type_count===1&&R.full_endpoint_count===1&&eq(R.endpoints,[I.endpoint])&&R.module===I.module);
 for(const k of ["full_public_types","full_expanded_types","raw_public_types","raw_expanded_types"])c("complete_"+k,eq(R[k],C.complete_maps[k]));
 c("full_and_raw_relations",R.raw_public_types[I.endpoint].trim()===R.full_public_types[I.endpoint]&&R.raw_expanded_types[I.endpoint].trim()===R.full_expanded_types[I.endpoint]);
 c("expanded_exact_public",R.raw_public_types[I.endpoint]===R.raw_expanded_types[I.endpoint]);
 c("raw_pin",eq(R.raw_public_type_pins[I.endpoint],H(R.raw_public_types[I.endpoint]))&&eq(R.raw_expanded_type_pins[I.endpoint],H(R.raw_expanded_types[I.endpoint])));
 c("11_explicit_callers",R.explicit_argument_counts[I.endpoint]===11&&eq(R.argument_order[I.endpoint],C.explicit_callers));
 c("fresh_current_counts",R.checks_passed===C.checks_passed&&R.checks_failed===0&&C.checks_failed===0);
 c("ten_findings",R.findings.length===10&&R.mathematical_findings_count===10&&R.findings.every(x=>x.finding.length>100));
 c("no_blocker",R.blockers.length===0);
 c("no_native_or_parse_claim",R.native_acceptance===false&&R.lean_parse_verified===false&&R.observed_axioms===null);
 c("exact_two_frames",R.repair.frames===2&&R.repair.byte_delta===96&&R.repair.headers===22&&R.repair.other_literal_declarations===20);
 c("whole_public_and_audit_literal",R.repair.full_public_proof_literal&&R.repair.original_audit_literal);
 c("dependency_pending_separate",R.dependency_preflight_obligations[0].current_status==="CURRENT_REPAIR_INDEPENDENT_REVIEW_PENDING_NATIVE_PENDING");
 c("historical65_not_reused_as_current",R.historical_genuine.checks_passed===65&&R.historical_genuine.applies_only_to===I.old&&R.historical_genuine.rerun===false);
 c("author_separate",R.author_checks_attribution.current_author===98&&R.author_checks_attribution.returned_author===112&&R.author_checks_attribution.independent_credit===false);
 c("reset_qualification",R.recovery.prior_unpublished_checks===145&&R.recovery.prior_counters_not_credited===true&&R.recovery.prior_unpublished_checker_lost===true);
 c("no_source_edit_by_reviewer",R.source_changed===false);
 c("all_operations_zero",Object.values(R.operations).every(x=>x===0));
 c("source_original_actual_leaves",R.actual_source_and_original_audit_leaves_verified===true);
 c("reference_counts",R.complete_ordinary_references===Object.keys(I.references).length&&R.complete_git_metadata_inputs===Object.keys(I.metadata).length);
 c("P196_undecided",R.original196_status==="UNDECIDED");

 for(const [role,key]of [["source","source"],["audit","audit"]]){
   const expected=I.references[key],entry=R[role],aliases=role==="source"?["source_origin_commit","source_snapshot","source_origin"]:["audit_origin_commit","audit_snapshot","audit_origin"],values=aliases.filter(k=>Object.prototype.hasOwnProperty.call(R,k)).map(k=>R[k]);
   if(Object.prototype.hasOwnProperty.call(entry,"commit"))values.push(entry.commit);
   c("strict_aliases_present_"+role,values.length>0);
   c("strict_aliases_are_commit_strings_"+role,values.every(x=>typeof x==="string"&&/^[0-9a-f]{40}$/.test(x)));
   c("every_declared_origin_alias_exact_"+role,values.every(x=>x===expected.commit));
   c("strict_entry_path_and_complete_identity_"+role,entry.path===expected.path&&entry.bytes===expected.bytes&&entry.sha256===expected.sha256);
   const blobs=["git_blob","git_blob_sha1"].filter(k=>Object.prototype.hasOwnProperty.call(entry,k)).map(k=>entry[k]);
   c("all_declared_git_aliases_exact_"+role,blobs.length>0&&blobs.every(x=>x===expected.git_blob));
   c("top_level_origin_path_alias_exact_"+role,R[role+"_origin_path"]===expected.path);
   c("current_entry_full_origin_exact_"+role,entry.commit===expected.commit&&entry.path===R[role+"_origin_path"]);
 }
 c("documentary_format_correction_disclosed",R.admission_format_correction.source_and_audit_bytes_changed===false&&R.admission_format_correction.full_types_and_callers_changed===false&&R.admission_format_correction.mathematical_suite_rerun===false&&R.admission_format_correction.mathematical_checks_preserved===C.checks_passed);

 return{schema:"p196-r134-task26-report-contract-checks-v1",checks_passed:z.filter(x=>x.pass).length,checks_failed:z.filter(x=>!x.pass).length,checks:z};
};

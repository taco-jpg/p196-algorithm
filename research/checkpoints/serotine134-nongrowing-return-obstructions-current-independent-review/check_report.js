const checkTask19Report = function checkTask19Report(R,C,I,H){
 const z=[],ck=(name,pass)=>z.push({name,pass:!!pass}),eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b),p=x=>({bytes:x.bytes,sha256:x.sha256,git_blob:x.git_blob});
 ck("standard_schema",R.schema==="p196-independent-source-api-review-v1");ck("exact_status",R.status==="SOURCE_API_PASS_NATIVE_PENDING");
 ck("independent_reviewer",R.reviewer==="R134 /root/verification_access"&&R.source_author==="Native117 /root/native117_retry");
 ck("reviewed_current_source",R.reviewed_commit===I.core&&R.source_origin_commit===I.core&&R.source.commit===I.core);
 ck("current_audit_origin",R.audit_origin_commit===I.core&&R.audit.commit===I.core);
 ck("current_source_path",R.source_origin_path===I.prefix+"/sources/NongrowingReturnObstructions.lean.txt"&&R.source.path===R.source_origin_path);
 ck("current_audit_path",R.audit_origin_path===I.prefix+"/sources/ImportedAudit.lean.txt"&&R.audit.path===R.audit_origin_path);
 ck("source_alias_pins",eq(p(R.source),p(I.references["sources/NongrowingReturnObstructions.lean.txt"]))&&R.source_origin===R.source_origin_commit);
 ck("audit_alias_pins",eq(p(R.audit),p(I.references["sources/ImportedAudit.lean.txt"]))&&R.audit_origin===R.audit_origin_commit);
 ck("original_audit_is_prefix_only",eq(R.original_audit_prefix_authority,I.original_audit)&&R.original_audit_prefix_authority.commit!==R.audit_origin_commit&&R.printed_audit_is_new_explicit_admission_snapshot);
 ck("author_final",R.source_author_final===I.final);
 ck("five_numeric_imported",R.explicit_imported_types===5&&typeof R.explicit_imported_types==="number"&&R.full_type_count===5&&R.full_endpoint_count===5);
 ck("complete_endpoint_order",eq(R.endpoints,C.endpoints)&&R.module===I.module);
 for(const k of ["full_public_types","full_expanded_types","raw_public_types","raw_expanded_types"])ck("complete_"+k,eq(R[k],C.complete_maps[k]));
 for(const ep of C.endpoints){ck("raw_full_relation_"+ep,R.raw_public_types[ep].trim()===R.full_public_types[ep]&&R.raw_expanded_types[ep]===R.raw_public_types[ep]&&R.raw_expanded_types[ep].trim()===R.full_expanded_types[ep]);ck("explicit_callers_"+ep,R.explicit_argument_counts[ep]===C.explicit_argument_counts[ep]&&eq(R.argument_order[ep],C.argument_order[ep]));ck("raw_pins_"+ep,eq(R.raw_public_type_pins[ep],H(R.raw_public_types[ep]))&&eq(R.raw_expanded_type_pins[ep],H(R.raw_expanded_types[ep])));}
 ck("fresh_check_counts",R.checks_passed===C.checks_passed&&R.checks_failed===0&&C.checks_failed===0);
 ck("ten_findings",R.mathematical_findings_count===10&&R.findings.length===10);
 ck("no_blocker",R.blockers.length===0);
 ck("no_native_parse_axiom_claim",R.native_acceptance===false&&R.lean_parse_verified===false&&R.observed_axioms===null);
 ck("two_proof_frames",R.repair.proof_frames===2&&R.repair.proof_byte_delta===112&&R.repair.headers===23&&R.repair.other_literal_declarations===21);
 ck("public_change_disclosed",R.repair.changed_public_subproof==="actual196_two_eleven_nine_incoming.hng"&&R.repair.four_other_public_proofs_literal);
 ck("adapter573",H(R.admission_adapter.suffix).bytes===573&&eq(H(R.admission_adapter.suffix),R.admission_adapter.suffix_pin)&&R.admission_adapter.source_commands===5&&R.admission_adapter.audit_commands===5);
 ck("audit_not_falsely_literal",R.audit.bytes===3375&&R.original_audit_prefix_authority.bytes===2802&&R.admission_adapter.public_type_changes===0);
 ck("historical_review_separate",R.historical_genuine.checks_passed===86&&R.historical_genuine.contract_checks===19&&R.historical_genuine.applies_only_to===I.old.commit&&R.historical_genuine.rerun===false);
 ck("author_separate",R.author_checks_attribution.current_author===136&&R.author_checks_attribution.returned_author===157&&R.author_checks_attribution.independent_credit===false);
 ck("reviewer_correction_disclosed",R.reviewer_corrections.length===1&&R.reviewer_corrections[0].kind==="REVIEWER_ONLY_DECLARATION_BOUNDARY");
 ck("consumer_interface_exact",R.current_consumer_interface.complete_consumed_raw_type===R.raw_public_types[C.endpoints[2]]&&eq(R.current_consumer_interface.callers,R.argument_order[C.endpoints[2]])&&R.current_consumer_interface.consumer_native_acceptance===false);
 ck("all_actions_zero",Object.values(R.operations).every(x=>x===0));
 ck("reference_counts",R.complete_ordinary_references===Object.keys(I.references).length&&R.complete_git_metadata_inputs===Object.keys(I.metadata).length);
 ck("P196_undecided",R.original196_status==="UNDECIDED"&&R.source_changed===false);

 for(const [role,key]of [["source","sources/NongrowingReturnObstructions.lean.txt"],["audit","sources/ImportedAudit.lean.txt"]]){
   const expected={...I.references[key],commit:I.core},entry=R[role],aliases=role==="source"?["source_origin_commit","source_snapshot","source_origin"]:["audit_origin_commit","audit_snapshot","audit_origin"],values=aliases.filter(k=>Object.prototype.hasOwnProperty.call(R,k)).map(k=>R[k]);
   if(Object.prototype.hasOwnProperty.call(entry,"commit"))values.push(entry.commit);
   ck("strict_aliases_present_"+role,values.length>0);
   ck("strict_aliases_are_commit_strings_"+role,values.every(x=>typeof x==="string"&&/^[0-9a-f]{40}$/.test(x)));
   ck("every_declared_origin_alias_exact_"+role,values.every(x=>x===expected.commit));
   ck("strict_entry_path_and_complete_identity_"+role,entry.path===expected.path&&entry.bytes===expected.bytes&&entry.sha256===expected.sha256);
   const blobs=["git_blob","git_blob_sha1"].filter(k=>Object.prototype.hasOwnProperty.call(entry,k)).map(k=>entry[k]);
   ck("all_declared_git_aliases_exact_"+role,blobs.length>0&&blobs.every(x=>x===expected.git_blob));
   ck("top_level_origin_path_alias_exact_"+role,R[role+"_origin_path"]===expected.path);
   ck("current_entry_full_origin_exact_"+role,entry.commit===expected.commit&&entry.path===R[role+"_origin_path"]);
 }
 ck("documentary_format_correction_disclosed",R.admission_format_correction.source_and_audit_bytes_changed===false&&R.admission_format_correction.full_types_and_callers_changed===false&&R.admission_format_correction.mathematical_suite_rerun===false&&R.admission_format_correction.mathematical_checks_preserved===C.checks_passed);

 return{schema:"p196-r134-task19-current-report-contract-checks-v1",checks_passed:z.filter(x=>x.pass).length,checks_failed:z.filter(x=>!x.pass).length,checks:z};
};

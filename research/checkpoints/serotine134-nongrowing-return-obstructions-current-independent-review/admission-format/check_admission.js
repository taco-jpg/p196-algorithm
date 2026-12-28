const checkAdmissionFormat=function checkAdmissionFormat(F,I,B,H){
 const checks=[],ck=(name,pass)=>checks.push({name,pass:!!pass}),norm=x=>Array.isArray(x)?x.map(norm):x&&typeof x==="object"?Object.fromEntries(Object.keys(x).sort().map(k=>[k,norm(x[k])])):x,eq=(a,b)=>JSON.stringify(norm(a))===JSON.stringify(norm(b)),clone=x=>JSON.parse(JSON.stringify(x)),pin=x=>({bytes:x.bytes,sha256:x.sha256,git_blob:x.git_blob});
 const R=JSON.parse(F["COMBINED_REVIEW.json"]),old=JSON.parse(F["admission-format/BEFORE_REPORT.json"]),D=JSON.parse(F["ADMISSION_FORMAT_CORRECTION.json"]),C=JSON.parse(F["CHECKS.json"]);
 ck("complete_prior_report_pin",eq(H(F["admission-format/BEFORE_REPORT.json"]),D.report_before));
 ck("complete_current_report_pin",eq(H(F["COMBINED_REVIEW.json"]),D.report_after));
 ck("exact_four_admission_fields_plus_disclosure",D.frames.length===5&&eq(D.frames.map(x=>x.path[0]),["source","audit","source_origin","audit_origin","admission_format_correction"]));
 let forward=clone(old),inverse=clone(R);
 for(const [i,f]of D.frames.entries()){const k=f.path[0];ck("forward_frame_before_"+i,Object.prototype.hasOwnProperty.call(forward,k)===f.before_exists&&(!f.before_exists||eq(forward[k],f.before)));if(f.after_exists)forward[k]=clone(f.after);else delete forward[k];}
 for(const [i,f]of [...D.frames].reverse().entries()){const k=f.path[0];ck("inverse_frame_before_"+i,Object.prototype.hasOwnProperty.call(inverse,k)===f.after_exists&&(!f.after_exists||eq(inverse[k],f.after)));if(f.before_exists)inverse[k]=clone(f.before);else delete inverse[k];}
 ck("whole_report_forward_exact",JSON.stringify(forward,null,2)+"\n"===F["COMBINED_REVIEW.json"]);
 ck("whole_report_inverse_exact",JSON.stringify(inverse,null,2)+"\n"===F["admission-format/BEFORE_REPORT.json"]);
 ck("whole_source_checker_unchanged",eq(H(F["check_review.js"]),D.preserved_source_checker));
 ck("whole_source_checks_unchanged",eq(H(F["CHECKS.json"]),D.preserved_source_checks.pin)&&C.checks_passed===D.preserved_source_checks.count&&C.checks_failed===0);
 ck("whole_original_input_manifest_unchanged",eq(H(F["INPUTS.json"]),D.preserved_inputs));
 ck("whole_prior_report_checker_preserved",eq(H(F["admission-format/BEFORE_REPORT_CHECKER.js.txt"]),D.before_report_checker));
 ck("actual_adapter_text_pin",eq(H(F["admission-format/ADAPTER_SOURCE.py.txt"]),pin(D.strict_adapter))&&D.strict_adapter.commit==="100db472c581e41edc1a23532cfb64fbcde7970c");
 const sourceKey=D.task===26?"source":"sources/NongrowingReturnObstructions.lean.txt",auditKey=D.task===26?"audit":"sources/ImportedAudit.lean.txt";
 for(const [role,key]of [["source",sourceKey],["audit",auditKey]]){
   const expected=D[role+"_authority"],entry=R[role],aliases=role==="source"?["source_origin_commit","source_snapshot","source_origin"]:["audit_origin_commit","audit_snapshot","audit_origin"],values=aliases.filter(k=>Object.prototype.hasOwnProperty.call(R,k)).map(k=>R[k]);
   if(Object.prototype.hasOwnProperty.call(entry,"commit"))values.push(entry.commit);
   const oldvalues=aliases.filter(k=>Object.prototype.hasOwnProperty.call(old,k)).map(k=>old[k]);
   ck("old_alias_object_defect_reproduced_"+role,oldvalues.some(v=>typeof v!=="string")&&old[role].path===undefined);
   ck("current_every_alias_matches_exact_origin_"+role,values.length>0&&values.every(v=>v===expected.commit));
   ck("current_entry_complete_origin_"+role,entry.commit===expected.commit&&entry.path===expected.path&&eq(pin(entry),pin(expected)));
   ck("current_whole_source_or_audit_unchanged_"+role,eq(H(B[key]),pin(expected))&&eq(pin(entry),pin(old[role]))&&eq(entry,old[role+"_origin"]));
   ck("current_top_level_path_alias_"+role,R[role+"_origin_path"]===expected.path);
 }
 for(const k of ["full_public_types","full_expanded_types","raw_public_types","raw_expanded_types","argument_order","explicit_argument_counts","findings"])ck("complete_retained_"+k,eq(R[k],old[k]));
 ck("numeric_imported_count_and_full_status_literal",Number.isInteger(R.explicit_imported_types)&&R.explicit_imported_types===old.explicit_imported_types&&R.explicit_imported_types===R.endpoints.length&&R.status==="SOURCE_API_PASS_NATIVE_PENDING"&&R.schema==="p196-independent-source-api-review-v1"&&R.native_acceptance===false);
 ck("mathematical_result_attributed_without_rerun",R.checks_passed===old.checks_passed&&R.checks_passed===C.checks_passed&&D.preserved_source_checks.reexecuted===false&&R.admission_format_correction.mathematical_suite_rerun===false);
 ck("exact_original_review_parent",D.predecessor_actual_metadata.sha===D.predecessor_final&&D.predecessor_actual_metadata.tree.sha===D.predecessor_tree);
 ck("no_original_native_ref_or_workflow_actions",D.original_native_archive_ref_workflow_actions===0);
 return {schema:"p196-source-api-admission-format-current-checks-v1",task:D.task,checks_passed:checks.filter(x=>x.pass).length,checks_failed:checks.filter(x=>!x.pass).length,checks,mathematical_source_checks_preserved:C.checks_passed,mathematical_source_checker_executions:0,source_and_audit_edits:0,native_processes:0};
};
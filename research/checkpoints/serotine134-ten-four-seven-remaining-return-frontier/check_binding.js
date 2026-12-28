function checkBinding(I,A,C,Bind,Report,H,files) {
 const rows=[],check=(id,p)=>rows.push({id,passed:!!p}),eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
 check("binding/exact-source",Bind.source_core===I.source_core&&A.source_origin_commit===I.source_core);
 check("binding/exact-tree-parent",Bind.source_tree===I.source_tree&&Bind.sole_parent===I.source_parent);
 check("binding/strict-string-origins",Bind.source_origin===I.source_core&&Bind.audit_origin===I.references.audit.commit);
 check("binding/exact-paths",Bind.source_origin_path===I.references.source.path&&Bind.audit_origin_path===I.references.audit.path);
 check("binding/source-pin",eq(Bind.source,{bytes:I.references.source.bytes,sha256:I.references.source.sha256,git_blob:I.references.source.git_blob}));
 check("binding/audit-pin",eq(Bind.audit,{bytes:I.references.audit.bytes,sha256:I.references.audit.sha256,git_blob:I.references.audit.git_blob}));
 check("binding/api-pin",eq(Bind.api,H(files["API_BINDINGS.json"])));
 check("binding/full-five",Bind.full_endpoint_count===5&&Bind.explicit_imported_types===5&&eq(Bind.caller_counts,[13,11,11,9,9])&&eq(Bind.raw_type_bytes,[277,1345,4534,3716,29738]));
 check("binding/thirteen-complete-core",Bind.actual_complete_core_files.length===13&&Bind.current_delta.modified===4&&Bind.current_delta.added===5&&Bind.source_readback_exact&&Bind.audit_readback_exact);
 check("author/result-exact-current",Report.source_checks.checks_total===C.checks_total&&Report.source_checks.checks_passed===C.checks_passed&&C.checks_failed===0);
 check("author/whole-input-manifest",eq(Report.inputs,H(files["INPUTS.json"])));
 check("author/whole-current-checker",eq(Report.checker,H(files["check_source.js"])));
 check("author/native-pending",Report.native_acceptance===false&&Bind.native_acceptance===false&&A.native_acceptance===false&&Report.independent_review_pending===true);
 check("author/no-census-or-old-suite",Report.old_suite_executions===0&&Report.new_scalar_enumerations===0&&Report.native_processes===0);
 check("author/references-complete",Report.complete_ordinary_reference_count===Object.keys(I.references).length&&Report.complete_ordinary_reference_bytes===Object.values(I.references).reduce((n,r)=>n+r.bytes,0));
 check("author/proof-checker-correction-disclosed",Report.checker_corrections.candidate_changed===false&&Report.checker_corrections.initial.checks_failed===1);
 check("author/current-family-repair-checker",eq(Report.family_repair_checker,H(files["check_family_repair.js"])));
 check("author/exact-current-repair-disclosed",Report.current_measured_repair.source_successor===I.source_core&&Report.current_measured_repair.exact_added_bytes_per_source===79&&Report.previous_unpublished_author_evidence.reexecuted===false&&Report.literal_whole_declarations===37);
 return {schema:"p196-task52d-documentary-binding-checks-v1",checks_total:rows.length,checks_passed:rows.filter(x=>x.passed).length,checks_failed:rows.filter(x=>!x.passed).length,checks:rows};
}

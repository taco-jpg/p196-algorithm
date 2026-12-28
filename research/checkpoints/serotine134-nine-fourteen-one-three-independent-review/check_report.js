function checkReport(R,I,B,C,H,F){
 const rows=[],eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b),check=(id,p)=>rows.push({id,passed:!!p}),A=JSON.parse(B.api);
 check("report/schema",R.schema==="p196-independent-source-api-review-v1");
 check("report/status",R.status==="SOURCE_API_PASS_NATIVE_PENDING");
 check("report/reviewer-distinct",R.reviewer_identity==="/root/verification_access"&&R.source_author==="Root95"&&R.reviewer!==R.source_author);
 for(const k of ["reviewed_commit","source_origin","source_origin_commit","audit_origin","audit_origin_commit"])check("report/strict-origin/"+k,typeof R[k]==="string"&&/^[0-9a-f]{40}$/.test(R[k])&&R[k]===I.source_commit);
 check("report/source-path",R.source_origin_path===I.references.source.path&&R.source.path===I.references.source.path);
 check("report/audit-path",R.audit_origin_path===I.references.audit.path&&R.audit.path===I.references.audit.path);
 for(const [k,body]of [["source",B.source],["audit",B.audit]]){const p=H(body);check("report/"+k+"-commit",R[k].commit===I.source_commit);for(const f of ["bytes","sha256","git_blob"])check("report/"+k+"-"+f,R[k][f]===p[f]);}
 check("report/current-source-tree",R.source_core_tree===JSON.parse(I.actual_metadata["source-meta"].body).tree.sha);
 check("report/actual-author-final",R.author_packet_final===I.author_final);
 check("report/module",R.module===I.module);
 check("report/full-counts",R.full_type_count===6&&R.full_endpoint_count===6&&typeof R.explicit_imported_types==="number"&&R.explicit_imported_types===6);
 check("report/endpoint-keyset",eq(R.endpoints,A.endpoints));
 for(const f of ["full_public_types","full_expanded_types","raw_public_types","raw_expanded_types","argument_order","explicit_argument_counts"])check("report/exact-map/"+f,eq(R[f],A[f]));
 for(const ep of A.endpoints){check("report/raw-public-pin/"+ep,eq(R.raw_public_type_pins[ep],H(A.raw_public_types[ep])));check("report/raw-audit-pin/"+ep,eq(R.raw_expanded_type_pins[ep],H(A.raw_expanded_types[ep])));}
 check("report/raw-byte-counts",eq(R.complete_raw_type_bytes,[202,217,218,218,218,286]));
 check("report/trimmed-byte-counts",eq(R.complete_trimmed_type_bytes,[196,211,212,212,212,280]));
 check("report/explicit-callers",eq(A.endpoints.map(ep=>R.explicit_argument_counts[ep]),[8,9,9,9,9,13]));
 check("report/full-audit-equality",R.full_expanded_audit_matches_public_type_byte_for_byte===true);
 check("report/current-independent-count",R.checks_passed===C.checks_passed&&R.checks_failed===0&&C.checks_failed===0);
 check("report/findings",R.findings.length===18&&R.findings_count===18&&R.blockers.length===0);
 check("report/whole-read",R.whole_source_and_audit_read&&R.complete_public_proofs_read&&R.private_theorem_bodies_read);
 check("report/declarations",R.declaration_count===39&&R.private_declaration_count===33&&R.public_declaration_count===6);
 check("report/donor-role-disclosure",R.literal_helper_bindings.count===21&&R.reviewer_qualification.current_new_source_author===false&&R.reviewer_qualification.prior_participation[0].role.includes("Earlier source author"));
 check("report/accepted-imports-only",R.dependencies.direct_imports.length===1&&R.dependencies.pending_module_imports.length===0&&R.dependencies.donor_module_is_not_imported===true);
 check("report/no-source-change",R.source_changed===false&&R.reviewer_source_correction_requested===false&&R.reviewer_only_corrections.length===0);
 check("report/native-pending",R.native_acceptance===false&&R.lean_parse_verified===false&&R.kernel_verified===false&&R.observed_axioms===null&&R.axiom_output_observed===false);
 check("report/author-count-separate",R.author_checks_attributed.passed===162&&R.author_checks_attributed.reexecuted===false&&R.author_checker_executions===0);
 check("report/scalar-evidence-separate",R.retained_scalar_diagnostics_attributed.reexecuted===false&&R.retained_scalar_census_executions===0);
 check("report/complete-reference-count",R.whole_ordinary_reference_count===Object.keys(I.references).length&&R.whole_ordinary_reference_bytes===Object.values(I.references).reduce((n,r)=>n+r.bytes,0));
 check("report/mathematical-review-pin",eq(R.mathematical_review_pin,H(F["MATHEMATICAL_REVIEW.md"])));
 check("report/qualification-pin",eq(R.reviewer_qualification_pin,H(F["REVIEWER_QUALIFICATION.json"])));
 for(const k of ["lean_compiler_executions","native_processes","accepted_proof_replays","author_checker_executions","retained_scalar_census_executions","new_graph_census","original_requests","original_log_reads","original_parser_invocations","archive_requests","opaque_body_reads","ref_mutations","workflow_mutations"])check("report/zero-"+k,R[k]===0);
 check("report/main-zero-audit-six-axiom-requests",R.source_axiom_commands.length===0&&eq(R.audit_axiom_commands,A.endpoints.map(ep=>"#print axioms "+ep)));
 check("report/native-adapter-qualification",R.native_diagnostic_qualification.includes("print adapter")&&R.residual_obligations.some(x=>x.includes("print-only")));
 check("report/foundation-ordinary-blob-match",R.additional_ordinary_foundation_blob_read.git_blob===H(JSON.parse(B.author_inputs).foundation).git_blob);
 return {schema:"p196-nine-fourteen-one-three-standard-report-contract-checks-v1",checks_passed:rows.filter(x=>x.passed).length,checks_failed:rows.filter(x=>!x.passed).length,checks:rows};
}

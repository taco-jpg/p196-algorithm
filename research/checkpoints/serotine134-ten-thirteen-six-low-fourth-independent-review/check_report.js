function checkLowFourthReport(R,C,I,H,math,qualification){
 const checks=[],check=(name,pass)=>checks.push({name,pass:!!pass}),eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
 check("required standard schema",R.schema==="p196-independent-source-api-review-v1");
 check("required source-only admission status",R.status==="SOURCE_API_PASS_NATIVE_PENDING");
 check("exact reviewed current source",R.reviewed_commit===I.source_core&&R.source_core_tree===I.source_tree);
 check("actual author final",R.author_packet_final===I.author_final);
 check("exact module",R.module===I.module);
 check("source representation",R.source_review_representation==="standard-endpoint-maps-trimmed");
 for(const w of ["source","audit"]){const p=I.references[w];check(w+" origin commit string",typeof R[w+"_origin_commit"]==="string"&&R[w+"_origin_commit"]===p.commit);check(w+" origin path string",typeof R[w+"_origin_path"]==="string"&&R[w+"_origin_path"]===p.path);check(w+" origin alias",eq(R[w+"_origin"],{commit:p.commit,path:p.path}));check(w+" full source pin",eq(R[w],p));}
 check("exact one full endpoint",R.full_type_count===1&&R.full_endpoint_count===1&&eq(R.endpoints,C.endpoints));
 check("numeric imported endpoint count",typeof R.explicit_imported_types==="number"&&R.explicit_imported_types===1);
 for(const f of ["raw_public_types","raw_expanded_types"])check("complete "+f,eq(R[f],C.raw_public_types));
 for(const f of ["full_public_types","full_expanded_types"])check("complete "+f,eq(R[f],C.full_public_types));
 check("literal expanded imported type",R.full_expanded_audit_matches_public_type_byte_for_byte===true);
 check("caller orders",eq(R.argument_order,C.argument_order));
 check("caller counts",eq(R.explicit_argument_counts,C.explicit_argument_counts));
 for(const ep of C.endpoints){check("whole raw pin",eq(R.raw_public_type_pins[ep],H(C.raw_public_types[ep]))&&eq(R.raw_expanded_type_pins[ep],H(C.raw_public_types[ep])));check("whole raw byte/char lengths",R.complete_raw_type_bytes[ep]===277&&R.complete_raw_type_characters[ep]===269);check("whole trimmed byte length",R.complete_trimmed_type_bytes[ep]===271);check("resolved source diagnostic",eq(R.source_axiom_resolved_endpoints,[ep])&&R.source_axiom_namespace===I.module);check("complete audit diagnostic",eq(R.audit_axiom_commands,["#print axioms "+ep]));}
 check("fresh source checks",R.checks_passed===C.checks_passed&&R.checks_failed===0&&C.checks_failed===0);
 check("fifteen full findings",R.findings_count===15&&R.findings.length===15&&R.findings.every(f=>f.subject&&f.conclusion));
 check("no current blocker",R.blockers.length===0&&R.reviewer_source_correction_requested===false&&R.source_changed===false);
 check("whole source/proof/API coverage",R.whole_source_and_audit_read&&R.private_theorem_bodies_read&&R.complete_public_proof_read);
 check("whole34 declarations",R.declaration_count===34&&R.private_declaration_count===33&&R.public_declaration_count===1);
 check("prior donor authorship explicit",R.reviewer_qualification.reviewer_is_source_author===false&&R.reviewer_qualification.prior_donor_participation===true&&R.reviewer!==R.source_author);
 check("27 complete literal declarations",R.literal_helper_bindings.length===27&&R.literal_helper_bindings.every(x=>x.current_literal===true&&x.source_commit===I.references.donor_source.commit));
 check("same full reviewer qualification",eq(R.reviewer_qualification,qualification));
 check("qualification pin",eq(R.reviewer_qualification_pin,H(JSON.stringify(qualification,null,2)+"\n")));
 check("mathematical review pin",eq(R.mathematical_review_pin,H(math)));
 check("two accepted direct imports only",R.dependencies.dependencies.length===2&&R.immediate_dependency_genuine_scopes_complete===true);
 check("author53 attributed without execution",R.author_checks_attributed.source_checks===53&&R.author_checks_attributed.rerun===false&&R.author_checker_executions===0);
 check("saved scalar diagnostic not replayed",R.retained_scalar_diagnostics_attributed.cases===12&&R.retained_scalar_diagnostics_attributed.rerun===false&&R.retained_scalar_census_executions===0);
 check("two reviewer-only corrections disclosed",R.reviewer_only_corrections.length===2&&R.reviewer_only_corrections.every(x=>x.source_changed===false));
 check("whole ordinary inputs",R.whole_ordinary_reference_count===13&&R.whole_ordinary_reference_bytes===I.ordinary_reference_bytes&&R.whole_actual_metadata_records===7);
 check("actual source leaves bound",R.actual_source_and_audit_leaves_verified&&R.actual_publication_metadata_bound);
 check("no native or observed axiom acceptance",R.native_acceptance===false&&R.lean_parse_verified===false&&R.observed_axioms===null);
 for(const k of ["lean_compiler_executions","native_processes","accepted_proof_replays","new_graph_census","original_requests","original_log_reads","archive_requests","opaque_body_reads","ref_mutations","workflow_mutations"])check("zero "+k,R[k]===0);
 return{schema:"p196-low-fourth-current-review-contract-checks-v1",checks_passed:checks.filter(x=>x.pass).length,checks_failed:checks.filter(x=>!x.pass).length,checks};
}

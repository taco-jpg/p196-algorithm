function checkSixThirteenSelectedReport(r,I,c,f,H,U){
 const out=[],C=(name,pass)=>out.push({name,pass:!!pass}),same=U.same,api=JSON.parse(I.author_documents["API_BINDINGS.json"].content),ep=api.endpoints[0];
 C("standard native-compatible source review schema",r.schema==="p196-independent-source-api-review-v1");
 C("source pass and pending native status",r.status==="SOURCE_API_PASS_NATIVE_PENDING"&&r.native_acceptance===false&&r.lean_parse_verified===false);
 C("current paired reviewed identity",r.reviewed_commit===I.identity.pair&&r.source_commit===I.identity.pair&&r.audit_commit===I.identity.pair);
 C("current documentary binding and absent standalone final",r.reviewed_author_documents===I.identity.binding&&r.reviewed_author_final===null);
 C("complete module and endpoint",r.module===api.module&&same(r.endpoints,[ep]));
 for(const key of ["source","audit"]){const p=H(I[key].content);C(key+" full origin",r[key].commit===I.identity.pair&&r[key].path===I[key].path);C(key+" whole bytes SHA Git",r[key].bytes===p.bytes&&r[key].sha256===p.sha256&&r[key].git_blob===p.git_blob&&r[key].git_blob_sha1===p.git_blob);}
 for(const key of ["raw_public_types","raw_expanded_types","full_public_types","full_expanded_types"])C("exact complete "+key,same(r[key],c[key]));
 C("literal full type equality flags",r.full_expanded_audit_matches_public_type_byte_for_byte===true&&r.raw_public_and_audit_byte_identical===true);
 C("full1 count",r.full_type_count===1&&r.explicit_imported_types===1);
 C("all nine exact callers",same(r.argument_order,c.argument_order)&&same(r.explicit_argument_counts,c.explicit_argument_counts)&&r.explicit_argument_counts[ep]===9);
 C("raw1428 trimmed1422",r.raw_type_bytes===1428&&r.trimmed_type_bytes===1422);
 C("two exact direct imports",same(r.direct_imports,api.imports)&&same(r.imports,api.imports)&&r.imports.length===2);
 C("current executed check totals",r.checks_passed===c.checks_passed&&r.checks_failed===c.checks_failed&&c.checks_failed===0);
 C("complete manual mathematical findings",same(r.mathematical_findings,f)&&r.mathematical_findings_count===f.length&&f.length===16);
 C("no source blockers or modifications",r.blockers.length===0&&r.source_corrections_requested.length===0&&r.source_changed===false&&r.audit_changed===false);
 C("both actual files fully read",r.source_read_completely===true&&r.audit_read_completely===true);
 C("audit namespace check explicit",r.audit_importer_scope_checked===true&&same(r.audit_required_namespaces,["DecimalDigits","FoldedDecimal","Lychrel196"]));
 C("expected axioms distinct from unobserved native result",same(r.expected_allowed_axioms,["propext","Classical.choice","Quot.sound"])&&r.observed_native_axioms===null);

 C("source author and genuine reviewer separated",r.source_author==="R134"&&r.reviewer==="Incoming");
 C("prior Root and Incoming contributions disclosed",r.independence_disclosure.root_shared_outline===true&&r.independence_disclosure.reviewer_prior_role===I.reviewer_prior_role);
 C("author81 attributed without current-count accumulation",r.author_checks.attributed_passed===81&&r.author_checks.attributed_failed===0&&r.author_checks.current_reviewer_does_not_add_author_checks_to_fresh_count===true);
 C("provider native and object custody remain pending",r.dependencies.both_provider_native_acceptance===false&&r.dependencies.portable_provider_objects==="PENDING"&&r.dependencies.consumer_native_acceptance===false);
 C("actual source and binding parent vectors",same(r.candidate_documentation.actual_source_core_parents,I.metadata.source.parents.map(x=>x.sha))&&r.candidate_documentation.actual_binding_parent===I.identity.pair);
 C("unpublished receipt is qualified and pinned",r.candidate_documentation.prepared_author_receipt.commit===null&&r.candidate_documentation.prepared_author_receipt.bytes===39736&&r.candidate_documentation.standalone_author_final===null);
 C("full receiving-publication plan preserved",same(r.publication_plan,I.publication_qualification));
 C("no private provider copies or new scalar diagnostics",r.private_provider_proof_copies===0&&r.new_scalar_diagnostics===0&&r.scalar_census_invocations===0);
 C("all restricted executions remain zero",["accepted_proof_reexecutions","native_actions","original_endpoint_actions","original_log_requests","binary_reads","ref_mutations","intake_actions"].every(k=>r[k]===0));
 C("fixed FIVE remains unchanged",r.current_native_cohort_modified===false);
 C("P196 remains undecided",r.original196_status==="UNDECIDED"&&r.P196_status==="UNDECIDED");
 return{schema:"p196-six-thirteen-selected-report-contract-v1",checks:out,checks_passed:out.filter(x=>x.pass).length,checks_failed:out.filter(x=>!x.pass).length};
}

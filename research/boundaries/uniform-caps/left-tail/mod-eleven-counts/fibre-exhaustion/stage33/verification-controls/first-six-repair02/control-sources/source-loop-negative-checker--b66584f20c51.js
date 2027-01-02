function firstSixRepair02NegativeChecks(base,run,hash) {
 const clone=x=>JSON.parse(JSON.stringify(x)),tests=[];
 function add(name,target,topic,condition,mutate){const x=clone(base);mutate(x);const out=run(x,hash);const hit=out.failed.find(c=>c.target===target&&c.topic===topic&&c.name===condition);tests.push({name,target,expected_topic:topic,expected_condition:condition,rejected:!!hit,failed_predicate_count:out.failed.length});}
 const t=x=>x.catalog.sources[0];
 for(let i=0;i<5;i++){
  add("restore_original_final_directive_LF_"+(i+1),i+1,"audit_gate","literal_directives",x=>{x.catalog.sources[i].literal_audit_directives[x.catalog.sources[i].literal_audit_directives.length-1]+="\n";});
  add("restore_original_final_binding_LF_"+(i+1),i+1,"paired_metadata","binding_source_directives",x=>{x.catalog.sources[i].audit_bindings[x.catalog.sources[i].audit_bindings.length-1].source_directive+="\n";});
 }
 add("wrong_ordered_source_audits",1,"source_spec","ordered_audits",x=>t(x).exact_ordered_audit_names.reverse());
 add("changed_source_scope",1,"source_spec","verification_scope",x=>t(x).verification_scope="CHANGED");
 add("changed_source_claim",1,"source_spec","proof_claim",x=>t(x).proof_claim="CHANGED");
 add("unexpected_original_sequence",1,"source_spec","original_catalog_sequence",x=>t(x).original_catalog_sequence=1);
 add("wrong_topological_sequence",1,"source_spec","full_topological_sequence",x=>t(x).full_topological_sequence=2);
 add("changed_source_bytes",1,"source_identity","full_source_bytes",x=>t(x).full_source_utf8+="\n");
 add("changed_source_path",1,"imports","relative_source",x=>t(x).relative_source="P196/Wrong.lean");
 add("future_or_missing_import",1,"imports","earlier_exact_dependency",x=>t(x).imports.push("P196.UnknownFuture"));
 add("wrong_literal_imports",1,"imports","literal_import_lines",x=>t(x).full_source_utf8="import P196.UnknownFuture\n"+t(x).full_source_utf8);
 add("wrong_literal_audit_count",1,"audit_gate","literal_count",x=>t(x).full_source_utf8+="\n#print axioms unexpected\n");
 add("wrong_expected_inline_count",1,"audit_gate","expected_inline_count",x=>t(x).expected_audit_count++);
 add("wrong_expected_imported_count",1,"audit_gate","expected_imported_count",x=>t(x).expected_imported_audit_count++);
 add("wrong_imported_name_order",1,"audit_gate","ordered_imported_names",x=>t(x).exact_ordered_imported_audit_names.reverse());
 add("unexpected_imported_api",1,"audit_gate","imported_api_empty",x=>t(x).imported_api_bindings.push({unexpected:true}));
 add("unexpected_imported_type_name",1,"audit_gate","imported_type_names",x=>t(x).imported_type_check_names.push(t(x).audit_bindings[0].qualified_name));
 add("missing_audit_binding",1,"audit_gate","bindings_count",x=>t(x).audit_bindings.pop());
 add("nonpublic_binding",1,"audit_gate","all_public",x=>t(x).audit_bindings[0].declaration_visibility="unresolved");
 add("protected_source",1,"protection","not_protected",x=>x.manifest.never_enter_source_ids.push(t(x).source_identity.git_blob));
 add("recorded_source_hash",1,"protection","not_in_snapshots",x=>x.snapshots.original_providers528.extra_for_negative_test=t(x).source_identity.git_blob);
 add("recorded_source_sha",1,"protection","not_in_snapshots",x=>x.snapshots.original_retiming628.extra_for_negative_test=t(x).source_identity.sha256);
 add("unsupported_imported_identifier",1,"builder","binding0.identifier",x=>t(x).audit_bindings[0].user_qualified_name="not a name");
 add("wrong_resolved_imported_name",1,"builder","binding0.resolved_name",x=>t(x).audit_bindings[0].qualified_name+="Changed");
 add("changed_imported_driver_text",1,"builder","exact_reviewed_driver_text",x=>t(x).imported_audit_source_utf8+="\n");
 add("changed_imported_driver_hash",1,"builder","exact_reviewed_driver_identity",x=>t(x).imported_audit_source_identity.sha256="0".repeat(64));
 add("forbidden_native_decide_token",1,"source_forbidden","no_forbidden_construct",x=>t(x).full_source_utf8+="\n-- native_decide\n");
 add("unplanned_eval_command",1,"source_forbidden","no_unplanned_command",x=>t(x).full_source_utf8+="\n#eval 0\n");
 add("unplanned_reduce_command",1,"source_forbidden","no_unplanned_command",x=>t(x).full_source_utf8+="\n#reduce Nat.zero\n");
 add("unplanned_check_command",1,"source_forbidden","no_unplanned_command",x=>t(x).full_source_utf8+="\n#check Nat\n");
 add("changed_selected_edge",0,"post_loop","exact_five_edges",x=>x.catalog.selected_target_dependencies[0].provider_index=3);
 add("changed_audit_vector",0,"post_loop","audit_vector",x=>x.catalog.audit_vector[0]++);
 add("changed_flat_inline_order",0,"post_loop","flat_inline_audits",x=>x.catalog.ordered_inline_audits.reverse());
 add("changed_flat_imported_order",0,"post_loop","flat_imported_audits",x=>x.catalog.ordered_imported_audits.reverse());
 add("weakened_parent_gate",0,"post_loop","same_run_parent_policy",x=>x.manifest.fresh_dependency_policy="UNCONDITIONAL");
 return {schema:"P196_FIRST_SIX_REPAIR02_SOURCE_LOOP_NEGATIVE_CHECKS_V1",fixture_count:tests.length,all_rejected:tests.every(t=>t.rejected),fixtures:tests,qualification:"Synthetic metadata/source fixtures only. These tests evaluate the unchanged predicates; no fixture changes any operative source, catalog, controller or authority."};
}

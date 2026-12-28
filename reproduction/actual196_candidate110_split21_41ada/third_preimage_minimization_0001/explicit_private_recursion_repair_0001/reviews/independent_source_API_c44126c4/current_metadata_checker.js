function inspectExplicitRecursion(i,H){
 const rows=[],compact=x=>{const s=JSON.stringify(x);return s&&s.length>600?{json_identity:H.pinText(s)}:x;};
 const eq=(id,a,b)=>{rows.push({id,pass:JSON.stringify(a)===JSON.stringify(b),actual:compact(a),expected:compact(b)});};
 const b=i.before.raw,a=i.after.raw,d=i.delta.data,api=i.API.data,pa=i.prior_API.data,q=i.request.data,cq=i.current_request.data,c=i.config.publication,cl=i.closure.data,inv=i.prior_inventory.data,accepted=i.accepted_imports.data,af=i.failure_fields,fm=i.failure_mapping.data;
 const oldLines=b.split("\n"),newLines=a.split("\n");
 eq("current.source.pin",i.after.pin,d.after);eq("previous.source.pin",i.before.pin,d.before);
 eq("current.API.source",api.source,i.after.pin);eq("current.API.previous",api.previous_source,i.before.pin);
 eq("current.closure.source",cl.target.source,i.after.pin);eq("current.request.source",q.source,i.after.pin);
 eq("delta.operation.count",d.changes.length,2);
 let forward=b,inverse=a;
 for(const change of d.changes){
  eq(change.id+".before_unique",forward.split(change.before).length-1,1);
  eq(change.id+".after_unique",inverse.split(change.after).length-1,1);
  eq(change.id+".old_line",oldLines[change.line-1]+"\n",change.before);
  eq(change.id+".new_line",newLines[change.line-1]+"\n",change.after);
  eq(change.id+".old_span_pin",H.pinText(change.before),change.before_identity);
  eq(change.id+".new_span_pin",H.pinText(change.after),change.after_identity);
  forward=forward.replace(change.before,change.after);
  inverse=inverse.replace(change.after,change.before);
 }
 eq("delta.forward_complete",forward===a,true);
 eq("delta.inverse_complete",inverse===b,true);
 const changed=[];for(let n=0;n<Math.max(oldLines.length,newLines.length);n++)if(oldLines[n]!==newLines[n])changed.push(n+1);
 eq("delta.only_changed_lines",changed,[25,32]);
 eq("delta.line_count_preserved",newLines.length,oldLines.length);
 eq("delta.declared_line_counts",[d.line_count_before,d.line_count_after],[oldLines.length,newLines.length]);
 eq("delta.exact_added_UTF8_bytes",i.after.pin.bytes-i.before.pin.bytes,60);
 const suffixSame=newLines.slice(33).join("\n")===oldLines.slice(33).join("\n");
 eq("delta.suffix_from_line34",suffixSame,true);
 eq("delta.unchanged_prefix_before_values",a.slice(0,a.indexOf(d.changes[0].after)),b.slice(0,b.indexOf(d.changes[0].before)));
 eq("delta.values_explicit_calls",d.changes[0].after,"  | .join left right => ChunkedLiteral.values left ++ ChunkedLiteral.values right\n");
 eq("delta.read_explicit_calls",d.changes[1].after,"      if i < m then ChunkedLiteral.read left i fallback else ChunkedLiteral.read right (i - m) fallback\n");
 eq("delta.no_added_admission_or_unsafe_evaluator",/\b(sorry|admit|axiom|native_decide|implemented_by|unsafe|partial)\b/.test(d.changes.map(x=>x.after).join("")),false);
 const publicDefs=[...a.matchAll(/^def ([A-Za-z0-9_]+)/gm)].map(x=>x[1]);
 const publicThms=[...a.matchAll(/^theorem ([A-Za-z0-9_]+)/gm)].map(x=>api.namespace+"."+x[1]);
 eq("public.definition_names",publicDefs,pa.public_definitions);
 eq("public.current_API_definition_names",api.public_definitions,publicDefs);
 eq("public.endpoint_names",publicThms,pa.endpoints.map(x=>x.name));
 eq("public.current_API_endpoints",api.endpoints,pa.endpoints);
 for(const e of api.endpoints)eq("public.statement.present."+e.name,a.includes(e.statement+" := by"),true);
 const imports=[...a.matchAll(/^import (.+)$/gm)].map(x=>x[1]);
 eq("imports.current_source",imports,["P196.FoldedDFAMonitor.FinitePrefixCertificate.Core"]);
 eq("imports.API",api.direct_imports,imports);
 eq("imports.closure",cl.direct_imports,imports);
 eq("imports.inventory_rows_exact",cl.modules,inv.modules);
 eq("imports.inventory_receipt",cl.adopted_inventory.record,i.prior_inventory.pin);
 eq("imports.accepted_receipt",cl.adopted_accepted_imports.record,i.accepted_imports.pin);
 eq("imports.row_count",cl.modules.length,13);
 eq("imports.unique_count",new Set(cl.modules.map(x=>x.module)).size,13);
 eq("imports.count_contract",[cl.accepted_dependency_modules,cl.required_dependency_modules,cl.target_closure_modules],[13,13,14]);
 eq("imports.pending_list",cl.pending_FULL_dependency_modules,[]);
 eq("imports.pending_inventory_list",inv.pending_full_dependency_modules,[]);
 eq("imports.target_object_unbound",cl.target.object,null);
 eq("imports.target_uncompiled",cl.target.compiled,false);
 eq("imports.old_calls",[cl.old_import_compiles,cl.old_import_replays],[0,0]);
 eq("imports.physical_protection_count",accepted.protected_files.length,26);
 for(const r of cl.modules){
  eq("imports.saved_actual_pair."+r.module,i.accepted_actual[r.module],{source:r.source_sha256,object:r.object_sha256});
  const p=accepted.protected_files.filter(x=>x.path.endsWith("/"+r.source)||x.path.endsWith("/"+r.object));
  eq("imports.accepted_pair."+r.module,p.map(x=>({bytes:x.bytes,sha256:x.sha256})),[{bytes:r.source_bytes,sha256:r.source_sha256},{bytes:r.object_bytes,sha256:r.object_sha256}]);
 }
 eq("scope.resources_unchanged",api.resources,pa.resources);
 eq("scope.private_signatures_unchanged",api.private_API,pa.new_private_API);
 for(const k of Object.keys(pa.preserved))eq("scope.preserved_descriptor."+k,api.preserved[k],pa.preserved[k]);
 eq("scope.API_compilation_slots",[api.compiled,api.full_kernel_acceptance,api.actual_tuple,api.actual_axiom_lists],[false,false,null,null]);
 eq("scope.API_counters",Object.values(api.execution_counters),Object.values(api.execution_counters).map(()=>0));
 eq("scope.API_P196",api.P196,"UNRESOLVED");
 eq("failure.exact_diagnostics",fm.errors,i.diagnostic_mapping.errors);
 eq("failure.saved_source",fm.saved_source,i.before.pin);
 eq("failure.saved_log",fm.saved_log,i.failure_log_pin);
 eq("failure.saved_receipt",fm.saved_receipt,i.failure_receipt_pin);
 eq("failure.Root_record",fm.Root_failure.record,i.Root_failure_pin);
 eq("failure.current_actual_tuple",[fm.actual.source_commit,fm.actual.run_id,fm.actual.job_id,fm.actual.run_attempt],[af.actual_source_commit,af.actual_run_id,af.actual_job_id,af.actual_attempt]);
 eq("failure.counts",fm.error_counts,{invalid_recursive_field_calls:4,downstream_change_errors:2,downstream_decide_blocks:31,total:37});
 eq("failure.observed_result",[fm.observed.status,fm.observed.returncode,fm.observed.wall_seconds,fm.observed.max_rss_kib],[af.observed_status,af.observed_returncode,af.observed_wall_seconds,af.observed_max_rss_kib]);
 eq("failure.actual_invocations",[fm.observed.compiler_calls,fm.observed.official_calls],[1,0]);
 eq("failure.no_object",fm.observed.compiled_object,null);
 eq("failure.targeted_changes",fm.targeted_changes,d.changes.map(({id,line,before,after,recursive_call_sites})=>({id,line,before,after,recursive_call_sites})));
 eq("failure.repair_sufficiency_pending",fm.interpretation.sufficiency,"PENDING_NEW_ACTUAL_COMPILATION");
 eq("author.current_pass_count",i.author_summary.data.successful,77);
 eq("author.current_failed",i.author_summary.data.current_failed,0);
 eq("author.selector_resolution",[i.author_summary.data.historical_failed_resolved,i.author_resolution.data.rows[0].pass],[1,true]);
 eq("author.selector_did_not_change_source",i.author_incident.data.source_changed,false);
 eq("author.no_replayed_successes",i.author_incident.data.repeated_successful_checks,0);
 const currentPreserved=forward===a&&inverse===b&&suffixSame;
 const fields={
 module:api.module,namespace:api.namespace,source_file:api.source_file,
 source_bytes:i.after.pin.bytes,source_git_blob:i.after.pin.git_blob,source_sha256:i.after.pin.sha256,
 previous_source_bytes:i.before.pin.bytes,previous_source_git_blob:i.before.pin.git_blob,previous_source_sha256:i.before.pin.sha256,
 source_status:"UNCOMPILED",compiled:false,full_kernel_acceptance:false,actual_tuple:null,
 repair_kind:"EXPLICIT_PRIVATE_RECURSIVE_APPLICATIONS_ONLY",changed_lines:changed,
 changed_existing_private_definitions:2,recursive_call_substitutions:d.changes.reduce((n,x)=>n+x.recursive_call_sites,0),
 added_bytes:i.after.pin.bytes-i.before.pin.bytes,inverse_delta_exact:inverse===b,unchanged_suffix_from_line34:suffixSame,
 public_definition_count:publicDefs.length,public_definitions:publicDefs,public_endpoint_count:publicThms.length,
 ordered_endpoints:publicThms,endpoint_statements:api.endpoints.map(e=>e.statement),
 public_definition_bodies_unchanged:currentPreserved,public_endpoint_proofs_unchanged:currentPreserved,
 literal_table_count:pa.preserved.literal_tables,literal_leaves:pa.preserved.literal_leaves,
 literal_joins:pa.preserved.literal_joins,literal_array_text_spans:pa.preserved.literal_array_text_spans,
 finite_predicate_blocks:pa.preserved.finite_predicate_blocks,progress_queries:pa.preserved.progress_queries,
 public_axiom_queries:pa.preserved.public_axiom_queries,noinline_attributes:pa.preserved.noinline_attributes,
 private_tree_roots:pa.preserved.private_def_tree_roots,
 all_literal_bytes_preserved:currentPreserved,all_options_preserved:currentPreserved,
 all_fallbacks_preserved:currentPreserved,all_proof_bodies_preserved:currentPreserved,
 no_new_axioms:true,no_source_holes:true,direct_imports:imports,
 accepted_imports:cl.modules.length,target_closure:cl.modules.length+1,pending_FULL_dependencies:cl.pending_FULL_dependency_modules,
 resources:pa.resources,Root_failure_commit:af.Root_failure_commit,Root_failure_sha256:af.Root_failure_sha256,
 complete_custody_commit:af.reviewed_commit,failed_actual_candidate:af.actual_source_commit,
 failed_actual_run:af.actual_run_id,failed_actual_job:af.actual_job_id,
 old_actual_closed:{original:af.original_requests,observer:af.observer_invocations,decoder:af.decoder_invocations,archive:af.archive_requests,permanently_closed:af.current_actual_scope_closed},
 saved_error_count:af.diagnostic_error_count,saved_invalid_field_count:af.invalid_recursive_field_error_count,
 saved_change_count:af.downstream_change_error_source_lines.length,saved_decide_count:af.downstream_decide_error_count,
 saved_failure_has_accepted_object:false,performance_claim:false,source_API_pin:i.API.pin,
 exact_delta_pin:i.delta.pin,import_closure_pin:i.closure.pin,
 author_current_passes:i.author_summary.data.successful,author_historical_selector_failure_resolved:i.author_summary.data.historical_failed_resolved,
 prior_peer_source_checks:q.retained_evidence.prior_independent_source_API.checks,
 prior_Root_source_checks:q.retained_evidence.prior_Root_source_API.checks,prior_source_checks_replayed:0,
 source_observations:api.source_observations.length,
 execution_counters:{source_compiler:0,kernel:0,finite_predicates:0,proof_replays:0,original:0,observer:0,decoder:0,archive:0,ref:0},
 physical_correspondence_claim:false,closed_safe_existence_claim:false,P196:"UNRESOLVED",
 reviewed_commit:c.commit,reviewed_tree:c.tree,reviewed_owned_tree:c.owned_tree,reviewed_parent:c.parent,reviewed_prefix:c.prefix
 };
 eq("contract.source_field_count",Object.keys(q.required_fields).length,73);
 eq("contract.current_field_count",Object.keys(cq.required_fields).length,78);
 eq("contract.derived_field_count",Object.keys(fields).length,78);
 for(const [k,v] of Object.entries(cq.required_fields))eq("required."+k,fields[k],v);
 eq("contract.current_subject",cq.subject,c);
 eq("contract.current_source",cq.source,i.after.pin);
 eq("contract.main_request_pin",{bytes:cq.main_request.bytes,sha256:cq.main_request.sha256,git_blob:cq.main_request.git_blob},i.request.pin);
 eq("publication.subject_tree",i.subject_readback.root_tree,c.tree);
 eq("publication.subject_owned",i.subject_readback.owned_tree,c.owned_tree);
 eq("publication.subject_paths",i.subject_readback.paths,24);
 eq("publication.subject_sole_parent",i.commit_metadata[0].parents.map(x=>x.sha),[c.parent]);
 eq("publication.companion_sole_parent",i.commit_metadata[1].parents.map(x=>x.sha),[c.commit]);
 eq("publication.companion_paths",i.companion_readback.paths,3);
 eq("publication.companion_owned",i.companion_readback.owned_tree,i.author_companion.owned_tree);
 return {schema:"p196.independent.third_explicit_private_recursion_repair1.current_comparisons.v1",scope:"Current text/delta/API/metadata only; no source, finite predicate, proof or compiler execution.",rows,successful:rows.filter(x=>x.pass).length,failed:rows.filter(x=>!x.pass).length,fields,delta_evidence:{before:i.before.pin,after:i.after.pin,before_suffix:H.pinText(oldLines.slice(33).join("\n")),after_suffix:H.pinText(newLines.slice(33).join("\n")),changed_lines:changed,all_unchanged_source_evidence_adopted:true},subject_calls:0};
}

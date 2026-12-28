"use strict";
const rows = [];
const norm = x => Array.isArray(x) ? x.map(norm) : x && typeof x==="object" ? Object.fromEntries(Object.keys(x).sort().map(k=>[k,norm(x[k])])) : x;
const compact = x => typeof x==="string" && x.length>220 ? {utf8_text_pin:H.pinText(x)} : x;
const eq = (id, actual, expected) => {const pass=JSON.stringify(norm(actual))===JSON.stringify(norm(expected)); rows.push({id,pass,actual:compact(actual),expected:compact(expected)});return pass;};
const truth = (id,v) => eq(id,!!v,true);
const get = k => I[k];
const cfg=get("config"), src=get("source").raw, old=get("before").raw, api=get("API").data, prior=get("file:history/source_API_1570356.json").data, delta=get("delta").data, req=get("current_request").data, m=get("file:source_manifest.json").data, fm=get("file:actual_failure_mapping.json").data, rf=get("file:history/Root_actual_failure_1570356.json").data;
for(const k of ["source","before","generic","request","API","delta","Core","handoff","current_request","author_readback","file:source_manifest.json","file:actual_failure_mapping.json","file:history/Root_actual_failure_1570356.json","file:history/source_API_1570356.json","file:static_source_checks.json","file:history/unexecuted_binder_cleanup.json"]) eq("raw_identity:"+k,H.pinText(get(k).raw),get(k).pin);
const cm=get("meta:commit"), cc=get("meta:companion_commit");
eq("main_commit_tuple",{commit:cm.sha,tree:cm.tree.sha,parents:cm.parents.map(x=>x.sha)},{commit:cfg.commit,tree:cfg.tree,parents:[cfg.parent]});
eq("companion_commit_tuple",{commit:cc.sha,tree:cc.tree.sha,parents:cc.parents.map(x=>x.sha)},{commit:cfg.companion.commit,tree:cfg.companion.tree,parents:[cfg.commit]});
eq("manifest_parent_prefix",{parent:m.parent,tree:m.base_tree,prefix:m.prefix},{parent:cfg.parent,tree:api.actual_failure_adoption.tree,prefix:cfg.prefix});
const expectedRows=[...m.files,{path:"source_manifest.json",mode:"100644",...get("file:source_manifest.json").pin}];
const tree=get("meta:owned_tree");
eq("main_owned_tree_digest",T(expectedRows,H).tree,cfg.owned_tree);
eq("main_owned_tree_response",{sha:tree.sha,truncated:tree.truncated},{sha:cfg.owned_tree,truncated:false});
eq("main_complete_path_set",tree.tree.filter(x=>x.type==="blob").map(x=>x.path).sort(),expectedRows.map(x=>x.path).sort());
for(const r of expectedRows){const a=tree.tree.find(x=>x.path===r.path);eq("main_path:"+r.path,a&&{type:a.type,mode:a.mode,sha:a.sha,size:a.size},{type:"blob",mode:r.mode,sha:r.git_blob,size:r.bytes});}
const chain=get("author_readback").data.main.chain;
eq("main_chain_path_names",chain.map(x=>x.name).join("/"),cfg.prefix);
eq("main_chain_end",chain.at(-1).next,cfg.owned_tree);
for(let i=0;i<chain.length;i++){const r=chain[i], t=get("meta:main_chain:"+r.tree),e=t.tree.find(x=>x.path===r.name);eq("main_chain:"+i,{sha:t.sha,digest:oneTree(t.tree,H),next:e?.sha,type:e?.type,previous:i?chain[i-1].next:cfg.tree},{sha:r.tree,digest:r.tree,next:r.next,type:"tree",previous:r.tree});}
const cchain=get("companion_chain");
eq("companion_chain_path_names",cchain.map(x=>x.name).join("/"),cfg.companion.prefix);
eq("companion_chain_end",cchain.at(-1).next,cfg.companion.owned_tree);
for(let i=0;i<cchain.length;i++){const r=cchain[i],t=i===0?get("meta:companion_root"):get("meta:companion_chain:"+r.tree),e=t.tree.find(x=>x.path===r.name);eq("companion_chain:"+i,{sha:t.sha,digest:oneTree(t.tree,H),next:e?.sha,type:e?.type,previous:i?cchain[i-1].next:cfg.companion.tree},{sha:r.tree,digest:r.tree,next:r.next,type:"tree",previous:r.tree});}
const compRows=[["HANDOFF.json","handoff"],["current_review_request.json","current_request"],["publication_readback.json","author_readback"]].map(([path,key])=>({path,mode:"100644",...get(key).pin}));
const ct=get("meta:companion_owned");
eq("companion_owned_tree_digest",T(compRows,H).tree,cfg.companion.owned_tree);
eq("companion_complete_path_set",ct.tree.filter(x=>x.type==="blob").map(x=>x.path).sort(),compRows.map(x=>x.path).sort());
for(const r of compRows){const a=ct.tree.find(x=>x.path===r.path);eq("companion_path:"+r.path,a&&{type:a.type,mode:a.mode,sha:a.sha,size:a.size},{type:"blob",mode:r.mode,sha:r.git_blob,size:r.bytes});}
eq("single_delta_operation",delta.operations.length,1);
const op=delta.operations[0], offset=old.indexOf(op.from);
eq("delta_kind",op.kind,"replace_exactly_once");
eq("before_occurrences",old.split(op.from).length-1,1);
eq("after_occurrences",src.split(op.to).length-1,1);
eq("declared_offset",offset,op.offset_utf16);
eq("before_span_pin",H.pinText(op.from),op.before_span);
eq("after_span_pin",H.pinText(op.to),op.after_span);
eq("forward_exact",old.slice(0,offset)+op.to+old.slice(offset+op.from.length),src);
eq("inverse_exact",src.replace(op.to,op.from),old);
eq("unchanged_prefix",src.slice(0,offset),old.slice(0,offset));
eq("unchanged_suffix",src.slice(offset+op.to.length),old.slice(offset+op.from.length));
eq("delta_before_pin",delta.before,get("before").pin);
eq("delta_after_pin",delta.after,get("source").pin);
const imports=x=>[...x.matchAll(/^import ([^\r\n]+)/gm)].map(x=>x[1]);
eq("direct_import_exact",imports(src),api.direct_imports);
eq("old_import_unchanged",imports(src),imports(old));
eq("accepted_Core_pin",get("Core").pin,api.accepted_core_source);
const options=x=>[...x.matchAll(/^set_option [^\r\n]+/gm)].map(x=>x[0]);
eq("source_options_unchanged",options(src),options(old));
const defs=x=>[...x.matchAll(/^def ([^\s:(]+)/gm)].map(x=>x[1]);
eq("public_definition_names",defs(src),api.public_definitions);
eq("public_API_preserved",{module:api.module,namespace:api.namespace,defs:api.public_definitions,endpoints:api.endpoints,scope:api.scope},{module:prior.module,namespace:prior.namespace,defs:prior.public_definitions,endpoints:prior.endpoints,scope:prior.scope});
for(const e of api.endpoints)truth("public_statement:"+e.name,src.includes(e.statement+" := by")&&old.includes(e.statement+" := by"));
const appendix=x=>x.slice(x.indexOf("private theorem array_getD_append"),x.indexOf("\n\n",x.indexOf("  · simp only [Array.getD_eq_getD_getElem?, Array.getElem?_append, hi, if_false]"))+2);
eq("unchanged_append_helper",appendix(op.to),appendix(op.from));
truth("indexed_inductive",op.to.startsWith("private inductive ChunkedLiteral (α : Type) : Nat → Type where\n"));
truth("leaf_constructor_exact",op.to.includes("| leaf {n : Nat} (xs : Array α) (hsize : xs.size = n) :\n      ChunkedLiteral α n"));
truth("join_children_and_length_indices",op.to.includes("| join {m n : Nat} (left : ChunkedLiteral α m)\n      (right : ChunkedLiteral α n) : ChunkedLiteral α (m + n)"));
truth("shared_values_structural_cases",op.to.includes("| .leaf xs _ => xs\n  | .join left right => left.values ++ right.values"));
truth("shared_read_structural_cases",op.to.includes("| .leaf xs _ => xs.getD i fallback\n  | @ChunkedLiteral.join _ m _ left right =>\n      if i < m then left.read i fallback else right.read (i - m) fallback"));
truth("size_induction_shared_append",op.to.includes("induction tree with\n  | leaf _ hsize => exact hsize\n  | join left right ihLeft ihRight =>\n      change (left.values ++ right.values).size = _\n      rw [Array.size_append, ihLeft, ihRight]"));
truth("read_generalizes_index_and_fallback",op.to.includes("induction tree generalizing i fallback with"));
truth("read_join_uses_left_length",op.to.includes("rw [array_getD_append, ChunkedLiteral.size_eq left]"));
truth("read_both_generalized_IHs",op.to.includes("exact ihLeft i fallback")&&op.to.includes("exact ihRight (i - m) fallback"));
truth("all_index_fallback_statement",op.to.includes("(tree : ChunkedLiteral α n) (i : Nat) (fallback : α) :\n    tree.read i fallback = tree.values.getD i fallback := by"));
truth("constructors_preserve_noinline",op.to.includes("@[noinline]\nprivate def literalLeaf")&&op.to.includes("@[noinline]\nprivate def literalJoin"));
eq("new_admissions_or_execution_tokens",/\b(?:sorry|admit|axiom|unsafe|native_decide)\b|#(?:eval|reduce)/.test(op.to),false);
const count=(x,re)=>(x.match(re)||[]).length;
const facts={public_definitions:defs(src).length,public_endpoints:api.endpoints.length,literal_tables:count(src,/^private def \w+_tree\b/gm),literal_leaves:count(src,/^private def \w+_leaf_\d+\b/gm),literal_joins:count(src,/\bliteralJoin\b/g)-1,finite_blocks:count(src,/^private theorem transition_mask_block_\d+\b/gm),progress_markers:count(src,/^#check\b/gm),noinline_controls:count(src,/@\[noinline\]/g),private_def_roots:count(src,/^private def \w+_tree\b/gm)};
eq("preserved_text_counts",facts,{public_definitions:14,public_endpoints:2,literal_tables:5,literal_leaves:300,literal_joins:295,finite_blocks:31,progress_markers:43,noinline_controls:602,private_def_roots:5});
eq("axiom_query_names",[...src.matchAll(/^#print axioms (\S+)/gm)].map(x=>api.namespace+"."+x[1]),api.endpoints.map(x=>x.name));
eq("generic_excerpt_exact",get("generic").raw,src.slice(0,offset)+op.to+"end "+api.namespace+"\n");
eq("new_status_scope",{compiled:api.compiled,full:api.full_kernel_acceptance,actual:api.actual_tuple,axioms:api.axiom_lists,P196:api.P196},{compiled:false,full:false,actual:null,axioms:"UNOBSERVED_FOR_THIS_NEW_SOURCE",P196:"UNRESOLVED"});
eq("current_failure_source",fm.source,get("before").pin);
eq("current_failure_adoption",{commit:fm.Root_adoption.commit,record:fm.Root_adoption.record,checks:fm.Root_adoption.checks_adopted_without_replay},{commit:cfg.parent,record:get("file:history/Root_actual_failure_1570356.json").pin,checks:84});
for(const k of ["actual","compiler_status","returncode","wall_seconds","max_rss_kib","timeout_seconds","virtual_memory_limit_bytes","exact_failed_declaration","compiler_helper_calls","official_helper_calls","protected_inputs_unchanged","accepted_dependencies","target_closure"])eq("failure_mapping:"+k,fm[k],rf[k]);
eq("failure_log_identity",{bytes:fm.compiler_log.bytes,sha256:fm.compiler_log.sha256,utf8:fm.compiler_log.utf8},{bytes:rf.compiler_log.bytes,sha256:rf.compiler_log.sha256,utf8:rf.compiler_log.utf8});
eq("failure_scope_closed",fm.closed_scope,{original:rf.original_requests,observer:rf.observer_invocations,decoder:rf.decoder_invocations,archive:rf.archive_requests,permanently_closed:rf.current_actual_scope_permanently_closed});
eq("failure_not_localized",{location:fm.exact_failed_declaration,localized:fm.root_cause_localized,performance:fm.performance_success_claimed},{location:"UNKNOWN",localized:false,performance:false});
eq("old_limits_unchanged",Object.fromEntries(Object.keys(prior.resources).map(k=>[k,api.resources[k]])),prior.resources);
eq("author_summary_adopted",{checks:get("file:static_source_checks.json").data.passed,failures:get("file:static_source_checks.json").data.failed,observations:api.generic_observations.length},{checks:21,failures:0,observations:9});
const primaryNames=["size_append","getElem?_append","getD_eq_getD_getElem?"];
for(const name of primaryNames)truth("Lean419_Array_API:"+name,get("primary:ArrayLemmas").raw.includes("theorem "+name));
truth("Lean419_induction_explicit_naming",get("primary:InductionTactic").raw.includes("getNumExplicitFields"));
truth("Lean419_induction_generalizing",get("primary:InductionTactic").raw.includes("generalizing"));
const resources=api.resources;
const fields={
status:api.status,module:api.module,source_bytes:get("source").pin.bytes,source_git:get("source").pin.git_blob,source_sha256:get("source").pin.sha256,
previous_source_bytes:get("before").pin.bytes,previous_source_git:get("before").pin.git_blob,previous_source_sha256:get("before").pin.sha256,source_parent:cfg.parent,
Root_failure_adoption:fm.Root_adoption.commit,Root_failure_checks_adopted:rf.checks_count,failed_run:fm.actual.run_id,failed_job:fm.actual.job_id,failed_compiler_status:fm.compiler_status,failed_returncode:fm.returncode,failed_wall_seconds:fm.wall_seconds,failed_max_rss_kib:fm.max_rss_kib,failed_log_bytes:fm.compiler_log.bytes,failed_declaration:fm.exact_failed_declaration,
old_scope_original:fm.closed_scope.original,old_scope_observer:fm.closed_scope.observer,old_scope_decoder:fm.closed_scope.decoder,old_scope_archive:fm.closed_scope.archive,old_scope_closed:fm.closed_scope.permanently_closed,
private_replacement_count:delta.operations.length,before_span_bytes:op.before_span.bytes,after_span_bytes:op.after_span.bytes,forward_inverse_exact:old.replace(op.from,op.to)===src&&src.replace(op.to,op.from)===old,all_other_source_bytes_exact:src.slice(0,offset)===old.slice(0,offset)&&src.slice(offset+op.to.length)===old.slice(offset+op.from.length),
...facts,all_public_definition_and_endpoint_text_exact:src.slice(0,offset)===old.slice(0,offset)&&src.slice(offset+op.to.length)===old.slice(offset+op.from.length),literal_entries_unchanged:src.slice(offset+op.to.length)===old.slice(offset+op.from.length),
data_only_inductive_node:op.to.includes("private inductive ChunkedLiteral")&&!op.to.includes("private structure ChunkedLiteral"),shared_read_values_functions:op.to.includes("private def ChunkedLiteral.values")&&op.to.includes("private def ChunkedLiteral.read"),all_index_fallback_lookup_theorem:op.to.includes("(tree : ChunkedLiteral α n) (i : Nat) (fallback : α) :\n    tree.read i fallback = tree.values.getD i fallback := by"),
new_axioms_or_holes:/\b(?:sorry|admit|axiom)\b/.test(op.to),direct_import:imports(src)[0],accepted_imports:api.accepted_imports,target_closure:api.target_closure,
compile_seconds:resources.compile_seconds,kernel_seconds:resources.same_object_kernel_seconds,axiom_audit_seconds:resources.fresh_axiom_audit_seconds,memory_bytes:resources.address_space_bytes,threads:resources.threads,stack_kib:resources.stack_kib,warnings_fatal:resources.warnings_fatal,
author_static_checks:get("file:static_source_checks.json").data.passed,API_observations:api.generic_observations.length,new_source_compiler_calls:api.execution_counters.compiler,new_source_kernel_calls:api.execution_counters.kernel,finite_evaluations:api.execution_counters.source_predicates,original_calls:api.execution_counters.original,observer_calls:api.execution_counters.observer,decoder_calls:api.execution_counters.decoder,archive_calls:api.execution_counters.archive,activation_calls:api.execution_counters.activation,ref_mutations:get("handoff").data.ref_mutations,
actual_tuple:api.actual_tuple,proof_status:"UNCOMPILED",performance_success_claimed:fm.performance_success_claimed,P196:api.P196,
reviewed_commit:cm.sha,reviewed_tree:cm.tree.sha,reviewed_owned_tree:tree.sha,reviewed_parent:cm.parents[0].sha,reviewed_prefix:m.prefix};
eq("required_field_name_set",Object.keys(fields).sort(),Object.keys(req.required_reviewed_fields).sort());
for(const [k,v]of Object.entries(req.required_reviewed_fields))eq("required_field:"+k,fields[k],v);
eq("required_field_counts",{total:Object.keys(fields).length,source:Object.keys(get("request").data.required_fields).length,pub:req.publication_field_count},{total:74,source:69,pub:5});
return {schema:"p196.peer.third_indexed_tree.current_comparisons.v1",status:rows.every(x=>x.pass)?"PASS":"FAIL",passed:rows.filter(x=>x.pass).length,failed:rows.filter(x=>!x.pass).length,checks:rows,reviewed_fields:fields,subject_calls:0,comparison_kind:"Exact text, metadata, hash and immutable path comparisons only; no Lean evaluation."};

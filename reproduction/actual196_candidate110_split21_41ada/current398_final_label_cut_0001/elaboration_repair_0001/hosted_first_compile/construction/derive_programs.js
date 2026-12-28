function deriveFinalCutRepairPrograms(state,donor,bindSource,deriveText,H){
 const s=JSON.parse(JSON.stringify(state)),c=s.config,f=s.files,old=JSON.parse(donor["metadata/current_construction_config.json"].raw),oldPlan=JSON.parse(donor["plan.json"].raw);
 const maps=[
 [old.package,c.package],[old.source_prefix,c.source_prefix],[old.staging,c.staging],[old.runtime,c.runtime],
 [old.workflow_path,c.workflow_path],[old.branch,c.branch],[old.branch.replace("research/","research-"),c.branch.replace("research/","research-")],
 [old.decoder_function,c.decoder_function],[old.protocol,c.protocol],[old.base_schema,c.base_schema],
 [old.source_commit,c.source_commit],[old.source.sha256,c.source.sha256],[old.source.git_blob,c.source.git_blob],
 [old.operations_status,c.operations_status],[old.compile_status,c.compile_status],[old.decoder_status,c.decoder_status],
 [old.source_API_status,c.source_API_status],[old.source_API_commit,c.source_API_commit],[old.Root_source_API_commit,c.Root_source_API_commit],
 [old.source_API.record.sha256,c.source_API.sha256],[old.Root_source_API.record.sha256,c.Root_source_API.sha256]
 ].filter(([from,to])=>from!==to).map(([from,to])=>({from,to,optional:true}));
 const sourceByte={from:String(old.source.bytes),to:String(c.source.bytes)};
 const generic=path=>{let t=donor[path].raw;const edits=[];for(const m of maps){const n=t.split(m.from).length-1;if(n){edits.push({...m,count:n});t=t.split(m.from).join(m.to);}}
  const plain=t.split(sourceByte.from).length-1,word=(t.match(new RegExp("\\b"+sourceByte.from+"\\b","g"))||[]).length;if(plain!==word)throw Error("Ambiguous source byte token "+path);if(word)edits.push({...sourceByte,count:word});return edits;};
 s.derivations=[];
 const sha=p=>f[p].pin.sha256;
 function go(path,more=[],unchanged=false){
  const changes=unchanged?[]:[...generic(path),...more];
  const out=deriveText(donor[path].raw,path,changes,H);
  out.derivation.donor_commit=c.donor.commit;out.derivation.subject_executed=false;
  f[path]={raw:out.raw,pin:out.pin,existing_blob:unchanged};s.derivations.push(out.derivation);return out;
 }
 go("compile_source/harness/compile_new_module.py",[
  {from:oldPlan.accepted_import_receipt_sha256,to:sha("accepted_imports.json"),count:1},
  {from:oldPlan.execution_inputs_sha256,to:sha("compile_source/harness/execution_inputs.json"),count:1}
 ]);
 go("restore_inputs.py",[
  {from:oldPlan.requirements_sha256,to:sha("requirements.json"),count:2},
  {from:oldPlan.checkout_payload_index_sha256,to:sha("checkout_payload_index.json"),count:1},
  {from:oldPlan.checkout_payload_tree,to:c.checkout.tree,count:1},
  {from:"CHECKOUT_INDEX_BYTES = "+donor["checkout_payload_index.json"].pin.bytes,to:"CHECKOUT_INDEX_BYTES = "+f["checkout_payload_index.json"].pin.bytes,count:1},
  {from:"index['total_payload_bytes'] == "+oldPlan.checkout_payload_bytes,to:"index['total_payload_bytes'] == "+c.checkout.bytes,count:1}
 ]);
 go("official/replay_owned_module.py",[],true);
 go("official/run_same_object.py");
 go("print_retained_diagnostics.py");
 go("owned_decoder/decode_owned_original.js");
 go("workflow.yml.draft",[{from:c.name+" first compile and same-object verification",to:c.name+" elaboration repair1 compile and same-object verification",count:1}]);
 let guard=donor["require_actual_dependencies.py"].raw;for(const e of generic("require_actual_dependencies.py"))guard=guard.split(e.from).join(e.to);
 const start="    need(contracts['source_API_roles_alias_one_exact_Root_record'] is False and";
 const end="         'Root adoption binds this exact peer and the genuine SixCollision FULL')";
 const a=guard.indexOf(start),b=guard.indexOf(end,a);if(a<0||b<0)throw Error("Exact prior current API block missing");
 const block=[
 "    need(contracts['source_API_roles_alias_one_exact_Root_record'] is False and",
 "         binding['source_API_roles_alias_one_exact_Root_record'] is False and",
 "         plan['source_API_roles_alias_one_exact_Root_record'] is False and",
 "         contracts['source_API_distinct_peer_and_Root_records'] is True and",
 "         binding['source_API_distinct_peer_and_Root_records'] is True and",
 "         plan['source_API_distinct_peer_and_Root_records'] is True and",
 "         plan['source_API_unique_authority_count'] == 2 and",
 "         source_review_raw != read(package, root_contract['actual_review']) and",
 "         source_review['schema'] == '"+c.source_API_schema+"' and",
 "         root_review['schema'] == '"+c.Root_source_API_schema+"' and",
 "         source_review['status'] == '"+c.source_API_status+"' and",
 "         root_review['status'] == '"+c.Root_source_API_status+"' and",
 "         source_review['reviewed_commit'] == root_review['source']['commit'] == plan['compile_preparation_commit'] and",
 "         source_review['reviewed_tree'] == root_review['source']['tree'] == '"+c.source_tree+"' and",
 "         source_review['source_sha256'] == root_review['source_sha256'] == plan['source_sha256'] and",
 "         source_review['source_git_blob'] == root_review['source_git_blob'] == plan['source_git_blob'] and",
 "         source_review['source_bytes'] == root_review['source_bytes'] == plan['source_bytes'] == 5067 and",
 "         source_review['module'] == root_review['module'] == MODULE and",
 "         source_review['endpoints'] == [ep['name'] for ep in root_review['endpoints']] == plan['endpoints'] and",
 "         source_review['endpoint_count'] == root_review['endpoint_count'] == 2 and",
 "         source_review['source_status'] == root_review['source_status'] == 'UNCOMPILED' and",
 "         source_review['accepted_imports'] == root_review['accepted_imports'] == 16 and",
 "         source_review['total_closure'] == root_review['total_closure'] == 17 and",
 "         source_review['pending_FULL_imports'] == root_review['pending_FULL_imports'] == 0 and",
 "         source_review['local_constructive_decidability_instance'] is root_review['local_constructive_decidability_instance'] is True and",
 "         source_review['exact_Bool_acceptance_exposed'] is root_review['exact_Bool_acceptance_exposed'] is True and",
 "         source_review['literal_edit_count'] == root_review['literal_edit_count'] == 1 and",
 "         source_review['current_actual_error_sites_mapped'] == root_review['current_actual_error_sites_mapped'] == 5 and",
 "         source_review['source_statement_changes'] == root_review['source_statement_changes'] == 0 and",
 "         source_review['public_definition_changes'] == root_review['public_definition_changes'] == 0 and",
 "         source_review['all_other_proof_text_unchanged'] is root_review['all_other_proof_text_unchanged'] is True and",
 "         source_review['added_global_instance'] is root_review['added_global_instance'] is False and",
 "         source_review['added_classical_instance'] is root_review['added_classical_instance'] is False and",
 "         source_review['added_axioms'] is root_review['added_axioms'] is False and",
 "         source_review['added_theorem_hypotheses'] is root_review['added_theorem_hypotheses'] is False and",
 "         source_review['previous_sorryAx_reports_rejected'] is root_review['previous_sorryAx_reports_rejected'] is True and",
 "         source_review['previous_scope_closed'] is root_review['previous_scope_closed'] is True and",
 "         root_review['closed_failed_scope']['permanently_closed'] is True and",
 "         [root_review['closed_failed_scope'][k] for k in ('original','decoder','archive')] == [1,1,0] and",
 "         source_review['actual_compile'] is None and root_review['actual_compile_receipt'] is None and",
 "         source_review['actual_object'] is None and root_review['actual_object'] is None and",
 "         source_review['full_kernel_acceptance'] is root_review['full_kernel_acceptance'] is False and",
 "         source_review['activation_authorized'] is root_review['activation_authorized'] is False and",
 "         source_review['P196'] == root_review['P196'] == 'UNRESOLVED',",
 "         'Distinct current constructive-decidability repair records and closed failed4932 scope')",
 "    need(root_review['independent']['commit'] == plan['source_api_review_commit'] and",
 "         root_review['independent']['record']['sha256'] == plan['source_api_review_sha256'] and",
 "         root_review['independent']['record']['bytes'] == source_review_identity['bytes'] and",
 "         root_review['independent']['record']['git_blob'] == source_review_identity['git_blob'],",
 "         'Root current repair adoption binds the exact independent peer; genuine FULL imports remain separately pinned')"
 ].join("\n");
 go("require_actual_dependencies.py",[{from:guard.slice(a,b+end.length),to:block,count:1}]);
 const bind=Function(bindSource)(),bound=bind(s,donor,old,maps,deriveText,H),bf=bound.files;
 const coordEdits=[...generic("run_first_compile.py"),
 {from:donor["plan.json"].pin.sha256,to:bf["plan.json"].pin.sha256,count:1},
 {from:"len(parent_inventory['files']) == 22",to:"len(parent_inventory['files']) == 18",count:1},
 {from:"Twenty-two exact published current mathematical-source custody inputs",to:"Eighteen exact published current repair-source custody inputs",count:1}];
 const coord=deriveText(donor["run_first_compile.py"].raw,"run_first_compile.py",coordEdits,H);
 coord.derivation.donor_commit=c.donor.commit;coord.derivation.subject_executed=false;bf["run_first_compile.py"]={raw:coord.raw,pin:coord.pin};bound.derivations.push(coord.derivation);
 bound.mappings=maps;bound.program_paths=bound.derivations.map(x=>x.path);bound.subject_program_evaluations=0;return bound;
}
return deriveFinalCutRepairPrograms;
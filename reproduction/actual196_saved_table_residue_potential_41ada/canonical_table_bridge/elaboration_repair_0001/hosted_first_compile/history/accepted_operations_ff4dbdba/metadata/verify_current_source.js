function verifyCurrentConstruction(S,D,I,H){
 const records=[];const canon=x=>JSON.stringify(x,(_,v)=>v&&typeof v==="object"&&!Array.isArray(v)?Object.fromEntries(Object.keys(v).sort().map(k=>[k,v[k]])):v);
 function eq(id,a,b){records.push({id,pass:canon(a)===canon(b),observed:a,expected:b});}
 const J=n=>JSON.parse(S.raws[n].raw),pin=n=>S.raws[n].pin,raw=n=>S.raws[n].raw;
 const plan=J("plan.json"),req=J("requirements.json"),inputs=J("compile_source/harness/execution_inputs.json"),inv=J("compile_source/harness/import_inventory.json"),
 idx=J("checkout_payload_index.json"),tr=J("checkout_transport_contract.json"),contracts=J("acceptance_contracts.json"),binding=J("dependency_binding.json"),
 contract=J("compile_source/first_compile_contract.json"),shape=J("expected_official_protection_shape.json");
 eq("target/source",pin("compile_source/SavedTableCanonicalPath0001.lean.txt"),I["source_reference/SavedTableCanonicalPath0001.lean"].pin);
 eq("target/source_raw",raw("compile_source/SavedTableCanonicalPath0001.lean.txt"),I["source_reference/SavedTableCanonicalPath0001.lean"].raw);
 eq("target/direct_import",raw("compile_source/SavedTableCanonicalPath0001.lean.txt").split("\n").filter(x=>x.startsWith("import ")),["import P196.FoldedDFAMonitor.NativeRefinements.SavedTableResiduePotential0001"]);
 eq("target/axiom_commands",raw("compile_source/SavedTableCanonicalPath0001.lean.txt").split("\n").filter(x=>x.startsWith("#print axioms ")),S.ep.map(x=>"#print axioms "+x));
 eq("target/endpoints",J("compile_source/harness/endpoint_plan.json").endpoints.map(x=>x.qualified_name),S.ep);
 eq("target/api_snapshot",J("compile_source/independent_source_API_review.json"),I["Root_source_API_review.json"].value);
 eq("target/api_alias",raw("compile_source/independent_source_API_review.json"),raw("reference/current_Root_source_API_review.json"));
 eq("imports/old13_rows_exact",inv.modules.slice(0,13),D["compile_source/harness/import_inventory.json"].value.modules);
 eq("imports/current14_rows",inv.modules,S.modules);
 const full=I["Residue_Root_FULL.json"].value,peer=I["Residue_independent_actual_review.json"].value,residue=inv.modules.at(-1);
 for(const role of ["source","object"]){eq("imports/residue/"+role,{bytes:residue[role+"_bytes"],sha256:residue[role+"_sha256"],git_blob:residue[role+"_git_blob"]},full[role]);}
 eq("imports/residue_actual_match",full.actual,peer.actual);eq("imports/residue_FULL",full.full_kernel_acceptance,true);
 eq("imports/residue_Root_FULL",full.Root_full_acceptance,true);eq("imports/residue_peer",peer.full_kernel_acceptance,true);
 eq("imports/closed_scope",[full.original_scope_closed,full.decoder_scope_closed,full.archive_requests],[true,true,0]);
 const by=new Map(inv.modules.map(x=>[x.module,x])),reached=new Set(),todo=[...inv.direct_p196_imports];
 while(todo.length){const n=todo.pop();if(reached.has(n))continue;reached.add(n);if(!by.has(n)){eq("imports/missing/"+n,false,true);continue;}todo.push(...by.get(n).direct_p196_imports);}
 eq("imports/exact_closure",[...reached].sort(),[...by.keys()].sort());eq("imports/size",[by.size,reached.size,inv.prospective_total_module_closure],[14,14,15]);
 eq("imports/base_receipt_unchanged",raw("accepted_imports.json"),D["accepted_imports.json"].raw);
 const destinations=new Map(req.destinations.map(x=>[x.path,x]));
 eq("restoration/counts",[req.destinations.length,destinations.size,Object.keys(req.contents).length],[40,40,39]);
 eq("restoration/base28_exact",req.destinations.slice(0,28),D["requirements.json"].value.destinations.slice(0,28));
 for(const r of req.destinations){
  const content=req.contents[r.content_key];
  eq("restoration/payload/"+r.path,{bytes:content.bytes,sha256:content.sha256},{bytes:r.bytes,sha256:r.sha256});
  eq("restoration/contentkey/"+r.path,r.content_key,r.sha256);
  eq("restoration/safe_path/"+r.path,r.path.startsWith("/workspace/scratch/41adaf5a294f/")&&!r.path.includes("/../"),true);
  if(content.kind==="git_blob")eq("restoration/git_width/"+r.path,/^[a-f0-9]{40}$/.test(content.blob),true);
 }
 for(const r of inv.modules)for(const role of ["source","object"]){
  const path="/workspace/scratch/41adaf5a294f/"+r[role];
  eq("imports/destination/"+path,destinations.get(path),{path,sha256:r[role+"_sha256"],bytes:r[role+"_bytes"],content_key:r[role+"_sha256"]});
 }
 for(const[dest,path]of S.evidence_pairs){const r=destinations.get(S.runtime+"/"+dest);eq("evidence/restore/"+path,{bytes:r.bytes,sha256:r.sha256}, {bytes:pin(path).bytes,sha256:pin(path).sha256});}
 eq("restoration/inputs_exact",inputs.protected_files,req.destinations.map(({path,sha256,bytes})=>({path,sha256,bytes})));
 eq("restoration/total_bytes",req.required_bytes,req.destinations.reduce((a,x)=>a+x.bytes,0));
 eq("restoration/unique_bytes",req.unique_bytes,Object.values(req.contents).reduce((a,x)=>a+x.bytes,0));
 eq("restoration/shape_original",shape.original_fixed_files,inputs.protected_files);eq("restoration/shape_alias",shape.original_fixed_paths,inputs.protected_files);
 eq("restoration/shape_counts",[shape.original_fixed_count,shape.newly_bound_paths.length,shape.expected_complete_count],[40,23,63]);
 eq("restoration/shape_unique",new Set([...shape.original_fixed_files,...shape.newly_bound_paths].map(x=>x.path)).size,63);
 const gitRows=Object.values(req.contents).filter(x=>x.kind==="git_blob").map(x=>({sha256:x.sha256,git_blob:x.blob,bytes:x.bytes})).sort((a,b)=>a.sha256.localeCompare(b.sha256));
 eq("checkout/exact_contents",idx.entries,gitRows);eq("checkout/count_sum_max",[idx.entry_count,idx.total_payload_bytes,idx.maximum_payload_bytes],[24,3711499,2407480]);
 eq("checkout/tree",[idx.git_tree,tr.checkout.git_tree,plan.checkout_payload_tree],[S.checkout_tree,S.checkout_tree,S.checkout_tree]);
 eq("checkout/origin",idx.origin_requirements,{path:"requirements.json",bytes:pin("requirements.json").bytes,sha256:pin("requirements.json").sha256});
 for(const e of idx.entries)eq("checkout/alias/"+e.sha256,S.aliases["checkout_payloads/"+e.sha256],{git_blob:e.git_blob,sha256:e.sha256,bytes:e.bytes});
 for(const n of ["download_bootstrap_artifacts.py","restore_runtime_portable.py"])eq("helpers/"+n,pin(n),pin("helpers/"+n));
 const parent=J("history/parent_source_inventory.json");
 eq("parent/count",parent.files.length,29);eq("parent/commit",parent.commit,S.sourceCommit);eq("parent/prefix",[parent.prefix,plan.parent_source_prefix],[S.sourcePrefix,S.sourcePrefix]);
 const sparse=raw("workflow.yml.draft").split("sparse-checkout: |")[1].split("\n      -")[0].split("\n").map(x=>x.trim()).filter(Boolean);
 for(const r of parent.files)eq("parent/sparse/"+r.path,sparse.some(x=>(S.sourcePrefix+"/"+r.path).startsWith(x+"/")),true);
 eq("parent/sparse_package",sparse.includes(S.package),true);
 eq("parent/inventory_sha",plan.parent_source_inventory_sha256,pin("history/parent_source_inventory.json").sha256);
 for(const r of parent.files)eq("parent/git_width/"+r.path,/^[a-f0-9]{40}$/.test(r.git_blob),true);
 const sources={source_api:I["Root_source_API_review.json"].value,Root_source_api:I["Root_source_API_review.json"].value,source_api_evidence:I["source_API_evidence.json"].value};
 for(const[label,obj]of Object.entries(sources)){
  const c=contracts[label];for(const[k,v]of Object.entries(c.required_fields))eq("guard/selectors/"+label+"/"+k,{type:typeof obj[k],value:obj[k]},{type:typeof v,value:v});
  const desc=c.actual_review;eq("guard/descriptor/"+label,{bytes:desc.bytes,sha256:desc.sha256},{bytes:pin(desc.path).bytes,sha256:pin(desc.path).sha256});
 }
 for(const[label,obj]of [["Root_required_fields",full],["peer_required_fields",peer]])for(const[k,v]of Object.entries(contracts.accepted_residue[label]))eq("guard/residue/"+label+"/"+k,{type:typeof obj[k],value:obj[k]},{type:typeof v,value:v});
 eq("guard/historical_pending_resolution",[sources.source_api.accepted_imports,sources.source_api.pending_imports,sources.source_api.required_imports,binding.historical_source_API_pending_slot_resolved_by_Residue_FULL],[13,1,14,true]);
 const expectedDigests={
 restorer_sha256:"restore_inputs.py",installer_sha256:"install_new_source.py",requirements_sha256:"requirements.json",harness_sha256:"compile_source/harness/compile_new_module.py",
 execution_inputs_sha256:"compile_source/harness/execution_inputs.json",workflow_sha256:"workflow.yml.draft",dependency_guard_sha256:"require_actual_dependencies.py",
 compile_contract_sha256:"compile_source/first_compile_contract.json",endpoint_plan_sha256:"compile_source/harness/endpoint_plan.json",inventory_sha256:"compile_source/harness/import_inventory.json",
 accepted_import_receipt_sha256:"accepted_imports.json",checkout_payload_index_sha256:"checkout_payload_index.json",checkout_transport_contract_sha256:"checkout_transport_contract.json",
 official_wrapper_sha256:"official/run_same_object.py",official_helper_sha256:"official/replay_owned_module.py",stdout_producer_sha256:"print_retained_diagnostics.py",
 owned_decoder_source_sha256:"owned_decoder/decode_owned_original.js",owned_decoder_contract_sha256:"owned_decoder/binding_contract.json",
 expected_official_protection_shape_sha256:"expected_official_protection_shape.json",accepted_import_source_inventory_sha256:"reference/accepted_source_inventory.json",
 dependency_binding_sha256:"dependency_binding.json",acceptance_contracts_sha256:"acceptance_contracts.json",stdout_export_contract_sha256:"stdout_export_contract.json",
 first_attempt_budget_sha256:"metadata/first_attempt_budget.json",source_api_review_sha256:"compile_source/independent_source_API_review.json",
 Root_source_api_review_sha256:"reference/current_Root_source_API_review.json",source_api_evidence_sha256:"compile_source/independent_Lean_API_evidence.json"};
 for(const[k,n]of Object.entries(expectedDigests))eq("plan/pin/"+k,plan[k],pin(n).sha256);
 for(const r of plan.compile_source_files)eq("plan/compile_file/"+r.path,{bytes:r.bytes,sha256:r.sha256,git_blob:r.git_blob},pin("compile_source/"+r.path));
 eq("plan/counts",[plan.accepted_dependencies,plan.required_dependencies,plan.target_closure,plan.protected_paths,plan.distinct_payloads,plan.prospective_compile_protection_entries,plan.prospective_official_protection_entries],[14,14,15,40,39,41,63]);
 eq("plan/limits",[plan.first_timeout_seconds,plan.official_kernel_timeout_seconds,plan.fresh_axiom_audit_timeout_seconds,plan.address_space_limit_bytes,plan.lean_threads,plan.stack_kib,plan.warning_as_error],[120,120,60,8589934592,1,262144,true]);
 eq("plan/compile_counts",[plan.planned_new_target_compiles,plan.planned_same_object_kernel_replays,plan.planned_fresh_imported_axiom_audits,plan.planned_fresh_endpoint_count],[1,1,1,4]);
 eq("plan/root_schema",plan.source_API_roles_alias_one_exact_Root_record,true);
 for(const[path,d]of Object.entries(S.derivations)){
  let f=D[path].raw;for(let i=0;i<d.operations.length;i++){const op=d.operations[i];eq("derivative/"+path+"/"+i+"/count",f.split(op.before).length-1,op.count);f=f.split(op.before).join(op.after);}
  eq("derivative/"+path+"/forward",H.pinText(f),pin(path));
  let inv=raw(path);for(const op of d.operations.slice().reverse())inv=inv.split(op.after).join(op.before);
  eq("derivative/"+path+"/inverse",H.pinText(inv),D[path].pin);
 }
 const litChecks={
 "run_first_compile.py":["PROTECTED_COUNT = int('40')","inventory['required_dependency_modules'] == 14","inventory['prospective_total_module_closure'] == 15","len(parent_inventory['files']) == 29","plan['endpoint_count'] == 4","official['fresh_endpoint_audits'] == 4","'fresh_endpoint_audits': 4",pin("plan.json").sha256,"[0-9a-f]{40}"],
 "restore_inputs.py":["len(index['entries']) == 24","index['total_payload_bytes'] == 3711499","index['maximum_payload_bytes'] == 2407480","int('40') and len(contents) == int('39')","requirements['accepted_dependencies'] == 14 and requirements['target_closure'] == 15",pin("requirements.json").sha256,pin("checkout_payload_index.json").sha256,"CHECKOUT_INDEX_BYTES = "+pin("checkout_payload_index.json").bytes,"[0-9a-f]{40}"],
 "install_new_source.py":[pin("compile_source/first_compile_contract.json").sha256,"contract['protected_paths']==40",sources.source_api.status],
 "compile_source/harness/compile_new_module.py":[pin("compile_source/harness/execution_inputs.json").sha256,'extra["dependency_count"]!=14 or extra["complete_closure_count"]!=15','data["accepted_dependency_modules"]!=13 or data["target_closure_modules"]!=14','len(rows)!=40'],
 "official/run_same_object.py":["SOURCE_BYTES = 13142","fresh_endpoint_audits=4","'fresh_endpoint_audits': 4","int('41')","int('63')","endpoint['endpoint_count'] == 4",JSON.stringify(S.ep.map(x=>x.split(".").at(-1)))],
 "official/replay_owned_module.py":["STEP_TIMEOUTS={'official_kernel_replay':120,'imported_axiom_audit':60}","'-j1','-s262144','-DwarningAsError=true'"],
 "require_actual_dependencies.py":["plan['source_API_roles_alias_one_exact_Root_record'] is True","binding['historical_source_API_pending_slot_resolved_by_Residue_FULL'] is True","len(contents) == 39","transport['checkout']['unique_payloads'] == 24"]
 };
 for(const[n,ls]of Object.entries(litChecks))for(const s of ls)eq("executable/"+n+"/"+s,raw(n).includes(s),true);
 const bc=J("owned_decoder/binding_contract.json"),ex=J("stdout_export_contract.json"),projection=J("owned_decoder/role_projection.json"),intake=J("original_intake_contract.json");
 eq("decoder/roles",bc.roles.map(x=>x.role),ex.roles.map(x=>x.role));
 eq("decoder/roles_projection",projection.roles.map(x=>x.role),bc.roles.map(x=>x.role));
 eq("decoder/bounds",[bc.role_count,bc.maximum_file_bytes,bc.maximum_total_bytes,bc.chunk_bytes,bc.maximum_original_utf8_bytes],[37,4194304,16777216,3072,67108864]);
 eq("decoder/counters",[bc.decoder_invocations,bc.original_log_requests,bc.artifact_reads],[0,0,0]);
 eq("decoder/endpoints",[bc.scope.endpoint_count,bc.scope.accepted_dependencies,bc.scope.prospective_target_closure],[4,14,15]);
 for(const n of ["owned_decoder/binding_contract.json","owned_decoder/role_projection.json","original_intake_contract.json"]){
  const x=J(n);for(const[key,path]of [["decoder","owned_decoder/decode_owned_original.js"],["producer","print_retained_diagnostics.py"]])eq("decoder/descriptors/"+n+"/"+key,{bytes:x[key].bytes,sha256:x[key].sha256,git_blob:x[key].git_blob},pin(path));
 }
 for(const r of projection.roles){eq("decoder/rolepath/"+r.role,r.canonical_expected_path.includes("saved_table_residue_potential_0001/first_compile"),false);}
 eq("decoder/37_fixed",bc.roles.length,37);
 eq("intake/current_four_endpoint_scope",intake.sequence.at(-1).includes("fresh four-endpoint audit"),true);
 eq("intake/closed_prior_not_reused",[intake.original_log_requests,intake.decoder_invocations,intake.archive_reads],[0,0,0]);
 const required=S.outer_requests_pending.ops.required_review_fields,decRequired=S.outer_requests_pending.decoder.required_review_fields;
 eq("consumer/status",required.status,plan.required_review_status);eq("consumer/compile_status",required.compile_status,plan.required_compile_status);eq("consumer/decoder_status",required.decoder_status,plan.required_decoder_status);
 eq("consumer/endpoints",required.endpoints,S.ep);
 eq("consumer/decoder_sizes",[decRequired.decoder_bytes,decRequired.producer_bytes],[pin("owned_decoder/decode_owned_original.js").bytes,pin("print_retained_diagnostics.py").bytes]);
 for(const r of J("metadata/named_dispatch_fields.json").fields){
  if(r.field==="source_manifest_sha256")continue;
  const expected=r.field==="plan_sha256"?pin("plan.json").sha256:r.field==="coordinator_sha256"?pin("run_first_compile.py").sha256:plan[r.field];
  eq("dispatch/"+r.field,r.expected_value,expected);
 }
 return{schema:"p196.canonical_bridge.current_source_metadata_comparisons.v1",source_only:true,subject_evaluations:0,old_validator_replays:0,
 passed:records.filter(x=>x.pass).length,failed:records.filter(x=>!x.pass).length,records};
}
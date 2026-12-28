function checkThirdBoundedBooleanReflectionOperations(s, donor, parentRows, peerAPI, rootAPI, H) {
 const f=s.files,o=s.objects,c=s.config,rows=[];
 const canonical=x=>Array.isArray(x)?x.map(canonical):x&&typeof x==="object"?Object.fromEntries(Object.keys(x).sort().map(k=>[k,canonical(x[k])])):x;
 const equal=(a,b)=>JSON.stringify(canonical(a))===JSON.stringify(canonical(b));
 function ck(id,a,b){rows.push({id,pass:equal(a,b),actual:a,expected:b});}
 const yes=(id,b)=>ck(id,!!b,true),J=p=>o[p]||JSON.parse(f[p].raw),pin=p=>f[p].pin;
 for(const[k,v]of Object.entries({accepted_dependencies:13,target_closure:14,endpoint_count:2,parent_source_files:29,source_progress_markers:43,old_target_attempts:7,old_timeout_scopes:2,old_OOM_scopes:4,old_elaboration_error_scopes:1}))ck("config."+k,c[k],v);
 ck("source.pin",c.source,{bytes:1675803,sha256:"7da23207ed4930ade9d591a722f87b9b01febe23caf72b7cacccc45334ae039e",git_blob:"c6765ad6d47e0e47ad1d9f565529ecd97febefad"});
 ck("source.preparation",pin("compile_source/"+c.name+".lean.txt"),c.source);
 ck("peer.pin",pin("compile_source/independent_source_API_review.json"),c.source_API);
 ck("Root.pin",pin("reference/current_Root_source_API_review.json"),c.Root_source_API);
 for(const[k,v]of Object.entries(c.source_API_selectors))ck("peer.selector."+k,peerAPI[k],v);
 for(const[k,v]of Object.entries(c.Root_source_API_selectors))ck("Root.selector."+k,rootAPI[k],v);
 const rootFields=c.Root_source_fields_key===null?rootAPI:rootAPI[c.Root_source_fields_key];
 for(const[k,v]of Object.entries(c.current_source_API_fields)){ck("peer.typed."+k,peerAPI[k],v);ck("Root.typed."+k,rootFields[k],v);}
 ck("source.field.count",Object.keys(c.current_source_API_fields).length,c.source_API_packet_checks);
 ck("program.count",s.derivations.length,10);
 for(const d of s.derivations){
  let cur=donor[d.path].raw;ck("derivative.donor."+d.path,H.pinText(cur),d.donor);
  for(let i=0;i<d.operations.length;i++){
   const e=d.operations[i],label=d.path+"."+i;ck("derivative.before."+label,H.pinText(cur),e.before);
   ck("derivative.occurrences."+label,cur.split(e.from).length-1,e.count);
   const next=cur.split(e.from).join(e.to);ck("derivative.after."+label,H.pinText(next),e.after);
   let inv=next;for(let j=e.result_offsets.length-1;j>=0;j--)inv=inv.slice(0,e.result_offsets[j])+e.from+inv.slice(e.result_offsets[j]+e.to.length);
   yes("derivative.inverse."+label,inv===cur);cur=next;
  }
  ck("derivative.final."+d.path,H.pinText(cur),pin(d.path));yes("derivative.raw."+d.path,cur===f[d.path].raw);
 }
 yes("official.helper.unchanged",f["official/replay_owned_module.py"].raw===donor["official/replay_owned_module.py"].raw);
 const req=J("requirements.json"),inv=J("compile_source/harness/import_inventory.json"),si=J("reference/accepted_source_inventory.json"),ex=J("compile_source/harness/execution_inputs.json"),accepted=J("accepted_imports.json");
 ck("imports.unchanged.rows",si.modules,donor["reference/accepted_source_inventory.json"].data.modules);
 ck("imports.current.rows",inv.modules,si.modules);ck("imports.accepted",inv.accepted_dependency_modules,13);ck("imports.required",inv.required_dependency_modules,13);ck("imports.pending",inv.pending_full_dependency_modules,[]);ck("imports.closure",inv.prospective_total_module_closure,14);ck("imports.direct",inv.direct_p196_imports,[c.direct_import]);
 ck("requirements.status",req.status,"BOUND_EXACT_ACCEPTED_CORE_INPUTS");ck("restoration.paths",req.destinations.length,35);ck("restoration.unique",new Set(req.destinations.map(x=>x.path)).size,35);ck("restoration.bodies",Object.keys(req.contents).length,35);ck("restoration.declared.paths",req.required_paths,35);ck("restoration.declared.bodies",req.distinct_payloads,35);
 for(const d of req.destinations){const x=req.contents[d.content_key];yes("restoration.content."+d.path,!!x&&x.sha256===d.sha256&&x.bytes===d.bytes);if(x?.package_path)ck("restoration.package."+d.path,pin(x.package_path),{bytes:x.bytes,sha256:x.sha256,git_blob:x.blob});}
 ck("execution.protections",ex.protected_files,req.destinations.map(({path,sha256,bytes})=>({path,sha256,bytes})));
 ck("accepted.paths",accepted.protected_files.length,26);ck("accepted.exact",accepted.protected_files,donor["accepted_imports.json"].data.protected_files);
 const shape=J("expected_official_protection_shape.json");ck("official.fixed",shape.original_fixed_count,35);ck("official.new",shape.newly_bound_count,23);ck("official.total",shape.expected_complete_count,58);ck("official.fixed.files",shape.original_fixed_files,ex.protected_files);
 const index=J("checkout_payload_index.json"),tr=J("checkout_transport_contract.json");ck("checkout.count",index.entry_count,index.entries.length);ck("checkout.config",index.entry_count,c.checkout.count);ck("checkout.bytes",index.total_payload_bytes,index.entries.reduce((n,x)=>n+x.bytes,0));ck("checkout.max",index.maximum_payload_bytes,1675803);ck("checkout.tree",index.git_tree,c.checkout.tree);ck("checkout.transport",tr.checkout.git_tree,index.git_tree);
 for(const x of index.entries)ck("checkout.alias."+x.sha256,pin("checkout_payloads/"+x.sha256),{bytes:x.bytes,sha256:x.sha256,git_blob:x.git_blob});
 ck("parent.rows",J("history/parent_source_inventory.json").files,parentRows);ck("parent.commit",J("history/parent_source_inventory.json").commit,c.source_commit);ck("parent.count",parentRows.length,29);
 const plan=J("plan.json"),ep=J("compile_source/harness/endpoint_plan.json");
 for(const[k,p]of Object.entries(s.digest_paths))ck("plan.hash."+k,plan[k],pin(p).sha256);
 for(const[k,v]of Object.entries({source_sha256:c.source.sha256,source_git_blob:c.source.git_blob,source_bytes:1675803,compile_preparation_commit:c.source_commit,parent_source_files:29,source_api_review_commit:c.source_API_commit,Root_source_API_commit:c.Root_source_API_commit,current_source_attempts:0,old_target_attempts:7,workflow_timeout_minutes:75}))ck("plan."+k,plan[k],v);
 for(const[k,v]of Object.entries(s.resources))ck("resource.plan."+k,plan[k],v);
 for(const[k,v]of Object.entries({compiler_timeout_seconds:600,same_object_kernel_timeout_seconds:600,fresh_imported_axiom_timeout_seconds:60,address_space_limit_bytes:8589934592,lean_threads:1,stack_kib:262144,warning_as_error:true}))ck("resource.exact."+k,plan[k],v);
 ck("endpoints.count",ep.endpoint_count,2);ck("endpoints.names",ep.endpoints.map(x=>x.qualified_name),c.endpoints);ck("endpoints.source",ep.source,c.source);ck("endpoints.actual",ep.actual_axioms,null);
 const code=p=>f[p].raw;
 yes("coordinator.pending.array",code("run_first_compile.py").includes("inventory['pending_full_dependency_modules'] == []"));
 yes("official.pending.array",code("official/run_same_object.py").includes("inventory['pending_full_dependency_modules'] == []"));
 yes("restorer.status",code("restore_inputs.py").includes("requirements['status'] == 'BOUND_EXACT_ACCEPTED_CORE_INPUTS'"));
 yes("coordinator.reviewed_commit",code("run_first_compile.py").includes("dispatch['expected_parent'] == review['reviewed_commit']"));
 yes("coordinator.plan",code("run_first_compile.py").includes("PLAN_SHA = '"+pin("plan.json").sha256+"'"));
 yes("coordinator.parent",code("run_first_compile.py").includes("len(parent_inventory['files']) == 29"));
 yes("dependency.current.API",code("require_actual_dependencies.py").includes(c.current_API_guard_block));
 const b=J("owned_decoder/binding_contract.json"),p=J("owned_decoder/role_projection.json"),stdout=J("stdout_export_contract.json"),intake=J("original_intake_contract.json");
 ck("decoder.function",b.function_name,c.decoder_function);ck("decoder.source",b.decoder,{path:"owned_decoder/decode_owned_original.js",...pin("owned_decoder/decode_owned_original.js")});ck("decoder.producer",b.producer,{path:"print_retained_diagnostics.py",...pin("print_retained_diagnostics.py")});
 for(const[label,obj]of [["binding",b],["projection",p],["stdout",stdout],["intake",intake]])ck("protocol."+label,obj.protocol,c.protocol);
 ck("decoder.subject",b.scope.source,c.source);ck("decoder.endpoints",b.scope.endpoints,c.endpoints);
 ck("intake.closed.count",intake.closed_prior_scopes.length,7);ck("intake.latest.status",intake.prior_failed_scope.status,"COMPILER_ERROR");ck("intake.latest.run",intake.prior_failed_scope.run_id,52293071771);
 yes("workflow.branch",code("workflow.yml.draft").includes("branches: ["+c.branch+"]"));
 yes("workflow.concurrency",code("workflow.yml.draft").includes("group: "+c.branch.replace("research/","research-")));
 yes("workflow.ceiling",code("workflow.yml.draft").includes("timeout-minutes: 75"));yes("workflow.old.scope.absent",!code("workflow.yml.draft").includes(c.donor.prefix));
 const named=J("metadata/named_dispatch_fields.json");ck("dispatch.count",named.bindings.length,27);
 for(const x of named.bindings)ck("dispatch."+x.path,x.identity,x.path==="source_manifest.json"?null:pin(x.path));
 for(const x of c.closed_prior_target_scopes)ck("closed."+x.run_id,[x.original,x.observer,x.decoder,x.archive,x.permanently_closed],[1,1,1,0,true]);
 const budget=J("metadata/first_attempt_budget.json");
 for(const[k,v]of Object.entries({source_finite_certificate_sites:493,source_existing_finite_proposition_blocks:31,source_maximum_rows_per_cell:16,source_maximum_symbols_per_cell:304,source_maximum_atomic_Nat_decisions_per_cell:640,source_syntactic_bounds_only:true,source_kernel_memory_bound_proved:false,source_native_memory_bound_proved:false}))ck("budget.current."+k,budget[k],v);
 for(const[k,v]of Object.entries(c.source_operations_metadata))ck("current.source.metadata."+k,s.required_operations_fields[k],v);
 ck("source.API.required.set",Object.keys(c.current_source_API_fields).sort(),Object.keys(c.expected_source_API_fields).sort());
 ck("source.API.required.values",c.current_source_API_fields,c.expected_source_API_fields);
 ck("closed.latest.OOM",c.closed_prior_target_scopes[6].panic,"INTERNAL PANIC: out of memory");
 ck("closed.latest.declaration",c.closed_prior_target_scopes[6].exact_failed_declaration,"UNKNOWN");
 ck("closed.latest.recursive.fix",c.closed_prior_target_scopes[6].prior_recursive_fix_success,"NOT_INFERRED");
 for(const key of ["actual_provider_workspace","actual_source_commit","actual_run_id","actual_job_id","actual_attempt","actual_log_sha256","actual_log_bytes","actual_original_binding_review","independent_decoder_source_review","current_operations_commit","current_plan","current_source_manifest"])ck("decoder.no.current.actual."+key,b[key],null);
 const failed=rows.filter(x=>!x.pass);
 return{schema:c.base_schema+"-author-current-source-controls-v1",total:rows.length,passed:rows.length-failed.length,failed:failed.length,rows,subject_evaluations:0,old_validators_replayed:0,finite_or_proof_calls:0};
}
return checkThirdBoundedBooleanReflectionOperations;

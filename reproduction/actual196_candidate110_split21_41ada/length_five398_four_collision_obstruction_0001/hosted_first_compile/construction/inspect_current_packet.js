function inspectFourCutOperations(s,donor,input,H) {
 const rows=[],c=s.config,f=s.files,o=s.objects,plan=o["plan.json"],canon=x=>Array.isArray(x)?x.map(canon):x&&typeof x==="object"?Object.fromEntries(Object.keys(x).sort().map(k=>[k,canon(x[k])])):x;
 const check=(id,actual,expected)=>rows.push({id,actual,expected,pass:JSON.stringify(canon(actual))===JSON.stringify(canon(expected))});
 const has=(p,t)=>f[p].raw.includes(t),source=f["compile_source/"+c.name+".lean.txt"];
 check("target-source-pin",source.pin,c.source);check("target-source-bytes",H.pinText(source.raw),c.source);
 check("peer-pin",f["compile_source/independent_source_API_review.json"].pin,c.source_API);check("Root-pin",f["reference/current_Root_source_API_review.json"].pin,c.Root_source_API);
 for(const[k,v]of Object.entries(c.source_API_required_fields))check("peer-field:"+k,input.peer[k],v);
 for(const[k,v]of Object.entries(c.Root_source_API_required_fields))check("Root-field:"+k,input.root[k],v);
 check("Root-current-peer",input.root.peer_publication.commit,c.source_API_commit);
 check("Root-peer-body",{bytes:input.root.peer_review.bytes,sha256:input.root.peer_review.sha256,git_blob:input.root.peer_review.git_blob},c.source_API);
 check("target-import",source.raw.split("\n").filter(x=>x.startsWith("import ")).map(x=>x.slice(7)),[c.direct_import]);
 check("five-existing-prints",source.raw.split("\n").filter(x=>x.startsWith("#print axioms ")).length,5);
 const inv=o["compile_source/harness/import_inventory.json"],si=o["reference/accepted_source_inventory.json"],accepted=o["accepted_imports.json"],req=o["requirements.json"],execution=o["compile_source/harness/execution_inputs.json"],shape=o["expected_official_protection_shape.json"],ep=o["compile_source/harness/endpoint_plan.json"];
 check("modules-unchanged",inv.modules,JSON.parse(donor["compile_source/harness/import_inventory.json"].raw).modules);
 check("source-inventory-modules",si.modules,inv.modules);
 check("closure-counts",[inv.accepted_dependency_modules,inv.required_dependency_modules,inv.pending_full_dependency_modules,inv.prospective_total_module_closure,inv.modules.length,new Set(inv.modules.map(x=>x.module)).size],[16,16,0,17,16,16]);
 for(const m of inv.modules){
 check("accepted-FULL-pair:"+m.module,{source:m.source_sha256,object:m.object_sha256},input.Six_FULL.complete_closure[m.module]);
 check("closure-imports:"+m.module,m.direct_p196_imports.every(x=>inv.modules.some(y=>y.module===x)),true);
 for(const k of ["source","object"]){const path="/workspace/scratch/41adaf5a294f/"+m[k],r=req.destinations.find(x=>x.path===path);check("restored:"+k+":"+m.module,r&&{path:r.path,sha256:r.sha256,bytes:r.bytes},{path,sha256:m[k+"_sha256"],bytes:m[k+"_bytes"]});}}
 check("target-not-imported",inv.modules.some(x=>x.module===c.module),false);
 check("32-import-paths",accepted.protected_files.length,32);
 check("import-paths-unchanged",accepted.protected_files,JSON.parse(donor["accepted_imports.json"].raw).protected_files);
 check("restoration-counts",[req.required_paths,req.destinations.length,new Set(req.destinations.map(x=>x.path)).size,req.distinct_payloads,Object.keys(req.contents).length],[44,44,44,44,44]);
 const fixed=req.destinations.map(({path,sha256,bytes})=>({path,sha256,bytes}));
 check("compile-map",execution.protected_files,fixed);check("official-map",shape.original_fixed_files,fixed);check("official-fixed-paths",shape.original_fixed_paths,fixed.map(x=>x.path));
 check("45-67-protections",[c.compile_protections,shape.original_fixed_count,shape.newly_bound_count,shape.expected_complete_count,shape.newly_bound_paths.length,new Set([...shape.original_fixed_paths,...shape.newly_bound_paths.map(x=>x.path)]).size],[45,44,23,67,23,67]);
 for(const r of req.destinations){const v=req.contents[r.content_key];check("content:"+r.path,v&&{sha256:v.sha256,bytes:v.bytes},{sha256:r.sha256,bytes:r.bytes});}

 const index=o["checkout_payload_index.json"],transport=o["checkout_transport_contract.json"],git=Object.values(req.contents).filter(x=>x.kind==="git_blob");
 check("checkout-stats",[index.entry_count,index.entries.length,index.total_payload_bytes,index.maximum_payload_bytes],[29,29,c.checkout.bytes,1977096]);
 check("checkout-map",index.entries,git.map(x=>({sha256:x.sha256,git_blob:x.blob,bytes:x.bytes})).sort((a,b)=>a.sha256.localeCompare(b.sha256)));
 check("checkout-tree",[index.git_tree,plan.checkout_payload_tree,transport.checkout.git_tree],[c.checkout.tree,c.checkout.tree,c.checkout.tree]);
 for(const r of index.entries)check("checkout-alias:"+r.sha256,f["checkout_payloads/"+r.sha256]?.pin,r);
 check("endpoint-order",ep.endpoints.map(x=>x.qualified_name),c.endpoints);check("endpoint-short-order",ep.endpoints.map(x=>x.name),c.short_endpoints);check("endpoint-source",ep.source,c.source);
 for(const p of ["compile_source/first_compile_contract.json","scope_and_acceptance_contract.json","source_only_boundary.json","plan.json","stdout_export_contract.json"]){const v=o[p];check("endpoint-count:"+p,v.endpoint_count,5);if(v.endpoints)check("endpoint-list:"+p,v.endpoints,c.endpoints);}
 check("compile-command",plan.compiler_command,["python3","-B",c.runtime+"/harness/compile_new_module.py",c.module,"--group",c.name,"--seconds","120","--stack-kib","262144"]);
 for(const[k,v]of Object.entries(s.limits))if(k in plan)check("plan-limit:"+k,plan[k],v);
 for(const[field,path]of Object.entries(s.digest_paths))check("plan-pin:"+field,plan[field],f[path].pin.sha256);
 const parent=o["history/parent_source_inventory.json"],workflow=f["workflow.yml.draft"].raw;
 check("source-directory",[parent.commit,parent.tree,parent.prefix,parent.files.length],[c.source_commit,c.source_tree,c.source_prefix,22]);
 check("sparse-source",workflow.split("\n").filter(x=>x.trim()===c.source_prefix).length,2);check("sparse-package",workflow.split("\n").filter(x=>x.trim()===c.package).length,2);
 check("branch",workflow.includes("branches: ["+c.branch+"]"),true);check("owned-concurrency",workflow.includes("group: "+c.branch.replace("research/","research-")),true);
 for(const p of ["helpers/download_bootstrap_artifacts.py","helpers/restore_runtime_portable.py","official/replay_owned_module.py"])check("accepted-helper:"+p,f[p].pin,donor[p].pin);
 check("ten-programs",[s.derivations.length,new Set(s.derivations.map(x=>x.path)).size,s.derivations.filter(x=>x.operations.length>0).length],[10,10,9]);
 for(const d of s.derivations){check("derivative-before:"+d.path,d.donor,donor[d.path].pin);check("derivative-after:"+d.path,d.result,f[d.path].pin);check("derivative-reversible:"+d.path,d.exact_forward_and_positional_inverse,true);check("unexecuted:"+d.path,d.subject_executed,false);}
 const guards=[
 ["restore_inputs.py","requirements['status'] == '"+req.status+"'"],["restore_inputs.py","index['schema'] == '"+index.schema+"'"],
 ["restore_inputs.py","CHECKOUT_INDEX_BYTES = "+f["checkout_payload_index.json"].pin.bytes],["restore_inputs.py","index['total_payload_bytes'] == "+c.checkout.bytes],
 ["restore_inputs.py","len(rows) == len({x['path'] for x in rows}) == int('44') and len(contents) == int('44')"],
 ["compile_source/harness/compile_new_module.py",f["accepted_imports.json"].pin.sha256],["compile_source/harness/compile_new_module.py",f["compile_source/harness/execution_inputs.json"].pin.sha256],
 ["compile_source/harness/compile_new_module.py","len(rows)!=32"],["compile_source/harness/compile_new_module.py","len(rows)!=44"],
 ["install_new_source.py",f["compile_source/first_compile_contract.json"].pin.sha256],["install_new_source.py","contract['status']=='"+c.plan_status+"'"],["install_new_source.py","contract['source_boundary_commit']=='"+c.source_commit+"'"],
 ["require_actual_dependencies.py","binding['status'] == '"+o["dependency_binding.json"].status+"'"],
 ["require_actual_dependencies.py","source_review['schema'] == '"+input.peer.schema+"'"],["require_actual_dependencies.py","root_review['schema'] == '"+input.root.schema+"'"],
 ["require_actual_dependencies.py","source_review['ordered_endpoints'] == root_review['endpoints'] == plan['endpoints']"],
 ["require_actual_dependencies.py","source_review['accepted_imports'] == root_review['accepted_dependencies'] == 16"],
 ["require_actual_dependencies.py","source_review['total_closure'] == root_review['target_closure'] == 17"],
 ["require_actual_dependencies.py","root_review['peer_review']['sha256'] == plan['source_api_review_sha256']"],
 ["official/run_same_object.py","endpoint['endpoint_count'] == 5"],["official/run_same_object.py",JSON.stringify(c.short_endpoints).replaceAll('","','", "')],
 ["official/run_same_object.py","review['endpoint_count'] == 5"],["official/run_same_object.py","fresh_endpoint_audits=5"],["official/run_same_object.py","'fresh_endpoint_audits': 5"],
 ["run_first_compile.py",f["plan.json"].pin.sha256],["run_first_compile.py","len(parent_inventory['files']) == 22"],["run_first_compile.py","plan['endpoint_count'] == 5"],["run_first_compile.py",JSON.stringify(c.endpoints)],
 ["run_first_compile.py","official['fresh_endpoint_audits'] == 5"],["run_first_compile.py","'target_axiom_print_commands': plan['target_axiom_print_commands']"],["run_first_compile.py","'fresh_endpoint_audits': 5"]];
 for(const[p,t]of guards)check("consumer:"+p+":"+t,has(p,t),true);

 for(const p of s.program_paths)if(p!=="official/replay_owned_module.py"){check("no-stale-name:"+p,/Current398FinalLabelCut0001/.test(f[p].raw),false);check("no-stale-byte-scalar:"+p,/\b5067\b/.test(f[p].raw),false);}
 for(const p of ["owned_decoder/decode_owned_original.js","print_retained_diagnostics.py"])check("protocol:"+p,has(p,c.protocol),true);
 check("decoder-function",has("owned_decoder/decode_owned_original.js","function "+c.decoder_function+"(log)"),true);
 const role=o["owned_decoder/role_projection.json"],dc=o["owned_decoder/binding_contract.json"],intake=o["original_intake_contract.json"];
 check("ordered-roles",role.roles.map(x=>x.role),JSON.parse(donor["owned_decoder/role_projection.json"].raw).roles.map(x=>x.role));
 check("37-roles",[role.role_count,role.roles.length,new Set(role.roles.map(x=>x.role)).size],[37,37,37]);
 check("decoder-scope",{module:dc.scope.module,source:dc.scope.source,endpoints:dc.scope.endpoints,endpoint_count:dc.scope.endpoint_count},{module:c.module,source:c.source,endpoints:c.endpoints,endpoint_count:5});
 check("intake-five-endpoint-sequence",intake.sequence.filter(x=>x.includes("five-endpoint")).length,1);
 check("intake-no-two-endpoint",JSON.stringify(intake).includes("two-endpoint"),false);
 const named=o["metadata/named_dispatch_fields.json"];
 check("27-dispatch-fields",[named.field_count,named.bindings.length,new Set(named.bindings.map(x=>x.field)).size],[27,27,27]);
 for(const r of named.bindings)if(r.path!=="source_manifest.json")check("dispatch:"+r.field,r.identity,f[r.path].pin);
 for(const v of [s.required_operations_fields,s.required_decoder_fields])check("review-PASS-status:"+v.status,v.status.startsWith("PASS_"),true);
 for(const k of ["actual_source_commit","actual_run_id","actual_job_id","actual_object","actual_compile_receipt","actual_kernel_receipt","actual_axiom_receipt"])check("actual-null:"+k,plan[k],null);
 check("new-first-attempt",[plan.old_target_attempts,plan.current_source_attempts,plan.prior_target_execution_known],[0,0,false]);
 check("source-program-calls",s.source_program_evaluations,0);check("accepted-checks-not-replayed",c.donor.checks_replayed,0);
 return{schema:"p196.lengthfive398.four_collision.current_operations_checks.v1",status:rows.every(x=>x.pass)?"PASS":"FINDING",passed:rows.filter(x=>x.pass).length,failed:rows.filter(x=>!x.pass).length,checks:rows,source_program_calls:0,old_validators_replayed:0};
}
return inspectFourCutOperations;
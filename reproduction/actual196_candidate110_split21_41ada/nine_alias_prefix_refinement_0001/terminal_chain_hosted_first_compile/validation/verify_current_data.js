function inspectTerminalChainCurrentData(s,i,source,H,emit){
 const f=s.files,C=s.config,P=s.plan,rows=[];
 const canonical=x=>JSON.stringify((function sort(v){if(Array.isArray(v))return v.map(sort);if(v&&typeof v==="object")return Object.fromEntries(Object.keys(v).sort().map(k=>[k,sort(v[k])]));return v;})(x));
 const eq=(id,got,want)=>{const row={id,status:typeof got===typeof want&&canonical(got)===canonical(want)?"PASS":"FAIL",observed:got,expected:want};rows.push(row);emit(row);};
 const pin=(id,a,b)=>{for(const k of ["bytes","sha256","git_blob"])eq(id+"/"+k,a?.[k],b?.[k]);};
 const obj=path=>JSON.parse(f[path].raw),has=(path,text)=>f[path].raw.includes(text),raw=path=>f[path].raw;
 pin("target/source",H.pinText(raw("compile_source/"+C.name+".lean.txt")),source.source.pin);
 eq("target/no_audit_modification",raw("compile_source/"+C.name+".lean.txt"),source.source.raw);
 const api=obj("compile_source/independent_source_API_review.json"),root=obj("reference/current_Root_source_API_review.json");
 eq("source_API/same_exact_record",raw("compile_source/independent_source_API_review.json"),raw("reference/current_Root_source_API_review.json"));
 eq("source_API/schema",root.schema,"p196.root.nine_alias_terminal_chain.source_API_adoption.v1");
 eq("source_API/status",root.status,C.source_API_status);
 eq("source_API/commit",root.source_commit,C.source_commit);pin("source_API/source",root.source,C.source);
 eq("source_API/endpoint_order",root.endpoints,C.qualified_endpoints);
 eq("source_API/three_endpoints",root.endpoint_count,3);
 eq("source_API/seven_new_rows",root.new_physical_check_obligations,7);
 eq("source_API/positive_premise",root.accepted_side_premise_explicit,true);
 eq("source_API/Closed_Safe",root.closed_and_safe_premises_explicit,true);
 eq("source_API/uncompiled",root.Lean_status,"UNCOMPILED");eq("source_API/no_object",root.object,null);
 eq("source/imports",raw("compile_source/"+C.name+".lean.txt").split("\n").filter(x=>x.startsWith("import ")),["import P196.FoldedDFAMonitor.FinitePrefixCertificate.Core"]);
 eq("source/ordered_prints",raw("compile_source/"+C.name+".lean.txt").split("\n").filter(x=>x.startsWith("#print axioms ")).map(x=>C.namespace+"."+x.slice(14)),C.qualified_endpoints);
 const parent=obj("history/parent_source_inventory.json");
 eq("parent/commit",parent.commit,C.source_commit);eq("parent/prefix",parent.prefix,C.source_prefix);eq("parent/count",parent.files.length,5);
 for(const r of parent.files){pin("parent/"+r.path,f["prepared_source/"+r.path]?.pin,source.parent_files[r.path]?.pin);eq("workflow/parent/"+r.path,has("workflow.yml.draft","            "+C.source_prefix+"\n"),true);}
 const inv=obj("compile_source/harness/import_inventory.json"),si=obj("reference/accepted_source_inventory.json"),oldsi=JSON.parse(i["reference/accepted_source_inventory.json"].raw);
 eq("imports/count",inv.modules.length,13);eq("imports/target_closure",inv.prospective_total_module_closure,14);eq("imports/direct",inv.direct_p196_imports,root.direct_imports);
 eq("imports/pending",inv.pending_full_dependency_modules,0);eq("imports/source_inventory_digest",inv.source_inventory_sha256,f["reference/accepted_source_inventory.json"].pin.sha256);
 for(const row of inv.modules){
 const original=oldsi.modules.find(x=>x.module===row.module);
 eq("imports/"+row.module,row,original);
 eq("source_inventory/"+row.module,si.modules.find(x=>x.module===row.module),original);
 }
 const closure=new Set(),todo=[...inv.direct_p196_imports],by=Object.fromEntries(inv.modules.map(x=>[x.module,x]));
 while(todo.length){const n=todo.pop();if(closure.has(n))continue;if(!by[n]){eq("imports/missing/"+n,false,true);break;}closure.add(n);todo.push(...by[n].direct_p196_imports);}
 eq("imports/complete_set",[...closure].sort(),Object.keys(by).sort());eq("imports/target_absent",closure.has(C.module),false);
 const req=obj("requirements.json"),oldReq=JSON.parse(i["expected/requirements.json"].raw),ex=obj("compile_source/harness/execution_inputs.json"),dep=obj("dependency_binding.json"),ix=obj("checkout_payload_index.json"),shape=obj("expected_official_protection_shape.json");
 eq("restoration/path_count",req.destinations.length,35);eq("restoration/required_count",req.required_paths,35);eq("restoration/path_unique",new Set(req.destinations.map(x=>x.path)).size,35);
 eq("restoration/distinct",Object.keys(req.contents).length,34);eq("restoration/declared_distinct",req.distinct_payloads,34);eq("restoration/binding_distinct",dep.distinct_payloads,34);
 eq("restoration/total_bytes",req.required_bytes,req.destinations.reduce((n,r)=>n+r.bytes,0));eq("restoration/unique_bytes",req.unique_bytes,Object.values(req.contents).reduce((n,r)=>n+r.bytes,0));
 eq("restoration/protected_projection",ex.protected_files,req.destinations.map(({path,sha256,bytes})=>({path,sha256,bytes})));
 for(const r of req.destinations){
  const content=req.contents[r.content_key];eq("locator/"+r.path+"/sha",content?.sha256,r.sha256);eq("locator/"+r.path+"/bytes",content?.bytes,r.bytes);eq("locator/"+r.path+"/key",r.content_key,r.sha256);
  const old=oldReq.destinations.find(x=>x.path===r.path);if(old)eq("unchanged_base_path/"+r.path,r,old);
 }
 for(const[k,v]of Object.entries(req.contents)){if(v.kind!=="git_blob")eq("unchanged_non_Git_locator/"+k,v,oldReq.contents[k]);else pin("checkout/"+k,f["checkout_payloads/"+k]?.pin,{bytes:v.bytes,sha256:k,git_blob:v.blob});}
 eq("runtime/descriptors",req.runtime,oldReq.runtime);eq("runtime/artifacts",req.artifacts,oldReq.artifacts);
 eq("checkout/count",ix.entry_count,19);eq("checkout/rows",ix.entries.length,19);eq("checkout/bytes",ix.total_payload_bytes,C.checkout.bytes);eq("checkout/max",ix.maximum_payload_bytes,800836);
 eq("checkout/expected_set",ix.entries.map(r=>r.sha256).sort(),Object.values(req.contents).filter(r=>r.kind==="git_blob").map(r=>r.sha256).sort());
 eq("checkout/tree",ix.git_tree,C.checkout.tree);
 eq("protection/compile",req.destinations.length+1,36);eq("protection/official_fixed",shape.original_fixed_files,ex.protected_files);eq("protection/official_new",shape.newly_bound_paths.length,23);eq("protection/official_total",shape.expected_complete_count,58);
 eq("protection/official_unique",new Set([...shape.original_fixed_paths,...shape.newly_bound_paths]).size,58);
 const ep=obj("compile_source/harness/endpoint_plan.json");
 eq("endpoints/count",ep.endpoint_count,3);eq("endpoints/order",ep.endpoints.map(x=>x.qualified_name),C.qualified_endpoints);
 const contracts=obj("acceptance_contracts.json");
 for(const[k,v]of Object.entries(root)){eq("Root_required_selector/"+k,contracts.Root_source_api.required_fields[k],v);eq("source_required_selector/"+k,contracts.source_api.required_fields[k],v);}
 eq("review_alias_role_truth",contracts.source_API_roles_alias_one_exact_Root_record,true);
 for(const[k,path]of Object.entries(s.plan_key_paths))eq("plan_digest/"+k,P[k],f[path].pin.sha256);
 for(const[k,v]of Object.entries({source_bytes:2006,endpoint_count:3,parent_source_files:5,accepted_dependencies:13,required_dependencies:13,pending_full_dependencies:0,target_closure:14,protected_paths:35,distinct_payloads:34,prospective_compile_protection_entries:36,prospective_official_protection_entries:58,checkout_payload_count:19,first_timeout_seconds:60,official_timeout_per_step:60,address_space_limit_bytes:8589934592,lean_threads:1,stack_kib:262144,warning_as_error:true,planned_new_target_compiles:1,planned_same_object_kernel_replays:1,planned_fresh_imported_axiom_audits:1,planned_fresh_endpoint_count:3,target_axiom_print_commands:3,source_API_roles_alias_one_exact_Root_record:true,old_import_compiles:0,old_proof_replays:0,target_source_modified_for_audit:false,execution_authorized:false})){eq("plan/"+k,P[k],v);}
 for(const key of ["actual_source_commit","actual_run_id","actual_job_id","actual_compile_receipt","actual_object","actual_kernel_receipt","actual_axiom_receipt"])eq("plan/null/"+key,P[key],null);
 for(const r of P.compile_source_files)pin("compile_input/"+r.path,r,f["compile_source/"+r.path]?.pin);
 eq("plan/source_commit",P.compile_preparation_commit,C.source_commit);eq("plan/source_API_commit",P.source_api_review_commit,C.Root_commit);eq("plan/Root_commit",P.Root_source_API_commit,C.Root_commit);
 eq("plan/fresh_query",P.fresh_imported_audit_query,"import "+C.module+"\n"+C.qualified_endpoints.map(x=>"#print axioms "+x).join("\n")+"\n");
 const staticSpans={
 "require_actual_dependencies.py":["root_review['schema'] == 'p196.root.nine_alias_terminal_chain.source_API_adoption.v1'","root_review == source_review","plan['source_API_roles_alias_one_exact_Root_record'] is True","root_review['Lean_status'] == 'UNCOMPILED' and root_review['object'] is None","source_inventory['source_bytes'] == 2006","binding['distinct_payloads'] == len(contents) == 34","len(git_rows) == 19 and len(index['entries']) == 19","transport['checkout']['unique_payloads'] == 19"],
 "restore_inputs.py":["len(contents) == int('34')","len(index['entries']) == 19","index['entry_count'] == 19","== "+C.checkout.bytes,"CHECKOUT_TREE = '"+C.checkout.tree+"'","CHECKOUT_INDEX_BYTES = "+f["checkout_payload_index.json"].pin.bytes],
 "official/run_same_object.py":["SOURCE_BYTES = 2006","endpoint['endpoint_count'] == 3","review['endpoint_count'] == 3","fresh_endpoint_audits=3","'fresh_endpoint_audits': 3"],
 "run_first_compile.py":["PLAN_SHA = '"+f["plan.json"].pin.sha256+"'","plan['source_bytes'] == 2006","len(parent_inventory['files']) == 5","plan['endpoint_count'] == 3","review['endpoint_count'] == 3","'target_axiom_print_commands': 3","official['fresh_endpoint_audits'] == 3","'fresh_endpoint_audits': 3"],
 "install_new_source.py":[C.source_API_status,f["compile_source/first_compile_contract.json"].pin.sha256],
 "compile_source/harness/compile_new_module.py":[f["compile_source/harness/execution_inputs.json"].pin.sha256]
 };
 for(const[path,spans]of Object.entries(staticSpans))for(let n=0;n<spans.length;n++)eq("executable_current/"+path+"/"+n,has(path,spans[n]),true);
 eq("guard/no_old_independent_subschema",has("require_actual_dependencies.py","root_review['independent_review_commit']"),false);
 eq("guard/no_old_source_status_field",has("require_actual_dependencies.py","root_review['source_status']"),false);
 for(const path of Object.keys(s.derivations)){
  const d=s.derivations[path];pin("derivative/current/"+path,d.current_pin,f[path].pin);pin("derivative/donor/"+path,d.donor_pin,i[path].pin);eq("derivative/construction_inverse/"+path,d.inverse_exact,true);eq("derivative/no_evaluation/"+path,d.subject_program_evaluated,false);
 }
 eq("derivatives/count",Object.keys(s.derivations).length,10);
 eq("helper/official_whole_unchanged",raw("official/replay_owned_module.py"),i["official/replay_owned_module.py"].raw);
 for(const path of ["download_bootstrap_artifacts.py","restore_runtime_portable.py"]){eq("bootstrap/root_alias/"+path,raw(path),i["helpers/"+path].raw);eq("bootstrap/helper_alias/"+path,raw("helpers/"+path),i["helpers/"+path].raw);}
 const dec=obj("owned_decoder/binding_contract.json"),stdout=obj("stdout_export_contract.json"),intake=obj("original_intake_contract.json"),role=obj("owned_decoder/role_projection.json");
 for(const name of ["decoder","producer"]){const path=name==="decoder"?"owned_decoder/decode_owned_original.js":"print_retained_diagnostics.py";pin("decoder_contract/"+name,dec[name],f[path].pin);pin("intake/"+name,intake[name],f[path].pin);}
 for(const[k,v]of Object.entries({role_count:37,maximum_file_bytes:4194304,maximum_total_bytes:16777216,chunk_bytes:3072,maximum_original_utf8_bytes:67108864,full_kernel_acceptance:false,execution_authorized:false})){eq("decoder/"+k,dec[k],v);}
 eq("decoder/roles_order",dec.roles.map(x=>x.role),JSON.parse(i["owned_decoder/binding_contract.json"].raw).roles.map(x=>x.role));
 eq("decoder/function",dec.function_name,C.decoder_function);eq("decoder/protocol",dec.protocol,C.protocol);eq("decoder/endpoints",dec.scope.endpoints,C.qualified_endpoints);eq("stdout/endpoints",stdout.endpoints,C.qualified_endpoints);eq("intake/endpoints",intake.endpoints,C.qualified_endpoints);
 for(const obj0 of [dec,intake])for(const k of ["actual_source_commit","actual_run_id","actual_job_id"])if(Object.prototype.hasOwnProperty.call(obj0,k))eq("decoder_intake/null/"+obj0.schema+"/"+k,obj0[k],null);
 for(const r of s.named_bindings){if(r.path==="source_manifest.json"){eq("dispatch/manifest_selfhash",r.identity,null);}else pin("dispatch/"+r.field,r.identity,f[r.path].pin);}
 eq("dispatch/count",s.named_bindings.length,27);
 const boundary=obj("source_only_boundary.json");eq("boundary/distinct",boundary.payload_locators,34);eq("boundary/checkout",boundary.checkout_payloads,19);eq("boundary/endpoint_count",boundary.ordered_endpoint_count,3);eq("boundary/seven_obligations",boundary.new_negative_physical_obligations,{edges:7,terminal_bad:1,executed:0});
 return {schema:"p196.nine_alias_terminal_chain.current_author_metadata_checks.v1",status:rows.every(x=>x.status==="PASS")?"PASS_CURRENT_SOURCE_DATA_BINDINGS":"FAIL_CURRENT_SOURCE_DATA_BINDINGS",passed:rows.filter(x=>x.status==="PASS").length,failed:rows.filter(x=>x.status==="FAIL").length,checks:rows,subject_calls:0,old_checks_replayed:0,physical_obligations_evaluated:0,compiler_calls:0};
}

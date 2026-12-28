function checkCanonicalOption(s,d,peer,root,parent,H,T){
 const f=s.files,c=s.config,rows=[],same=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
 const short=v=>{const t=typeof v==="string"?v:JSON.stringify(v);return t&&t.length>350?{bytes:H.pinText(t).bytes,sha256:H.pinText(t).sha256}:v;};
 const ck=(id,a,b)=>rows.push({id,status:same(a,b)?"PASS":"FAIL",actual:short(a),expected:short(b)});
 const data=p=>JSON.parse(f[p].raw),has=(p,t)=>f[p].raw.includes(t);
 const req=data("requirements.json"),exe=data("compile_source/harness/execution_inputs.json"),inv=data("compile_source/harness/import_inventory.json"),si=data("reference/accepted_source_inventory.json"),im=data("accepted_imports.json"),ct=data("acceptance_contracts.json"),bind=data("dependency_binding.json"),ix=data("checkout_payload_index.json"),p=data("plan.json"),pro=data("expected_official_protection_shape.json"),cc=data("compile_source/first_compile_contract.json"),ep=data("compile_source/harness/endpoint_plan.json"),pr=data("owned_decoder/role_projection.json"),dc=data("owned_decoder/binding_contract.json"),it=data("original_intake_contract.json");
 for(const[path,r]of Object.entries(f))if(typeof r.raw==="string"&&!/^(donor|prepared_source)\//.test(path))ck("raw:"+path,H.pinText(r.raw),r.pin);
 for(const path of ["source/Batch31SymbolEightParityDFA0001.lean","compile_source/Batch31SymbolEightParityDFA0001.lean.txt"])ck("source:"+path,f[path].pin,c.source);
 ck("parent/commit",parent.commit,c.source_commit);ck("parent/count",parent.files.length,13);ck("parent/rows",data("history/parent_source_inventory.json").files,parent.files);
 for(const r of parent.files)ck("parent/alias:"+r.path,f["prepared_source/"+r.path].pin,{bytes:r.bytes,sha256:r.sha256,git_blob:r.git_blob});
 for(const[k,v]of Object.entries(ct.source_api.required_fields))ck("peer:"+k,peer[k],v);
 for(const[k,v]of Object.entries(ct.Root_source_api.required_fields))ck("Root:"+k,root[k],v);
 for(const[k,path]of[["source_API","compile_source/independent_source_API_review.json"],["Root_source_API","reference/current_Root_source_API_review.json"]])ck("API/pin:"+k,f[path].pin,{bytes:c[k].bytes,sha256:c[k].sha256,git_blob:c[k].git_blob});
 ck("API/distinct",c.source_API.git_blob!==c.Root_source_API.git_blob,true);
 ck("API/nested peer commit",root.independent_source_API.commit,c.source_API.commit);
 for(const k of ["bytes","sha256","git_blob"])ck("API/nested peer:"+k,root.independent_source_API.review[k],c.source_API[k]);
 ck("API/prior source",root.previous_source,{bytes:12184,sha256:"2f6c81e7e2136f627d5210aa9adcee0f6fa8ce0bfa5f29c0cc4296f613067818",git_blob:"fe5828717d3ca5678f8c70f2984f06eeeae1a581"});
 ck("API/peer endpoints",peer.public_endpoints.map(x=>x.name),c.endpoints);ck("API/Root endpoints",root.public_endpoints.map(x=>x.name),c.endpoints);ck("API/direct imports",peer.direct_import_names,c.direct_imports);
 for(const x of [ct.source_api.actual_review,ct.Root_source_api.actual_review,ct.source_inventory])ck("API/read descriptor keys:"+x.path,Object.keys(x).sort(),["bytes","path","sha256"]);
 ck("imports/accepted receipt unchanged",f["accepted_imports.json"].pin,d.files["accepted_imports.json"].pin);
 for(const [name,x]of[["inventory",inv],["source inventory",si]])ck("imports/current target:"+name,[x.source_sha256,x.source_bytes],[c.source.sha256,12060]);
 ck("imports/header link",inv.source_inventory_sha256,f["reference/accepted_source_inventory.json"].pin.sha256);
 ck("imports/native modules unchanged",inv.modules,JSON.parse(d.files["compile_source/harness/import_inventory.json"].raw).modules);
 ck("imports/counts",[inv.modules.length,inv.accepted_dependency_modules,inv.required_dependency_modules,inv.prospective_total_module_closure],[16,16,16,17]);
 ck("imports/pending array",inv.pending_full_dependency_modules,[]);ck("imports/direct",inv.direct_p196_imports,c.direct_imports);ck("imports/source direct",si.direct_p196_imports,c.direct_imports);ck("imports/physical rows",im.protected_files.length,32);
 ck("imports/FULL contracts",ct.accepted_extra_imports.map(x=>[x.module,x.accepted_commit]),Object.entries(bind.extra_FULL_reviews).map(([m,x])=>[m,x.commit]));
 ck("restoration/status",req.status,c.proposed_strict_restoration_status);ck("restoration/pending",req.source_api_review_pending,false);
 ck("restoration/counts",[req.destinations.length,new Set(req.destinations.map(x=>x.path)).size,Object.keys(req.contents).length],[44,44,44]);
 ck("restoration/bytes",req.required_bytes,req.destinations.reduce((n,x)=>n+x.bytes,0));ck("restoration/unique bytes",req.unique_bytes,Object.values(req.contents).reduce((n,x)=>n+x.bytes,0));
 for(const x of req.destinations){const y=req.contents[x.content_key];ck("restoration/body:"+x.path,[y?.sha256,y?.bytes],[x.sha256,x.bytes]);}
 ck("protection/execution rows",exe.protected_files,req.destinations.map(({path,bytes,sha256})=>({path,bytes,sha256})));
 ck("protection/inventory hash",exe.import_inventory_sha256,f["compile_source/harness/import_inventory.json"].pin.sha256);ck("protection/requirements hash",exe.requirements_sha256,f["requirements.json"].pin.sha256);
 ck("protection/official rows",pro.original_fixed_files,exe.protected_files);ck("protection/counts",[pro.original_fixed_count,pro.newly_bound_count,pro.expected_complete_count],[44,23,67]);
 ck("checkout/counts",[ix.entry_count,ix.total_payload_bytes,ix.maximum_payload_bytes],[29,2209204,800836]);ck("checkout/tree",ix.git_tree,T(ix.entries.map(x=>({path:x.sha256,mode:"100644",git_blob:x.git_blob})),H).tree);
 ck("checkout/requirements",ix.requirements_sha256,f["requirements.json"].pin.sha256);
 for(const x of ix.entries)ck("checkout/alias:"+x.sha256,f["checkout_payloads/"+x.sha256].pin,{bytes:x.bytes,sha256:x.sha256,git_blob:x.git_blob});
 for(const[k,path]of Object.entries(s.plan_field_files))ck("plan/pin:"+k,p[k],f[path].pin.sha256);
 ck("plan/source",[p.source_bytes,p.compile_preparation_commit,p.parent_source_prefix],[12060,c.source_commit,c.source_prefix]);ck("plan/parent rows",p.parent_source_files,parent.files);ck("plan/checkout",[p.checkout_payload_bytes,p.checkout_payload_tree],[ix.total_payload_bytes,ix.git_tree]);ck("plan/endpoints",p.endpoints,c.endpoints);
 ck("plan/decoder nested",["bytes","sha256","git_blob"].map(k=>p.owned_stdout_decoder[k]),["bytes","sha256","git_blob"].map(k=>f["owned_decoder/decode_owned_original.js"].pin[k]));
 ck("plan/producer nested",p.stdout_diagnostic.sha256,f["print_retained_diagnostics.py"].pin.sha256);
 ck("plan/compile inputs",p.compile_source_files,Object.keys(f).filter(x=>x.startsWith("compile_source/")).sort().map(x=>({path:x.slice(15),...f[x].pin})));
 ck("endpoints/readiness",ep.status,"UNCOMPILED_SOURCE_ONLY_ALL_IMPORTS_FULL_BOUND");ck("endpoints/names",ep.endpoints.map(x=>x.qualified_name),c.endpoints);ck("endpoints/actual axioms",ep.actual_axioms,null);
 ck("resources/limits",[cc.first_timeout_seconds,cc.same_object_kernel_timeout_seconds,cc.fresh_imported_axiom_timeout_seconds],[120,120,60]);ck("resources/fixed",[cc.address_space_limit_bytes,cc.lean_threads,cc.stack_kib,cc.warning_as_error],[8589934592,1,262144,true]);
 ck("roles/counts",[pr.role_count,pr.roles.length,dc.role_count,it.role_count],[37,37,37,37]);
 for(const[k,path]of[["producer","print_retained_diagnostics.py"],["decoder","owned_decoder/decode_owned_original.js"]])ck("roles/pin:"+k,["bytes","sha256","git_blob"].map(x=>pr[k][x]),["bytes","sha256","git_blob"].map(x=>f[path].pin[x]));
 ck("roles/function",pr.decoder.function_name,c.decoder_function);ck("roles/protocol",dc.protocol,c.protocol);
 ck("roles/actual tuple",[dc.actual_source_commit,dc.actual_run_id,dc.actual_job_id,dc.actual_log_sha256,dc.actual_log_bytes],[null,null,null,null,null]);
 ck("roles/bounded observer",dc.bounded_predecoder_observation,{whole_identity_first:true,maximum_headers:2,maximum_header_bytes_each:8192,kind_key_order_independent:true,payloads_terminal_and_later_headers_excluded:true,observer_invocation_budget:1,current_calls:0});
 ck("roles/byte helper prefix",f["owned_decoder/decode_owned_original.js"].raw.split("function "+c.decoder_function)[0],d.files["owned_decoder/decode_owned_original.js"].raw.split("function decodeBatch31SymbolEightParityDFA0001OwnedCompileAndOfficialDiagnostics")[0]);
 ck("roles/decoder not invoked",dc.decoder_or_fixture_evaluated,false);
 for(const r of pr.roles){ck("roles/decoder:"+r.role,has("owned_decoder/decode_owned_original.js","['"+r.role+"',"+r.javascript_expression+"]"),true);ck("roles/producer:"+r.role,has("print_retained_diagnostics.py","('"+r.role+"', "+r.python_expression+", "+r.python_root+")"),true);}
 const literals=[
 ["run_first_compile.py","PARENT_SOURCE_COUNT = int('13')"],["run_first_compile.py","PLAN_SHA = '"+f["plan.json"].pin.sha256+"'"],
 ["run_first_compile.py","inventory['pending_full_dependency_modules'] == []"],["official/run_same_object.py","inventory['pending_full_dependency_modules'] == []"],
 ["run_first_compile.py","manifest['schema'] == 'p196-hosted-rolling-pair-residue-memory-0001-source-manifest-v1'"],["run_first_compile.py","dispatch['expected_parent'] == review['reviewed_commit']"],
 ["restore_inputs.py","REQUIREMENTS_SHA = '"+f["requirements.json"].pin.sha256+"'"],["restore_inputs.py","ORIGINAL_REQUIREMENTS_SHA = '"+f["requirements.json"].pin.sha256+"'"],
 ["restore_inputs.py","CHECKOUT_INDEX_SHA = '"+f["checkout_payload_index.json"].pin.sha256+"'"],["restore_inputs.py","CHECKOUT_INDEX_BYTES = "+f["checkout_payload_index.json"].pin.bytes],
 ["restore_inputs.py","CHECKOUT_TREE = '"+ix.git_tree+"'"],["restore_inputs.py","== "+ix.total_payload_bytes+" and"],["restore_inputs.py","requirements['status'] == '"+req.status+"'"],
 ["compile_source/harness/compile_new_module.py",f["accepted_imports.json"].pin.sha256],["compile_source/harness/compile_new_module.py",f["compile_source/harness/execution_inputs.json"].pin.sha256],
 ["compile_source/harness/compile_new_module.py","len(rows)!=32"],["compile_source/harness/compile_new_module.py","len(rows)!=44"],
 ["install_new_source.py",f["compile_source/first_compile_contract.json"].pin.sha256],["require_actual_dependencies.py","source_inventory['schema'] == '"+si.schema+"'"],
 ["require_actual_dependencies.py","root_review['source_only'] is True"],["require_actual_dependencies.py","source_review['source_git'] == plan['source_git_blob']"],
 ["require_actual_dependencies.py","publication['source_bundle_files'] == 13"],["workflow.yml.draft","branches: ["+c.branch+"]"],
 ["workflow.yml.draft","group: "+c.branch.replace("research/","research-")],["workflow.yml.draft","            "+c.source_prefix+"\n"],
 ["workflow.yml.draft","PACKAGE: "+c.package],["workflow.yml.draft","cancel-in-progress: false"],["workflow.yml.draft","timeout-minutes: 45"],
 ["official/run_same_object.py","SOURCE_BYTES = 12060"],["official/run_same_object.py","SOURCE_SHA = '"+c.source.sha256+"'"]];
 for(const[path,t]of literals)ck("operative:"+path+":"+t,has(path,t),true);
 ck("guard/no invalid scope-object selector",has("require_actual_dependencies.py","root_review['scope']['source_only']"),false);
 const fields=[...new Set([...f["run_first_compile.py"].raw.matchAll(/\breview\['([^']+)'\]/g)].map(x=>x[1]))];
 ck("review/consumed fields",data("metadata/runtime_review_consumer_requirements.json").literal_fields,fields);ck("review/reviewed_commit mandatory",fields.includes("reviewed_commit"),true);
 for(const r of s.dispatch.bindings)ck("dispatch:"+r.field,r.identity,r.path==="source_manifest.json"?null:f[r.path].pin);
 for(const r of s.derivations.programs){let v=d.files[r.path].raw;for(const op of r.operations){ck("delta/count:"+r.path+":"+op.label,v.split(op.before).length-1,op.count);v=v.split(op.before).join(op.after);}ck("delta/forward:"+r.path,H.pinText(v),f[r.path].pin);
  let z=f[r.path].raw;for(let k=r.operations.length-1;k>=0;k--){const q=r.operations[k];for(let i=q.positions.length-1;i>=0;i--){const at=q.positions[i]+i*(q.after.length-q.before.length);if(z.slice(at,at+q.after.length)!==q.after)throw Error("Inverse-span evidence "+r.path);z=z.slice(0,at)+q.before+z.slice(at+q.after.length);}}ck("delta/inverse:"+r.path,H.pinText(z),d.files[r.path].pin);
 }
 ck("helper/unchanged",f["official/replay_owned_module.py"].pin,d.files["official/replay_owned_module.py"].pin);
 ck("bootstrap/download aliases",f["download_bootstrap_artifacts.py"].pin,f["helpers/download_bootstrap_artifacts.py"].pin);
 ck("bootstrap/runtime aliases",f["restore_runtime_portable.py"].pin,f["helpers/restore_runtime_portable.py"].pin);
 return {schema:"p196.canonical_option_match_repair1.current_author_checks.v1",status:rows.every(x=>x.status==="PASS")?"PASS":"FINDING",rows,successes:rows.filter(x=>x.status==="PASS").length,failures:rows.filter(x=>x.status==="FAIL"),subject_calls:0,finite_evaluations:0,old_checks_replayed:0};
}
return checkCanonicalOption;
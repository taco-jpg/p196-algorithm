function inspectPositiveIsolationCurrentBindings(s,donor,peer,root,parent,H){
 const f=s.files,o=s.objects,c=s.config,plan=o["plan.json"],checks=[],failures=[];
 const canonical=x=>Array.isArray(x)?"["+x.map(canonical).join(",")+"]":x&&typeof x==="object"?"{"+Object.keys(x).sort().map(k=>JSON.stringify(k)+":"+canonical(x[k])).join(",")+"}":JSON.stringify(x);
 const recordValue=x=>{const raw=canonical(x);return raw&&raw.length>1200?{canonical_value_pin:H.pinText(raw),items:Array.isArray(x)?x.length:undefined}:x;};
 function ck(label,actual,expected){const pass=canonical(actual)===canonical(expected);const row={id:"PPI-C"+String(checks.length+1).padStart(4,"0"),label,pass,actual:recordValue(actual),expected:recordValue(expected)};checks.push(row);if(!pass)failures.push(row);}
 function has(path,span,label){ck(label||path+" current consumed span",f[path].raw.includes(span),true);}
 const req=o["requirements.json"],inputs=o["compile_source/harness/execution_inputs.json"],inv=o["compile_source/harness/import_inventory.json"],receipt=o["accepted_imports.json"],srcinv=o["reference/accepted_source_inventory.json"],contract=o["compile_source/first_compile_contract.json"],api=o["acceptance_contracts.json"],binding=o["dependency_binding.json"],idx=o["checkout_payload_index.json"],transport=o["checkout_transport_contract.json"],shape=o["expected_official_protection_shape.json"];
 ck("unchanged thirteen accepted module rows",inv.modules,donor["compile_source/harness/import_inventory.json"].data.modules);
 ck("same canonical source inventory rows",srcinv.modules,inv.modules);
 ck("accepted modules",inv.modules.length,13);ck("unique imported modules",new Set(inv.modules.map(x=>x.module)).size,13);
 ck("direct Core import",inv.direct_p196_imports,[c.direct_import]);ck("closure14",inv.prospective_total_module_closure,14);
 ck("target absent from accepted imports",inv.modules.some(x=>x.module===c.module),false);
 ck("large ThirdPreimage absent",inv.modules.some(x=>/ThirdPreimage/.test(x.module)),false);
 const by=new Map(inv.modules.map(x=>[x.module,x]));const reached=new Set(),todo=[c.direct_import];while(todo.length){const n=todo.pop();if(reached.has(n))continue;ck("accepted closure row "+n,by.has(n),true);if(!by.has(n))continue;reached.add(n);todo.push(...by.get(n).direct_p196_imports);}
 ck("exact source closure membership",Array.from(reached).sort(),Array.from(by.keys()).sort());
 const pairRows=inv.modules.flatMap(x=>["source","object"].map(k=>({path:"/workspace/scratch/41adaf5a294f/"+x[k],sha256:x[k+"_sha256"],bytes:x[k+"_bytes"]})));
 ck("exact26 accepted import physical rows",receipt.protected_files,pairRows);
 const expectedPaths=new Map(req.destinations.map(x=>[x.path,x]));
 ck("35 unique restoration destinations",[req.destinations.length,expectedPaths.size,req.required_paths],[35,35,35]);
 ck("35 distinct payload bodies",[Object.keys(req.contents).length,req.distinct_payloads],[35,35]);
 ck("exact restored and execution maps",inputs.protected_files,req.destinations.map(({path,sha256,bytes})=>({path,sha256,bytes})));
 ck("exact shape original fixed map",shape.original_fixed_files,inputs.protected_files);
 ck("36 compile and58 official protections",[plan.prospective_compile_protection_entries,plan.prospective_official_protection_entries,shape.expected_complete_count,shape.newly_bound_count],[36,58,58,23]);
 for(const r of pairRows)ck("preserve imported path "+r.path,{sha256:expectedPaths.get(r.path)?.sha256,bytes:expectedPaths.get(r.path)?.bytes},{sha256:r.sha256,bytes:r.bytes});
 for(const r of req.destinations){const content=req.contents[r.content_key];ck("current restoration content "+r.path,{key:r.content_key,bytes:r.bytes,sha256:r.sha256},{key:content?.sha256,bytes:content?.bytes,sha256:content?.sha256});}
 ck("current total restoration bytes",req.required_bytes,req.destinations.reduce((n,x)=>n+x.bytes,0));
 ck("current unique restoration bytes",req.unique_bytes,Object.values(req.contents).reduce((n,x)=>n+x.bytes,0));
 ck("source-only exact current source",f["compile_source/"+c.name+".lean.txt"].pin,c.source);
 ck("both actual API records distinct",c.source_API.git_blob!==c.Root_source_API.git_blob,true);
 ck("current peer subject",[peer.subject_commit,peer.source],[c.source_commit,c.source]);
 ck("current Root subject",[root.source_commit,root.source],[c.source_commit,c.source]);
 ck("Root adopts exact peer",[root.independent_review.commit,root.independent_review.git_blob],[c.source_API_commit,c.source_API.git_blob]);
 for(const[k,v]of Object.entries(api.source_api.required_fields))ck("current peer consumer selector "+k,peer[k],v);
 for(const[k,v]of Object.entries(api.Root_source_api.required_fields))ck("current Root consumer selector "+k,root[k],v);
 ck("independent descriptor3-key grammar",Object.keys(api.source_api.actual_review).sort(),["bytes","path","sha256"]);
 ck("Root descriptor3-key grammar",Object.keys(api.Root_source_api.actual_review).sort(),["bytes","path","sha256"]);
 ck("three current alias discriminants",[api.source_API_roles_alias_one_exact_Root_record,binding.source_API_roles_alias_one_exact_Root_record,plan.source_API_roles_alias_one_exact_Root_record],[false,false,false]);
 const gitRows=Object.values(req.contents).filter(x=>x.kind==="git_blob").map(x=>({sha256:x.sha256,git_blob:x.blob,bytes:x.bytes})).sort((a,b)=>a.sha256.localeCompare(b.sha256));
 ck("exact current checkout rows",idx.entries,gitRows);
 ck("20 checkout blobs and totals",[idx.entries.length,idx.entry_count,idx.total_payload_bytes,idx.maximum_payload_bytes],[20,20,1256102,800836]);
 ck("checkout literal source of truth",[c.checkout.count,c.checkout.bytes,c.checkout.maximum],[20,1256102,800836]);
 ck("checkout actual sum",idx.entries.reduce((n,x)=>n+x.bytes,0),1256102);
 ck("checkout actual maximum",Math.max(...idx.entries.map(x=>x.bytes)),800836);
 for(const r of idx.entries)ck("exact current checkout alias "+r.sha256,f["checkout_payloads/"+r.sha256]?.pin,{bytes:r.bytes,sha256:r.sha256,git_blob:r.git_blob});
 ck("checkout requirement origin",idx.origin_requirements.sha256,f["requirements.json"].pin.sha256);
 ck("transport checkout map",[transport.checkout.unique_payloads,transport.checkout.total_payload_bytes,transport.checkout.maximum_payload_bytes,transport.checkout.git_tree],[20,1256102,800836,c.checkout.tree]);
 ck("requirements strict status",req.status,"BOUND_EXACT_ACCEPTED_CORE_INPUTS");
 ck("requirements dependency tuple",[req.accepted_dependencies,req.target_closure],[13,14]);
 ck("accepted import strict status",receipt.status,"FROZEN_EXACT_ACCEPTED_SOURCE_OBJECT_IMPORTS");
 ck("execution strict status",inputs.status,"FROZEN_ACCEPTED_IMPORTS_ONLY");
 ck("plan strict status",plan.status,"BOUND_13_FULL_IMPORTS_FIRST_COMPILE_AND_SAME_OBJECT_OFFICIAL_PENDING_ACTIVATION");
 ck("compile contract strict status",contract.status,plan.status);
 ck("source count35 and separate APIs",[binding.protected_paths,binding.distinct_payloads,contract.source_API_roles_alias_one_exact_Root_record],[35,35,false]);
 for(const[field,p]of Object.entries(s.digest_paths))ck("plan current consumed digest "+field,plan[field],f[p].pin.sha256);
 ck("plan current independent digest",plan.source_api_review_sha256,c.source_API.sha256);
 ck("plan current Root digest",plan.source_Root_API_adoption_sha256,c.Root_source_API.sha256);
 for(const r of plan.compile_source_files)ck("installed current file "+r.path,{bytes:r.bytes,sha256:r.sha256,git_blob:r.git_blob},f["compile_source/"+r.path].pin);
 for(const [field,p]of [["harness_sha256","compile_source/harness/compile_new_module.py"],["execution_inputs_sha256","compile_source/harness/execution_inputs.json"],["inventory_sha256","compile_source/harness/import_inventory.json"],["endpoint_plan_sha256","compile_source/harness/endpoint_plan.json"],["requirements_sha256","requirements.json"],["accepted_import_receipt_sha256","accepted_imports.json"]])ck("contract current "+field,contract[field],f[p].pin.sha256);
 ck("contract current Root commit",contract.Root_source_API_commit,c.Root_source_API_commit);
 ck("contract120/300",[contract.compiler_timeout_seconds,contract.first_timeout_seconds,contract.scheduled_proof_stage_budget_seconds],[120,120,300]);
 const endpoints=o["compile_source/harness/endpoint_plan.json"];
 ck("four exact ordered endpoint rows",endpoints.endpoints.map(x=>x.qualified_name),c.endpoints);
 ck("all endpoint metadata counts",[endpoints.endpoint_count,plan.endpoint_count,contract.endpoint_count,s.required_operations_fields.endpoint_count,s.required_decoder_fields.endpoint_count],[4,4,4,4,4]);
 ck("fresh exact four-endpoint query",plan.fresh_imported_audit_query,"import "+c.module+"\n"+c.endpoints.map(x=>"#print axioms "+x).join("\n")+"\n");
 ck("compiler planned command",plan.compiler_command,["python3","-B",c.runtime+"/harness/compile_new_module.py",c.module,"--group",c.name,"--seconds","120","--stack-kib","262144"]);
 ck("strict resource tuple",[plan.first_timeout_seconds,plan.official_timeout_by_stage,plan.scheduled_proof_stage_budget_seconds,plan.compile_child_outer_timeout_seconds,plan.official_child_outer_timeout_seconds,plan.address_space_limit_bytes,plan.lean_threads,plan.stack_kib,plan.warning_as_error],[120,{official_kernel_replay:120,imported_axiom_audit:60},300,180,240,8589934592,1,262144,true]);
 ck("source parent exact inventory",[plan.parent_source_files,parent.files.length,parent.commit,parent.prefix],[3,3,c.source_commit,c.source_prefix]);
 ck("parent source actual three identities",parent.files.map(x=>[x.path,x.git_blob]),[[c.name+".lean",c.source.git_blob],["exact_two_identifier_delta.json","0d400ba843eb0effecaf69ab8b90741262edd637"],["static_identifier_finding.json","b1cea670f0499ab2b49212a6d594161b94d6d290"]]);
 ck("two exact workflow source selectors",f["workflow.yml.draft"].raw.split(c.source_prefix).length-1,2);
 ck("source parent excludes broader numeric source directory",c.source_prefix.endsWith("/prerequisite_repair"),true);
 for(const p of ["download_bootstrap_artifacts.py","restore_runtime_portable.py"])ck("required helper alias "+p,f["helpers/"+p].pin,f[p].pin);
 const declared=o["metadata/named_dispatch_fields.json"];
 ck("27 exact dispatch fields",declared.bindings.length,27);
 for(const r of declared.bindings)ck("dispatch current identity "+r.field,r.identity,r.path==="source_manifest.json"?null:f[r.path].pin);
 for(const[path,spans]of Object.entries({
 "compile_source/harness/compile_new_module.py":[f["accepted_imports.json"].pin.sha256,f["compile_source/harness/execution_inputs.json"].pin.sha256,'len(rows)!=26 or len({row["path"] for row in rows})!=26','len(rows)!=35 or len({row["path"] for row in rows})!=35','default=120'],
 "restore_inputs.py":[f["requirements.json"].pin.sha256,f["checkout_payload_index.json"].pin.sha256,"CHECKOUT_INDEX_BYTES = "+f["checkout_payload_index.json"].pin.bytes,c.checkout.tree,"len(index['entries']) == 20","index['entry_count'] == 20","index['total_payload_bytes'] == 1256102","index['maximum_payload_bytes'] == 800836","len(contents) == int('35')","requirements['status'] == 'BOUND_EXACT_ACCEPTED_CORE_INPUTS'"],
 "require_actual_dependencies.py":["source_review['subject_commit']",c.source_API_selectors.schema,c.Root_source_API_selectors.schema,c.source_API_commit,c.Root_source_API_commit,"source_review['ordered_endpoints']","len(contents) == 35","len(git_rows) == 20","len(index['entries']) == 20","transport['checkout']['unique_payloads'] == 20","source_inventory['source_bytes'] == 13511","root_review_raw != source_review_raw"],
 "install_new_source.py":[f["compile_source/first_compile_contract.json"].pin.sha256,c.source.sha256,c.source_API_status,c.source_commit],
 "official/run_same_object.py":[f["official/replay_owned_module.py"].pin.sha256,"SOURCE_BYTES = 13511","cr['timeout_seconds'] == 120","{'official_kernel_replay': 120, 'imported_axiom_audit': 60}","'timeout_seconds': step['timeout_seconds']","fresh_endpoint_audits=4","'fresh_endpoint_audits': 4","endpoint['endpoint_count'] == 4",JSON.stringify(c.short_endpoints).replaceAll(",",", ")],
 "official/replay_owned_module.py":["TIMEOUTS={'official_kernel_replay':120,'imported_axiom_audit':60}","timeout=TIMEOUTS[kind]","'timeout_seconds':TIMEOUTS[kind]"],
 "run_first_compile.py":[f["plan.json"].pin.sha256,c.source.sha256,c.source_API.sha256,"plan['source_bytes'] == 13511","len(parent_inventory['files']) == 3","'target_axiom_print_commands': 4","official['fresh_endpoint_audits'] == 4","'fresh_endpoint_audits': 4","cr['timeout_seconds'] == 120","plan['first_timeout_seconds'] == 120","'--seconds', '120'","STATE / 'official_wrapper.log', 240","plan['endpoint_count'] == 4",JSON.stringify(c.endpoints)]
 }))for(const span of spans)has(path,span,path+" current consumed literal "+span);
 const projection=o["owned_decoder/role_projection.json"],dec=o["owned_decoder/binding_contract.json"];
 ck("37 ordered diagnostic roles",[projection.roles.length,projection.role_count],[37,37]);
 ck("37 unique role keys",new Set(projection.roles.map(x=>x.role)).size,37);
 ck("37 unique current paths",new Set(projection.roles.map(x=>x.canonical_expected_path)).size,37);
 ck("projection producer current",projection.producer,{path:"print_retained_diagnostics.py",...f["print_retained_diagnostics.py"].pin});
 ck("projection decoder current",projection.decoder,{path:"owned_decoder/decode_owned_original.js",...f["owned_decoder/decode_owned_original.js"].pin});
 ck("current decoder contract source",dec.decoder,{path:"owned_decoder/decode_owned_original.js",...f["owned_decoder/decode_owned_original.js"].pin});
 ck("current decoder dependency guard",dec.current_dependency_guard_sha256,f["require_actual_dependencies.py"].pin.sha256);
 ck("current decoder role projection",dec.current_role_projection,{path:"owned_decoder/role_projection.json",...f["owned_decoder/role_projection.json"].pin});
 ck("current intake projection",o["original_intake_contract.json"].fixed_role_projection,{path:"owned_decoder/role_projection.json",...f["owned_decoder/role_projection.json"].pin});
 for(const r of projection.roles){has("print_retained_diagnostics.py",r.python_expression,"current producer role "+r.role);has("owned_decoder/decode_owned_original.js",r.javascript_expression,"current decoder role "+r.role);}
 for(const p of ["print_retained_diagnostics.py","owned_decoder/decode_owned_original.js"]){has(p,c.protocol,"current protocol "+p);has(p,c.package,"current package "+p);has(p,c.runtime,"current runtime "+p);}
 ck("maximum diagnostic budgets",[s.required_decoder_fields.maximum_file_bytes,s.required_decoder_fields.maximum_total_bytes,s.required_decoder_fields.maximum_original_log_utf8_bytes,s.required_decoder_fields.chunk_bytes],[4194304,16777216,67108864,3072]);
 ck("current ops requested status",s.required_operations_fields.status,plan.required_review_status);
 ck("current decoder requested status",s.required_decoder_fields.status,plan.required_decoder_status);
 ck("current unique API authorities",s.required_operations_fields.source_API_unique_authority_count,2);
 ck("all current actual fields null",["actual_source_commit","actual_run_id","actual_job_id","actual_object","actual_compile_receipt","actual_kernel_receipt","actual_axiom_receipt"].map(k=>s.required_operations_fields[k]),Array(7).fill(null));
 ck("all current invocation counters zero",["compiler_calls","kernel_calls","producer_calls","original_log_reads","archive_reads","decoder_evaluation_calls","old_import_compiles","old_proof_replays"].map(k=>s.required_operations_fields[k]),Array(8).fill(0));
 ck("inert source boundary",[s.required_operations_fields.source_only,s.required_operations_fields.execution_authorized,s.required_operations_fields.full_kernel_acceptance],[true,false,false]);
 return {schema:"p196.positive_isolation26.current_static_bindings.v1",scope:"New metadata and consumed-source literals only; no subject evaluation or accepted proof replay.",checks,passed:checks.filter(x=>x.pass).length,failed:failures.length,failures,program_evaluation_calls:0,compiler_calls:0,decoder_calls:0,old_checks_replayed:0};
}
return inspectPositiveIsolationCurrentBindings;
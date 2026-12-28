function checkThirdRepresentationSharingControls(s,donor,inputs,H){
 const f=s.files,o=s.objects,c=s.config,rows=[];
 function eq(label,actual,expected){const a=JSON.stringify(actual),b=JSON.stringify(expected),pass=a===b;const compact=(value,raw)=>typeof raw==="string"&&raw.length>512?{value_type:Array.isArray(value)?"array":typeof value,exact_serialized_identity:H.pinText(raw)}:value;rows.push({label,pass,actual:compact(actual,a),expected:compact(expected,b)});}
 function ok(label,value,detail=null){rows.push({label,pass:value===true,detail});}
 function has(path,label,text){ok(label,typeof f[path]?.raw==="string"&&f[path].raw.includes(text),{path,required_text:text});}
 const pin=p=>f[p].pin,js=p=>o[p]||JSON.parse(f[p].raw),get=(x,path)=>path.split(".").reduce((a,k)=>a?.[k],x);
 const req=js("requirements.json"),inv=js("compile_source/harness/import_inventory.json"),exec=js("compile_source/harness/execution_inputs.json"),accepted=js("accepted_imports.json"),sourceInv=js("reference/accepted_source_inventory.json"),plan=js("plan.json"),contracts=js("acceptance_contracts.json"),binding=js("dependency_binding.json"),index=js("checkout_payload_index.json"),shape=js("expected_official_protection_shape.json"),parent=js("history/parent_source_inventory.json");
 const oldInv=donor["reference/accepted_source_inventory.json"].data;
 eq("unchanged exact thirteen accepted module rows",sourceInv.modules,oldInv.modules);
 eq("current runtime inventory has same accepted rows",inv.modules,sourceInv.modules);
 eq("source-only direct import",inv.direct_p196_imports,[c.direct_import]);
 eq("source inventory direct import",sourceInv.direct_p196_imports,[c.direct_import]);
 eq("accepted module counts",[inv.required_dependency_modules,inv.accepted_dependency_modules,inv.modules.length,sourceInv.accepted_import_module_count],[13,13,13,13]);
 eq("target closure counts",[inv.prospective_total_module_closure,sourceInv.target_closure_module_count,req.target_closure,exec.complete_closure_count],[14,14,14,14]);
 eq("pending dependency array",inv.pending_full_dependency_modules,[]);
 ok("pending dependency field is an array",Array.isArray(inv.pending_full_dependency_modules));
 for(const p of ["run_first_compile.py","official/run_same_object.py"]){
  has(p,"strict empty-array guard "+p,"inventory['pending_full_dependency_modules'] == []");
  ok("numeric-zero guard absent "+p,!f[p].raw.includes("inventory['pending_full_dependency_modules'] == 0"));
 }
 eq("exact current source metadata",[inv.source_bytes,inv.source_sha256,sourceInv.source_bytes,sourceInv.source_sha256],[c.source.bytes,c.source.sha256,c.source.bytes,c.source.sha256]);
 eq("exact source alias pin",pin("compile_source/"+c.name+".lean.txt"),c.source);
 ok("source alias complete text",f["compile_source/"+c.name+".lean.txt"].raw===inputs.source.raw);
 eq("current source parent commit",parent.commit,c.source_commit);
 eq("current source parent alias",parent.source_commit,c.source_commit);
 eq("current source parent prefix",parent.prefix,c.source_prefix);
 eq("current source parent count",parent.files.length,16);
 eq("configured parent count",c.parent_source_files,16);
 const parentPaths=parent.files.map(x=>x.path);eq("parent file uniqueness",new Set(parentPaths).size,16);
 has("run_first_compile.py","coordinator consumes exact parent cardinality","len(parent_inventory['files']) == 16");
 has("workflow.yml.draft","sparse checkout includes entire exact source parent",c.source_prefix);
 eq("two bootstrap downloader aliases",pin("download_bootstrap_artifacts.py"),pin("helpers/download_bootstrap_artifacts.py"));
 eq("two portable restorer aliases",pin("restore_runtime_portable.py"),pin("helpers/restore_runtime_portable.py"));
 eq("strict restoration status",req.status,"BOUND_EXACT_ACCEPTED_CORE_INPUTS");
 eq("source API review pending flag",req.source_api_review_pending,false);
 eq("execution API review pending flag",exec.source_api_review_pending,false);
 has("restore_inputs.py","restorer strict current status","requirements['status'] == 'BOUND_EXACT_ACCEPTED_CORE_INPUTS'");
 const contentKeys=Object.keys(req.contents),destKeys=new Set(req.destinations.map(x=>x.path));
 eq("restoration destination count",req.required_paths,req.destinations.length);
 eq("restoration destinations unique",destKeys.size,req.destinations.length);
 eq("content dictionary count",req.distinct_payloads,contentKeys.length);
 eq("current plan content count",plan.distinct_payloads,contentKeys.length);
 eq("current binding content count",binding.distinct_payloads,contentKeys.length);
 eq("current restoration count",req.destinations.length,c.restoration_paths);
 eq("current compile protection count",exec.protected_files.length+1,c.compile_protections);
 eq("current official protection count",shape.expected_complete_count,c.official_protections);
 eq("official original map",shape.original_fixed_files,exec.protected_files);
 eq("official new path count",shape.newly_bound_paths.length,23);
 eq("official total cardinality",shape.expected_complete_count,exec.protected_files.length+23);
 eq("execution protected map",exec.protected_files,req.destinations.map(({path,sha256,bytes})=>({path,sha256,bytes})));
 for(const dst of req.destinations){const ct=req.contents[dst.content_key];ok("restored body exists "+dst.path,!!ct);if(ct){eq("restored body pin "+dst.path,[ct.sha256,ct.bytes],[dst.sha256,dst.bytes]);}}
 eq("restored byte sum",req.required_bytes,req.destinations.reduce((n,r)=>n+r.bytes,0));
 eq("unique byte sum",req.unique_bytes,Object.values(req.contents).reduce((n,r)=>n+r.bytes,0));
 eq("accepted physical import map count",accepted.protected_files.length,26);
 eq("accepted pair map",accepted.protected_files,sourceInv.modules.flatMap(r=>["source","object"].map(role=>({path:"/workspace/scratch/41adaf5a294f/"+r[role],sha256:r[role+"_sha256"],bytes:r[role+"_bytes"]}))));
 eq("accepted inventory hash",accepted.source_inventory_sha256,pin("reference/accepted_source_inventory.json").sha256);
 eq("execution inventory hash",exec.import_inventory_sha256,pin("compile_source/harness/import_inventory.json").sha256);
 eq("execution requirements hash",exec.requirements_sha256,pin("requirements.json").sha256);
 const gitRows=Object.values(req.contents).filter(x=>x.kind==="git_blob").map(x=>({sha256:x.sha256,git_blob:x.blob,bytes:x.bytes})).sort((a,b)=>a.sha256.localeCompare(b.sha256));
 eq("checkout rows exact",index.entries,gitRows);
 eq("checkout count",index.entry_count,gitRows.length);
 eq("checkout bytes",index.total_payload_bytes,gitRows.reduce((n,r)=>n+r.bytes,0));
 eq("checkout maximum",index.maximum_payload_bytes,Math.max(...gitRows.map(r=>r.bytes)));
 eq("checkout tree",[index.git_tree,plan.checkout_payload_tree],[c.checkout.tree,c.checkout.tree]);
 for(const r of gitRows)eq("checkout body alias "+r.sha256,pin("checkout_payloads/"+r.sha256),{bytes:r.bytes,sha256:r.sha256,git_blob:r.git_blob});
 for(const [key,path]of Object.entries(s.digest_paths))eq("operative plan pin "+key,plan[key],pin(path).sha256);
 eq("nested decoder identity",plan.owned_stdout_decoder,{path:"owned_decoder/decode_owned_original.js",...pin("owned_decoder/decode_owned_original.js"),function_name:c.decoder_function});
 eq("nested producer hash",plan.stdout_diagnostic.sha256,pin("print_retained_diagnostics.py").sha256);
 has("run_first_compile.py","coordinator operative plan hash","PLAN_SHA = '"+pin("plan.json").sha256+"'");
 has("compile_source/harness/compile_new_module.py","compiler operative accepted receipt",pin("accepted_imports.json").sha256);
 has("compile_source/harness/compile_new_module.py","compiler operative execution map",pin("compile_source/harness/execution_inputs.json").sha256);
 for(const p of ["restore_inputs.py","require_actual_dependencies.py"]){has(p,"current package scope "+p,c.package);}
 has("restore_inputs.py","operative checkout tree",c.checkout.tree);
 has("restore_inputs.py","operative checkout index hash",pin("checkout_payload_index.json").sha256);
 has("restore_inputs.py","operative requirements hash",pin("requirements.json").sha256);
 has("install_new_source.py","operative compile contract",pin("compile_source/first_compile_contract.json").sha256);
 has("official/run_same_object.py","operative official helper",pin("official/replay_owned_module.py").sha256);
 eq("official helper unchanged",pin("official/replay_owned_module.py"),donor["official/replay_owned_module.py"].pin);
 for(const key of ["compiler_timeout_seconds","same_object_kernel_timeout_seconds","fresh_imported_axiom_timeout_seconds","address_space_limit_bytes","lean_threads","stack_kib","warning_as_error","compile_child_outer_timeout_seconds","official_child_outer_timeout_seconds"])eq("plan resource "+key,plan[key],s.resources[key]);
 eq("same source module",plan.module,c.module);eq("two endpoint list",plan.endpoints,c.endpoints);eq("endpoint count",plan.endpoint_count,2);
 eq("new source attempts",plan.current_source_attempts,0);eq("old attempt count",plan.old_target_attempts,4);
 eq("four exact closed prior scopes",plan.closed_prior_scopes,c.closed_prior_target_scopes);
 for(const r of plan.closed_prior_scopes)eq("permanently closed prior "+r.run_id,[r.original,r.observer,r.decoder,r.archive,r.permanently_closed],[1,1,1,0,true]);
 eq("new actual tuple",c.actual,{source_commit:null,run_id:null,job_id:null,object:null,compile_receipt:null,kernel_receipt:null,axiom_receipt:null});
 const peer=inputs.source_API.data,root=inputs.Root_source_API.data;
 for(const [key,value]of Object.entries(contracts.source_api.required_fields)){eq("current peer selector "+key,peer[key],value);eq("peer selector type "+key,Array.isArray(peer[key])?"array":typeof peer[key],Array.isArray(value)?"array":typeof value);}
 for(const [key,value]of Object.entries(contracts.Root_source_api.required_fields)){eq("current Root selector "+key,root[key],value);eq("Root selector type "+key,Array.isArray(root[key])?"array":typeof root[key],Array.isArray(value)?"array":typeof value);}
 eq("current peer identity",pin("compile_source/independent_source_API_review.json"),c.source_API);
 eq("current Root identity",pin("reference/current_Root_source_API_review.json"),c.Root_source_API);
 eq("current distinct records flag",contracts.source_API_roles_alias_one_exact_Root_record,false);
 eq("current authority count",plan.source_API_unique_authority_count,2);
 ok("peer and Root bytes distinct",c.source_API.sha256!==c.Root_source_API.sha256);
 has("require_actual_dependencies.py","exact current peer schema",c.source_API_schema);
 has("require_actual_dependencies.py","exact current Root schema",c.Root_source_API_schema);
 has("require_actual_dependencies.py","exact current peer status",c.source_API_status);
 has("require_actual_dependencies.py","exact current Root status",c.Root_source_API_status);
 const roleProjection=js("owned_decoder/role_projection.json"),dc=js("owned_decoder/binding_contract.json");
 eq("decoder function",dc.function_name,c.decoder_function);
 eq("decoder source descriptor",dc.decoder,{path:"owned_decoder/decode_owned_original.js",...pin("owned_decoder/decode_owned_original.js")});
 eq("decoder producer descriptor",dc.producer,{path:"print_retained_diagnostics.py",...pin("print_retained_diagnostics.py")});
 eq("decoder source scope",dc.scope.source,c.source);
 eq("decoder endpoints",dc.scope.endpoints,c.endpoints);
 eq("decoder protocol",dc.protocol,c.protocol);
 has("owned_decoder/decode_owned_original.js","distinct decoder function",c.decoder_function);
 has("owned_decoder/decode_owned_original.js","distinct decoder protocol",c.protocol);
 eq("no log semantic parsing",s.diagnostic_progress_policy.decoder_never_evaluates_or_classifies_compiler_log,true);
 eq("no marker localization",s.diagnostic_progress_policy.marker_absence_is_not_failure_localization,true);
 has("workflow.yml.draft","exact branch",c.branch);
 has("workflow.yml.draft","exact source package",c.package);
 has("workflow.yml.draft","distinct concurrency scope",c.branch.replace("research/","research-"));
 for(const p of ["run_first_compile.py","official/run_same_object.py"]){
  const selectors=[...new Set([...f[p].raw.matchAll(/\breview\['([^']+)'\]/g)].map(m=>m[1]))];
  for(const key of selectors)ok("current consumer field available "+p+" "+key,key==="reviewed_commit"||Object.prototype.hasOwnProperty.call(s.required_operations_fields,key));
 }
 eq("dispatch bindings count",js("metadata/named_dispatch_fields.json").bindings.length,27);
 for(const x of js("metadata/named_dispatch_fields.json").bindings)if(x.path!=="source_manifest.json")eq("dispatch identity "+x.path,x.identity,pin(x.path));
 for(const d of s.derivations){let t=f[d.path].raw;for(let i=d.operations.length-1;i>=0;i--){const op=d.operations[i];for(let j=op.result_offsets.length-1;j>=0;j--){const at=op.result_offsets[j];if(t.slice(at,at+op.to.length)!==op.to){ok("inverse position "+d.path,false);break;}t=t.slice(0,at)+op.from+t.slice(at+op.to.length);}}eq("complete program inverse "+d.path,H.pinText(t),d.donor);}
 const passed=rows.filter(r=>r.pass).length;
 return{schema:c.base_schema+"-current-static-control-checks-v1",metadata_only:true,subject_calls:0,total:rows.length,passed,failed:rows.length-passed,rows};
}
return checkThirdRepresentationSharingControls;

function checkCanonicalInferredBindings(s,d,inputs,parent,H,T){
 const rows=[];function norm(v){return Array.isArray(v)?v.map(norm):v&&typeof v==="object"?Object.fromEntries(Object.keys(v).sort().map(k=>[k,norm(v[k])])):v;}
 const equal=(a,b)=>JSON.stringify(norm(a))===JSON.stringify(norm(b));
 function compact(v){const t=JSON.stringify(v);return t&&t.length>900?{serialized_bytes:H.pinText(t).bytes,serialized_sha256:H.pinText(t).sha256}:v;}
 const check=(id,a,b)=>rows.push({id,pass:equal(a,b),actual:compact(a),expected:compact(b)});
 const f=s.files,c=s.config,read=p=>JSON.parse(f[p].raw),pin=p=>f[p].pin;
 const req=read("requirements.json"),exe=read("compile_source/harness/execution_inputs.json"),inv=read("compile_source/harness/import_inventory.json"),srcinv=read("reference/accepted_source_inventory.json"),idx=read("checkout_payload_index.json"),cc=read("compile_source/first_compile_contract.json"),contracts=read("acceptance_contracts.json"),binding=read("dependency_binding.json"),peer=JSON.parse(inputs.peer.raw),root=JSON.parse(inputs.Root.raw),plan=read("plan.json"),projection=read("owned_decoder/role_projection.json");
 check("source aliases exact",["compile_source/Batch31SymbolEightParityDFA0001.lean.txt","source/Batch31SymbolEightParityDFA0001.lean"].map(p=>pin(p)),[c.source,c.source]);
 check("source publication",contracts.current_publication.commit,c.source_commit);
 for(const [who,obj,fields]of[["peer",peer,c.current_source_API_selectors],["Root",root,c.current_Root_API_selectors]])for(const[k,v]of Object.entries(fields))check(who+"."+k,obj[k],v);
 check("peer API descriptor",pin("compile_source/independent_source_API_review.json"),inputs.peer.pin);
 check("Root API descriptor",pin("reference/current_Root_source_API_review.json"),inputs.Root.pin);
 check("Root nested peer commit",root.independent_source_API.publication.commit,c.source_API.commit);
 check("Root nested peer body",root.independent_source_API.records["independent_source_API_review.json"],inputs.peer.pin);
 check("peer endpoint order",peer.public_endpoints.map(x=>x.name),c.endpoints);
 check("peer ordered endpoints",peer.ordered_endpoints,c.endpoints);
 check("Root previous source fields",[root.previous_source_bytes,root.previous_source_git,root.previous_source_sha256],[d.config.source.bytes,d.config.source.git_blob,d.config.source.sha256]);
 check("distinct API authorities",c.source_API.commit!==c.Root_source_API.commit&&inputs.peer.raw!==inputs.Root.raw,true);
 check("API fields counts",[Object.keys(c.current_source_API_selectors).length,Object.keys(c.current_Root_API_selectors).length],[63,63]);
 for(const[p,obj]of[["import inventory",inv],["source inventory",srcinv]]){
  check(p+" target",[obj.module,obj.source_bytes,obj.source_sha256],[c.module,c.source.bytes,c.source.sha256]);
  check(p+" direct imports",obj.direct_p196_imports,c.direct_imports);
 }
 check("16 unchanged import rows",inv.modules,JSON.parse(d.files["compile_source/harness/import_inventory.json"].raw).modules);
 check("16 unchanged source rows",srcinv.modules,JSON.parse(d.files["reference/accepted_source_inventory.json"].raw).modules);
 check("pending inventory exact empty array",inv.pending_full_dependency_modules,[]);
 check("inventory counts",[inv.accepted_dependency_modules,inv.required_dependency_modules,inv.prospective_total_module_closure],[16,16,17]);
 check("accepted receipt exact bytes",pin("accepted_imports.json"),d.files["accepted_imports.json"].pin);
 check("restoration counts",[req.destinations.length,Object.keys(req.contents).length,req.required_paths,req.distinct_payloads],[44,44,44,44]);
 check("restoration protected rows",exe.protected_files,req.destinations.map(({path,bytes,sha256})=>({path,bytes,sha256})));
 check("restoration bytes",req.required_bytes,req.destinations.reduce((n,x)=>n+x.bytes,0));
 check("unique restored bytes",req.unique_bytes,Object.values(req.contents).reduce((n,x)=>n+x.bytes,0));
 for(const row of req.destinations){check("destination content "+row.path,[req.contents[row.content_key]?.sha256,req.contents[row.content_key]?.bytes],[row.sha256,row.bytes]);}
 const pairPaths=new Set();for(const row of inv.modules)for(const kind of["source","object"])if(row[kind+"_path"])pairPaths.add(row[kind+"_path"]);
 check("inventory module count",inv.modules.length,16);
 check("unchanged dependency pair pins",binding.accepted_module_pins,JSON.parse(d.files["dependency_binding.json"].raw).accepted_module_pins);
 check("target absent from imported modules",inv.modules.some(x=>(x.module||x.name)===c.module),false);
 const gitEntries=Object.entries(req.contents).filter(([,v])=>v.kind==="git_blob").map(([sha256,v])=>({sha256,git_blob:v.blob,bytes:v.bytes})).sort((a,b)=>a.sha256.localeCompare(b.sha256));
 check("checkout entries",idx.entries,gitEntries);check("checkout count",idx.entries.length,29);
 check("checkout total",idx.total_payload_bytes,gitEntries.reduce((n,x)=>n+x.bytes,0));
 check("checkout max",idx.maximum_payload_bytes,Math.max(...gitEntries.map(x=>x.bytes)));
 check("checkout tree",idx.git_tree,T(gitEntries.map(x=>({path:x.sha256,mode:"100644",git_blob:x.git_blob})),H).tree);
 for(const row of gitEntries)check("checkout alias "+row.sha256,pin("checkout_payloads/"+row.sha256),{bytes:row.bytes,sha256:row.sha256,git_blob:row.git_blob});
 check("checkout current source API bodies",gitEntries.filter(x=>[c.source_API.sha256,c.Root_source_API.sha256].includes(x.sha256)).length,2);
 check("parent source inventory",read("history/parent_source_inventory.json").files,parent.files);
 check("parent exact commit",[read("history/parent_source_inventory.json").commit,plan.compile_preparation_commit],[c.source_commit,c.source_commit]);
 check("parent exact prefix",[read("history/parent_source_inventory.json").prefix,plan.parent_source_prefix],[c.source_prefix,c.source_prefix]);
 check("parent source count",plan.parent_source_files.length,13);
 for(const row of parent.files)check("parent source alias "+row.path,pin("prepared_source/"+row.path),{bytes:row.bytes,sha256:row.sha256,git_blob:row.git_blob});
 for(const[k,p]of Object.entries(s.plan_field_files))check("plan digest "+k,plan[k],pin(p).sha256);
 for(const[k,p]of[["harness_sha256","compile_source/harness/compile_new_module.py"],["execution_inputs_sha256","compile_source/harness/execution_inputs.json"],["inventory_sha256","compile_source/harness/import_inventory.json"],["endpoint_plan_sha256","compile_source/harness/endpoint_plan.json"],["requirements_sha256","requirements.json"],["accepted_import_receipt_sha256","accepted_imports.json"]])check("compile contract "+k,cc[k],pin(p).sha256);
 check("execution source identity",[exe.source_bytes,exe.source_sha256],[c.source.bytes,c.source.sha256]);
 check("execution requirements",exe.requirements_sha256,pin("requirements.json").sha256);
 check("execution inventory",exe.import_inventory_sha256,pin("compile_source/harness/import_inventory.json").sha256);
 const protection=read("expected_official_protection_shape.json");
 check("official fixed map",protection.original_fixed_files,exe.protected_files);
 check("official complete count",[protection.original_fixed_count,protection.expected_complete_count],[44,67]);
 check("compile protection count",plan.prospective_compile_protection_entries,45);
 check("resource policy",[plan.compiler_timeout_seconds,plan.kernel_timeout_seconds,plan.fresh_axiom_timeout_seconds,plan.address_space_limit_bytes,plan.lean_threads,plan.stack_kib,plan.warning_as_error],[120,120,60,8589934592,1,262144,true]);
 check("official stage overrides",plan.official_timeout_by_stage,{official_kernel_replay:120,imported_axiom_audit:60});
 check("endpoint plan order",read("compile_source/harness/endpoint_plan.json").endpoints.map(x=>x.qualified_name),c.endpoints);
 check("endpoint counters",[plan.endpoint_count,plan.planned_fresh_endpoint_count,plan.target_axiom_print_commands],[6,6,6]);
 check("fresh source options unchanged",read("compile_source/harness/endpoint_plan.json").expected_axioms_policy_is_allowance,true);
 check("forbidden trust preserved",read("compile_source/harness/endpoint_plan.json").forbidden_axioms,["sorryAx","Lean.ofReduceBool"]);
 check("scope paths",[plan.package,plan.branch,plan.workflow_path],[c.package,c.branch,c.workflow_path]);
 check("current source pin",[plan.source_bytes,plan.source_sha256,plan.source_git_blob],[c.source.bytes,c.source.sha256,c.source.git_blob]);
 check("unallocated current actual",[plan.actual_source_commit,plan.actual_run_id,plan.actual_job_id,plan.actual_object],[null,null,null,null]);
 check("closed scope count",Object.keys(plan.closed_prior_scopes).length,3);
 for(const[k,v]of Object.entries(plan.closed_prior_scopes))check("closed scope "+k,[v.original,v.observer,v.decoder,v.closed],[1,1,1,true]);
 check("old target count",plan.old_target_attempts,3);check("old compiler count",plan.prior_Lean_compiler_invocations,2);
 const decoder=f["owned_decoder/decode_owned_original.js"].raw,producer=f["print_retained_diagnostics.py"].raw,coordinator=f["run_first_compile.py"].raw,official=f["official/run_same_object.py"].raw,restorer=f["restore_inputs.py"].raw,guard=f["require_actual_dependencies.py"].raw,compiler=f["compile_source/harness/compile_new_module.py"].raw;
 check("coordinator empty-list guard",coordinator.includes("inventory['pending_full_dependency_modules'] == []"),true);
 check("official empty-list guard",official.includes("inventory['pending_full_dependency_modules'] == []"),true);
 check("no numeric-zero pending guard",[coordinator,official].some(x=>/inventory\['pending_full_dependency_modules'\]\s*==\s*0/.test(x)),false);
 check("coordinator reviewed_commit consumer",coordinator.includes("dispatch['expected_parent'] == review['reviewed_commit']"),true);
 check("coordinator exact plan constant",coordinator.includes("PLAN_SHA = '"+pin("plan.json").sha256+"'"),true);
 check("parent count consumer",coordinator.includes("PARENT_SOURCE_COUNT = int('13')"),true);
 check("restorer requirements digest",restorer.includes(pin("requirements.json").sha256),true);
 check("restorer checkout digest",restorer.includes(pin("checkout_payload_index.json").sha256),true);
 check("restorer checkout bytes",restorer.includes("CHECKOUT_INDEX_BYTES = "+pin("checkout_payload_index.json").bytes),true);
 check("restorer checkout total",restorer.includes("== "+idx.total_payload_bytes+" and"),true);
 check("restorer checkout tree",restorer.includes(idx.git_tree),true);
 check("compiler execution input digest",compiler.includes(pin("compile_source/harness/execution_inputs.json").sha256),true);
 check("installer compile contract digest",f["install_new_source.py"].raw.includes(pin("compile_source/first_compile_contract.json").sha256),true);
 check("official stage timeout assignment",official.includes("helper.TIMEOUTS = {'official_kernel_replay': 120, 'imported_axiom_audit': 60}"),true);
 check("current decoder function",decoder.includes("function "+c.decoder_function+"("),true);
 check("decoder protocol",decoder.includes(c.protocol),true);check("producer protocol",producer.includes(c.protocol),true);
 check("decoder contract target identity",read("owned_decoder/binding_contract.json").scope.source,c.source);
 check("opaque errors retained",equal(f["official/replay_owned_module.py"].pin,d.files["official/replay_owned_module.py"].pin),true);
 check("no unavailable peer selectors",["source_review['namespace']","source_review['direct_import_names']"].some(x=>guard.includes(x)),false);
 check("no unavailable Root selectors",["root_review['public_endpoints']","root_review['previous_source']","root_review['independent_source_API']['commit']","root_review['independent_source_API']['review']"].some(x=>guard.includes(x)),false);
 check("nested actual Root receipt consumer",guard.includes("root_review['independent_source_API']['records']['independent_source_API_review.json'][key]"),true);
 check("current API field loops",["contracts['source_api']['required_fields'].items()","root_contract['required_fields'].items()"].every(x=>guard.includes(x)),true);
 check("current exact guard body",guard.includes(s.exact_API_guard_after),true);
 check("current API distinct statuses",[contracts.source_api.required_status,contracts.Root_source_api.required_fields.status],[c.source_API.status,c.Root_source_API.status]);
 check("literal previous-source custody consumers",guard.includes("root_review['previous_source_bytes'] == source_review['previous_source_bytes'] == 12060"),true);
 const dispatch=read("metadata/named_dispatch_fields.json");
 check("dispatch count",dispatch.bindings.length,27);
 for(const row of dispatch.bindings)check("dispatch "+row.field,row.identity,row.path==="source_manifest.json"?null:pin(row.path));
 for(const rec of s.derivations.programs){
  let value=d.files[rec.path].raw;for(const op of rec.operations){check("operation occurrences "+rec.path+"/"+op.label,value.split(op.before).length-1,op.count);value=value.split(op.before).join(op.after);}
  check("program exact forward "+rec.path,value,f[rec.path].raw);check("program exact current pin "+rec.path,rec.current,pin(rec.path));
  let back=value;for(let k=rec.operations.length-1;k>=0;k--){const op=rec.operations[k];for(let i=op.positions.length-1;i>=0;i--){const at=op.positions[i]+i*(op.after.length-op.before.length);if(back.slice(at,at+op.after.length)!==op.after){check("inverse span "+rec.path+"/"+k,false,true);break;}back=back.slice(0,at)+op.before+back.slice(at+op.after.length);}}
  check("program exact inverse "+rec.path,back,d.files[rec.path].raw);
 }
 check("derivative count",s.derivations.programs.length,10);
 check("official helper exact",pin("official/replay_owned_module.py"),d.files["official/replay_owned_module.py"].pin);
 for(const p of ["download_bootstrap_artifacts.py","restore_runtime_portable.py","helpers/download_bootstrap_artifacts.py","helpers/restore_runtime_portable.py"])check("bootstrap alias "+p,pin(p),d.files[p].pin);
 check("no metadata token frozen",Object.entries(f).filter(([p,r])=>r.raw&&!/^(donor|history|construction|metadata\/program)/.test(p)).some(([,r])=>r.raw.includes("__CURRENT_INFERRED_PARITY_REPAIR_PLAN_SHA256__")),false);
 return {schema:"p196.canonical_inferred_parity_repair1.author_current_checks.v1",metadata_only:true,source_only:true,subject_calls:0,rows,successes:rows.filter(x=>x.pass).length,failures:rows.filter(x=>!x.pass)};
}
return checkCanonicalInferredBindings;

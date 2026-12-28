function checkCurrentIndexedTreeBindings(s,donor,parent,peer,root,H){
 const rows=[],f=s.files,o=s.objects,c=s.config;
 const norm=x=>Array.isArray(x)?x.map(norm):x&&typeof x==="object"?Object.fromEntries(Object.keys(x).sort().map(k=>[k,norm(x[k])])):x;
 const eq=(a,b)=>JSON.stringify(norm(a))===JSON.stringify(norm(b));
 const val=x=>{const raw=JSON.stringify(x);return raw&&raw.length>900?{encoded_json:H.pinText(raw)}:x;};
 const ck=(name,actual,expected)=>{const pass=eq(actual,expected);rows.push({name,status:pass?"PASS":"FAIL",actual:val(actual),expected:val(expected)});};
 const pin=p=>f[p].pin,raw=p=>f[p].raw;
 ck("Current target source exact",pin("compile_source/"+c.name+".lean.txt"),c.source);
 ck("Current peer body exact",pin("compile_source/independent_source_API_review.json"),c.source_API);
 ck("Current Root body exact",pin("reference/current_Root_source_API_review.json"),c.Root_source_API);
 for(const [k,v]of Object.entries(c.source_API_selectors))ck("Current peer top-level selector "+k,peer[k],v);
 for(const [k,v]of Object.entries(c.Root_source_API_selectors))ck("Current Root top-level selector "+k,root[k],v);
 ck("Current peer field container cardinality",Object.keys(peer.reviewed_fields).length,74);
 ck("Current Root field container cardinality",Object.keys(root.reviewed_fields).length,74);
 for(const[k,v]of Object.entries(c.current_source_API_fields)){ck("Current peer reviewed_fields "+k,peer.reviewed_fields[k],v);ck("Current Root reviewed_fields "+k,root.reviewed_fields[k],v);}
 ck("Current top-level source/API records distinct",c.source_API.git_blob!==c.Root_source_API.git_blob,true);
 ck("Root actual peer linkage",{commit:root.independent_source_API.commit,record:{bytes:root.independent_review.bytes,sha256:root.independent_review.sha256,git_blob:root.independent_review.git_blob}},{commit:c.source_API_commit,record:c.source_API});
 ck("Source/API resources coherent",peer.resources,root.resources);
 ck("Root unchanged limits",{compile:root.resources.compile_seconds,kernel:root.resources.same_object_kernel_seconds,audit:root.resources.fresh_axiom_audit_seconds,memory:root.resources.address_space_bytes,threads:root.resources.threads,stack:root.resources.stack_kib,werror:root.resources.warnings_fatal},{compile:600,kernel:600,audit:60,memory:8589934592,threads:1,stack:262144,werror:true});
 ck("Current peer endpoints",peer.ordered_endpoints.map(x=>x.name),c.endpoints);
 ck("Current Root endpoints",root.endpoints.map(x=>x.name),c.endpoints);
 ck("Current parent inventory count",parent.files.length,21);
 ck("Current parent consumed commit",parent.commit,c.source_commit);
 ck("Current parent consumed prefix",parent.prefix,c.source_prefix);
 ck("Current parent tree",parent.tree,c.source_tree);
 const oldModules=donor["reference/accepted_source_inventory.json"].data.modules;
 ck("Core import count",o["reference/accepted_source_inventory.json"].modules.length,13);
 ck("Core accepted rows reused exactly",o["reference/accepted_source_inventory.json"].modules,oldModules);
 ck("Runtime inventory accepted rows",o["compile_source/harness/import_inventory.json"].modules,oldModules);
 ck("Runtime inventory strict pending array",o["compile_source/harness/import_inventory.json"].pending_full_dependency_modules,[]);
 for(const[k,v]of Object.entries({accepted_dependency_modules:13,required_dependency_modules:13,prospective_total_module_closure:14,module:c.module,source_bytes:c.source.bytes,source_sha256:c.source.sha256}))ck("Runtime inventory "+k,o["compile_source/harness/import_inventory.json"][k],v);
 const req=o["requirements.json"],exec=o["compile_source/harness/execution_inputs.json"],index=o["checkout_payload_index.json"],plan=o["plan.json"];
 ck("Restoration destination count",req.destinations.length,35);ck("Restoration distinct bodies",Object.keys(req.contents).length,35);
 ck("Distinct destinations",new Set(req.destinations.map(x=>x.path)).size,35);
 ck("Execution inputs exact protected map",exec.protected_files,req.destinations.map(({path,bytes,sha256})=>({path,bytes,sha256})));
 ck("Execution requirements pin",exec.requirements_sha256,pin("requirements.json").sha256);
 for(const d of req.destinations){const content=req.contents[d.content_key];ck("Destination content binding "+d.path,content&&{sha256:content.sha256,bytes:content.bytes},{sha256:d.sha256,bytes:d.bytes});}
 const prior=donor["requirements.json"].data.destinations.filter(x=>!x.path.startsWith("/workspace/scratch/41adaf5a294f/"+c.donor.runtime+"/"));
 const retained=req.destinations.filter(x=>!x.path.startsWith("/workspace/scratch/41adaf5a294f/"+c.runtime+"/"));
 ck("Accepted source/object/tool paths preserved",retained,prior);
 ck("Current target evidence paths",req.destinations.length-retained.length,7);
 ck("Checkout payload count",index.entries.length,20);
 ck("Checkout body total",index.entries.reduce((n,x)=>n+x.bytes,0),2844887);
 ck("Checkout maximum",Math.max(...index.entries.map(x=>x.bytes)),1571342);
 for(const d of index.entries)ck("Checkout exact alias "+d.sha256,pin("checkout_payloads/"+d.sha256),{bytes:d.bytes,sha256:d.sha256,git_blob:d.git_blob});
 const pairs=oldModules.flatMap(m=>["source","object"].map(role=>({path:"/workspace/scratch/41adaf5a294f/"+m[role],bytes:m[role+"_bytes"],sha256:m[role+"_sha256"]})));
 ck("Accepted import receipt exact26 paths",o["accepted_imports.json"].protected_files,pairs);
 ck("Compiler protections count",c.compile_protections,36);ck("Official protections count",c.official_protections,58);
 ck("Official base protection map",o["expected_official_protection_shape.json"].original_fixed_files,exec.protected_files);
 ck("Official extra protection count",o["expected_official_protection_shape.json"].newly_bound_paths.length,23);
 ck("Official complete protection count",o["expected_official_protection_shape.json"].expected_complete_count,58);
 for(const[k,p]of Object.entries(s.digest_paths))ck("Plan exact current digest "+k,plan[k],pin(p).sha256);
 ck("Plan own current distinct count",plan.distinct_payloads,35);
 ck("Plan current source",{bytes:plan.source_bytes,git_blob:plan.source_git_blob,sha256:plan.source_sha256},c.source);
 ck("Plan parent source inventory digest",plan.parent_source_inventory_sha256,pin("history/parent_source_inventory.json").sha256);
 ck("Plan parent files",plan.parent_source_files,21);
 ck("Current source and plan endpoints",plan.endpoints,c.endpoints);
 ck("Current endpoint plan",o["compile_source/harness/endpoint_plan.json"].endpoints.map(x=>x.qualified_name),c.endpoints);
 ck("Current endpoint plan count",o["compile_source/harness/endpoint_plan.json"].endpoint_count,2);
 ck("Target print commands",plan.target_axiom_print_commands,2);
 for(const[k,v]of Object.entries(s.resources))ck("Plan unchanged resource "+k,plan[k],v);
 ck("Workflow timeout",plan.workflow_timeout_minutes,75);
 ck("Current Root budget path",c.Root_budget.path,c.source_prefix.replace("/source_preparation","/reviews/independent_source_API_5221f3ec/Root_adoption/Root_source_API_adoption.json"));
 ck("New namespace distinct",c.package!==c.donor.prefix&&c.runtime!==c.donor.runtime&&c.staging!==c.donor.staging,true);
 ck("Five old scopes remain closed",c.closed_prior_target_scopes.map(x=>[x.original,x.observer,x.decoder,x.archive,x.permanently_closed]),Array(5).fill([1,1,1,0,true]));
 ck("Most recent source failure",c.closed_prior_target_scopes.at(-1).run_id,52269236757);
 const codeChecks=[
 ["run_first_compile.py","PLAN_SHA = '"+pin("plan.json").sha256+"'",true],
 ["run_first_compile.py","len(parent_inventory['files']) == 21",true],
 ["run_first_compile.py","inventory['pending_full_dependency_modules'] == []",true],
 ["run_first_compile.py","inventory['pending_full_dependency_modules'] == 0",false],
 ["run_first_compile.py","review['reviewed_commit']",true],
 ["official/run_same_object.py","inventory['pending_full_dependency_modules'] == []",true],
 ["official/run_same_object.py","inventory['pending_full_dependency_modules'] == 0",false],
 ["require_actual_dependencies.py",c.current_API_guard_block,true],
 ["require_actual_dependencies.py","len(expected_fields) == 74",true],
 ["restore_inputs.py","index['total_payload_bytes'] == 2844887",true],
 ["restore_inputs.py","index['maximum_payload_bytes'] == 1571342",true],
 ["restore_inputs.py","len(contents) == int('35')",true],
 ["compile_source/harness/compile_new_module.py",'if sha(target)!=extra["source_sha256"]',true],
 ["workflow.yml.draft",c.branch,true],
 ["workflow.yml.draft",c.package,true],
 ["owned_decoder/decode_owned_original.js",c.decoder_function,true],
 ["owned_decoder/decode_owned_original.js",c.protocol,true],
 ["print_retained_diagnostics.py",c.protocol,true]];
 for(const[p,text,expected]of codeChecks)ck("Current literal guard "+p+" "+text.slice(0,90),raw(p).includes(text),expected);
 ck("Official helper remains exact accepted source",pin("official/replay_owned_module.py"),donor["official/replay_owned_module.py"].pin);
 for(const d of s.derivations){ck("Derivative exact result "+d.path,d.result,pin(d.path));ck("Derivative reversibility recorded "+d.path,d.exact_forward_and_positional_inverse,true);}
 ck("Ten operative program derivatives",s.derivations.length,10);
 ck("Thirty-seven protocol roles",o["owned_decoder/role_projection.json"].roles?.length??o["owned_decoder/role_projection.json"].ordered_roles?.length??o["owned_decoder/binding_contract.json"].roles?.length,37);
 ck("Current protocol in decoder binding",o["owned_decoder/binding_contract.json"].protocol,c.protocol);
 ck("Original intake prior scopes",o["original_intake_contract.json"].closed_prior_scopes.length,5);
 ck("Original intake current decoder",o["original_intake_contract.json"].decoder, {path:"owned_decoder/decode_owned_original.js",...pin("owned_decoder/decode_owned_original.js")});
 ck("Partial progress preserved",s.diagnostic_progress_policy.progress_markers_may_be_partial_or_absent,true);
 ck("Marker absence does not localize failure",s.diagnostic_progress_policy.marker_absence_is_not_failure_localization,true);
 ck("Axiom policy is allowance",s.axiom_policy.allowance_is_not_exact_prediction,true);
 ck("Forbidden axiom set",s.axiom_policy.forbidden_axioms,["sorryAx","Lean.ofReduceBool"]);
 const dispatch=o["metadata/named_dispatch_fields.json"];
 ck("Named dispatch count",dispatch.bindings.length,27);
 for(const d of dispatch.bindings)ck("Named dispatch "+d.path,d.identity,d.path==="source_manifest.json"?null:pin(d.path));
 return{schema:c.base_schema+"-new-static-binding-checks-v1",source_inputs:{source:c.source,peer:c.source_API,Root:c.Root_source_API,donor:c.donor.commit},rows,total:rows.length,passed:rows.filter(x=>x.status==="PASS").length,failed:rows.filter(x=>x.status!=="PASS").length,subject_calls:0,old_checks_replayed:0};
}
return checkCurrentIndexedTreeBindings;
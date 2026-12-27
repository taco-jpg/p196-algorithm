function inspectFinalLabelCutCurrentPacket(s, donor, peer, root, H) {
 const f=s.files,o=s.objects,c=s.config,rows=[],eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
 function check(label,actual,expected){rows.push({label,pass:eq(actual,expected),actual,expected});}
 function has(path,text,label){check(label??(path+" contains "+text),f[path].raw.includes(text),true);}
 const R="/workspace/scratch/41adaf5a294f",p=o["plan.json"],inv=o["compile_source/harness/import_inventory.json"],req=o["requirements.json"],inputs=o["compile_source/harness/execution_inputs.json"],accepted=o["accepted_imports.json"],binding=o["dependency_binding.json"],contracts=o["acceptance_contracts.json"],shape=o["expected_official_protection_shape.json"],index=o["checkout_payload_index.json"],transport=o["checkout_transport_contract.json"];
 check("Unchanged exact4932 source",f["compile_source/"+c.name+".lean.txt"].pin,c.source);
 check("Distinct peer source/API pin",f["compile_source/independent_source_API_review.json"].pin,c.source_API);
 check("Distinct Root source/API pin",f["reference/current_Root_source_API_review.json"].pin,c.Root_source_API);
 check("No API alias collision",c.source_API.git_blob===c.Root_source_API.git_blob,false);
 for(const[k,v]of Object.entries(c.source_API_required_fields))check("Current peer selector "+k,peer[k],v);
 for(const[k,v]of Object.entries(c.Root_source_API_required_fields))check("Current Root selector "+k,root[k],v);
 check("Root binds exact peer",root.independent_source_API.commit,c.source_API_commit);
 check("16 modules and17 target closure",[inv.modules.length,inv.accepted_dependency_modules,inv.required_dependency_modules,inv.prospective_total_module_closure,inv.pending_full_dependency_modules],[16,16,16,17,0]);
 check("Prior15 exact imported rows retained",inv.modules.slice(0,15),JSON.parse(donor["compile_source/harness/import_inventory.json"].raw).modules);
 const byName=Object.fromEntries(inv.modules.map(x=>[x.module,x])),reached=new Set(),todo=[c.direct_import];
 while(todo.length){const n=todo.pop();if(reached.has(n))continue;reached.add(n);if(!byName[n]){check("Current graph module present "+n,false,true);continue;}todo.push(...byName[n].direct_p196_imports);}
 check("Current exact16 import graph",Array.from(reached).sort(),Object.keys(byName).sort());
 check("Target absent from prior imports",reached.has(c.module),false);
 check("Direct imported module",inv.direct_p196_imports,[c.direct_import]);
 check("Current source inventory agrees",o["reference/accepted_source_inventory.json"].modules,inv.modules);
 check("Root complete import projection",Object.fromEntries(inv.modules.map(x=>[x.module,{source:x.source_sha256,object:x.object_sha256}])),root.complete_import_closure);
 check("Current binding imports exact",binding.accepted_module_pins,root.complete_import_closure);
 check("32 exact pair paths",accepted.protected_files,inv.modules.flatMap(row=>["source","object"].map(role=>({path:R+"/"+row[role],sha256:row[role+"_sha256"],bytes:row[role+"_bytes"]}))));
 check("Current restoration cardinalities",[req.required_paths,req.destinations.length,new Set(req.destinations.map(x=>x.path)).size,Object.keys(req.contents).length,req.distinct_payloads],[44,44,44,44,44]);
 check("Current restoration byte totals",[req.required_bytes,req.unique_bytes],[req.destinations.reduce((n,x)=>n+x.bytes,0),Object.values(req.contents).reduce((n,x)=>n+x.bytes,0)]);
 check("Current protected inputs complete",inputs.protected_files,req.destinations.map(({path,sha256,bytes})=>({path,sha256,bytes})));
 check("Current protection shapes",[shape.original_fixed_count,shape.newly_bound_count,shape.expected_complete_count,c.compile_protections,c.official_protections],[44,23,67,45,67]);
 check("Official fixed map equals compile inputs",shape.original_fixed_files,inputs.protected_files);
 check("Official shape all unique",new Set([...shape.original_fixed_paths,...shape.newly_bound_paths.map(x=>x.path)]).size,67);
 for(const row of req.destinations){const content=req.contents[row.content_key];check("Current restoration binding "+row.path,{sha:content.sha256,bytes:content.bytes,key:row.content_key},{sha:row.sha256,bytes:row.bytes,key:row.sha256});}
 check("New target object absent from restoration",req.destinations.some(x=>x.path.endsWith("/"+c.name+".olean")),false);
 check("Peer and Root destination identities",[req.destinations.find(x=>x.path===R+"/"+c.runtime+"/source_api_review.json").sha256,req.destinations.find(x=>x.path===R+"/"+c.runtime+"/source_Root_API_review.json").sha256],[c.source_API.sha256,c.Root_source_API.sha256]);
 const gitRows=Object.values(req.contents).filter(x=>x.kind==="git_blob").map(x=>({sha256:x.sha256,git_blob:x.blob,bytes:x.bytes})).sort((a,b)=>a.sha256.localeCompare(b.sha256));
 check("Checkout29 exact payload rows",index.entries,gitRows);
 check("Checkout counts/bytes/max",[index.entry_count,index.total_payload_bytes,index.maximum_payload_bytes],[29,3701560,1977096]);
 check("Checkout transport consistency",[transport.checkout.unique_payloads,transport.checkout.total_payload_bytes,transport.checkout.maximum_payload_bytes,transport.checkout.git_tree],[29,3701560,1977096,c.checkout.tree]);
 for(const row of index.entries)check("Checkout exact alias "+row.sha256,f["checkout_payloads/"+row.sha256]?.pin,{bytes:row.bytes,sha256:row.sha256,git_blob:row.git_blob});
 check("Three genuine FULL contract entries",contracts.additional_FULL_dependencies.map(x=>x.module),[c.generic_length_FULL.module,c.length_five_FULL.module,c.six_collision_FULL.module]);
 for(const dep of [c.generic_length_FULL,c.length_five_FULL,c.six_collision_FULL]){
  const file=f["reference/"+dep.alias+"_Root_FULL.json"],full=JSON.parse(file.raw),con=contracts.additional_FULL_dependencies.find(x=>x.module===dep.module);
  check("FULL exact current pin "+dep.alias,file.pin,dep.record);
  check("FULL exact required fields "+dep.alias,con.required_fields,full);
  check("FULL current status/closure "+dep.alias,[full.schema,full.status,full.full_kernel_acceptance,full.accepted_imports,full.total_closure],[dep.schema,dep.status,true,dep.accepted_imports,dep.total_closure]);
  check("FULL current source/object "+dep.alias,[con.source,con.object],[dep.source,dep.object]);
  check("FULL runtime plan tuple "+dep.alias,[p[dep.alias+"_Root_FULL_commit"],p[dep.alias+"_Root_FULL_sha256"],p[dep.alias+"_actual_source_commit"],p[dep.alias+"_actual_run_id"],p[dep.alias+"_actual_job_id"]],[dep.commit,dep.record.sha256,dep.actual.source_commit,dep.actual.run_id,dep.actual.job_id]);
  check("FULL accepted row "+dep.alias,con.accepted_module_row,byName[dep.module]);
 }
 for(const[field,path]of Object.entries(s.digest_paths))check("Current plan hash "+field,p[field],f[path].pin.sha256);
 for(const row of p.compile_source_files)check("Current installer manifest "+row.path,{bytes:row.bytes,sha256:row.sha256,git_blob:row.git_blob},f["compile_source/"+row.path].pin);
 const parent=o["history/parent_source_inventory.json"];check("Current parent identity",[parent.commit,parent.prefix,parent.files.length],[c.source_commit,c.source_prefix,22]);
 check("Current plan parent pin",p.parent_source_inventory_sha256,f["history/parent_source_inventory.json"].pin.sha256);
 check("Source contract cardinalities",[o["compile_source/first_compile_contract.json"].accepted_dependencies,o["compile_source/first_compile_contract.json"].target_closure,o["compile_source/first_compile_contract.json"].protected_paths,o["compile_source/first_compile_contract.json"].endpoint_count],[16,17,44,2]);
 check("Exact two endpoint plans",o["compile_source/harness/endpoint_plan.json"].endpoints.map(x=>x.qualified_name),c.endpoints);
 check("Fresh exact two-endpoint query",p.fresh_imported_audit_query,"import "+c.module+"\n"+c.endpoints.map(x=>"#print axioms "+x).join("\n")+"\n");
 check("Existing target axiom prints",f["compile_source/"+c.name+".lean.txt"].raw.split("\n").filter(x=>x.startsWith("#print axioms ")),c.short_endpoints.map(x=>"#print axioms "+x));
 check("Current 120/120/60 resources",[p.first_timeout_seconds,p.kernel_timeout_seconds,p.fresh_axiom_timeout_seconds,p.address_space_limit_bytes,p.lean_threads,p.stack_kib,p.warning_as_error],[120,120,60,8589934592,1,262144,true]);
 check("Unchanged official helper",f["official/replay_owned_module.py"].pin,donor["official/replay_owned_module.py"].pin);
 const guards={
 "require_actual_dependencies.py":["binding['source_bytes'] == plan['source_bytes'] == 4932","source_review['schema'] == 'p196.independent.current398_final_label_cut.source_API_review.v1'","root_review['schema'] == 'p196.root.current398_final_label_cut.source_API.v1'","source_review['endpoint_count'] == root_review['endpoint_count'] == 2","source_review['accepted_imports'] == root_review['accepted_imports'] == 16","source_review['total_closure'] == root_review['total_closure'] == 17","source_review_raw != read(package, root_contract['actual_review'])","root_review['current_supplier_FULL']['record']['sha256'] == plan['six_collision_Root_FULL_sha256']","len(contracts['additional_FULL_dependencies']) == len(binding['additional_FULL_dependencies']) == 3","source_inventory['accepted_import_module_count'] == 16","source_inventory['target_closure_module_count'] == 17","requirements['required_paths'] == binding['protected_paths'] == plan['protected_paths'] == 44","requirements['distinct_payloads'] == binding['distinct_payloads'] == len(contents) == 44","len(import_receipt['protected_files']) == 32","len(git_rows) == 29 and len(index['entries']) == 29","('accepted_dependencies/six_collision_Root_FULL.json', 'reference/six_collision_Root_FULL.json')","'accepted_dependency_modules': 16, 'complete_target_closure': 17","'protected_paths': 44","ADDITIONAL_MODULE = '"+c.direct_import+"'"],
 "compile_source/harness/compile_new_module.py":[f["accepted_imports.json"].pin.sha256,f["compile_source/harness/execution_inputs.json"].pin.sha256,'data["accepted_dependency_modules"]!=16','data["target_closure_modules"]!=17','len(rows)!=32','len({row["path"] for row in rows})!=32','extra["dependency_count"]!=16','extra["complete_closure_count"]!=17','len(rows)!=44','len({row["path"] for row in rows})!=44'],
 "restore_inputs.py":[f["requirements.json"].pin.sha256,f["checkout_payload_index.json"].pin.sha256,c.checkout.tree,"CHECKOUT_INDEX_BYTES = "+f["checkout_payload_index.json"].pin.bytes,"len(index['entries']) == 29","== 3701560","<= 1977096","== 1977096","len(contents) == int('44')","'source_object_import_pairs': 16","requirements['target_closure'] == 17",c.requirements_status],
 "install_new_source.py":[f["compile_source/first_compile_contract.json"].pin.sha256,c.source_commit,c.source.sha256,c.source_API_status,c.plan_status,"contract['protected_paths']==44"],
 "official/run_same_object.py":["SOURCE_BYTES = 4932","endpoint['endpoint_count'] == 2","inventory['accepted_dependency_modules'] == 16","inventory['prospective_total_module_closure'] == 17","len(closure) == 17","int('45')","int('67')","fresh_endpoint_audits=2","'fresh_endpoint_audits': 2",JSON.stringify(c.short_endpoints).replaceAll('","','", "')],
 "run_first_compile.py":[f["plan.json"].pin.sha256,"PROTECTED_COUNT = int('44')","inventory['required_dependency_modules'] == 16","inventory['prospective_total_module_closure'] == 17",JSON.stringify([c.direct_import]),"len(parent_inventory['files']) == 22","parent_inventory['commit'] == plan['compile_preparation_commit']","parent_inventory['prefix'] == plan['parent_source_prefix']","'accepted_dependencies': 16","len(new_closure) == 17","fresh_endpoint_audits'] == 2","'fresh_endpoint_audits': 2","plan['source_bytes'] == 4932",c.plan_status,c.dependency_readback_status,c.source_API.sha256,JSON.stringify(c.endpoints)],
 "workflow.yml.draft":[c.branch,c.package,c.source_prefix,c.workflow_path,c.staging,c.module.replaceAll(".","/")+".lean",c.module.replaceAll(".","/")+".olean"]
 };
 for(const[path,list]of Object.entries(guards))for(const text of list)has(path,text);
 check("No stale own-source byte literal in programs",s.derivations.filter(x=>x.path!=="require_actual_dependencies.py").some(x=>f[x.path].raw.includes("18119")),false);
 const named=o["metadata/named_dispatch_fields.json"];check("27 exact dispatch fields",named.bindings.length,27);
 for(const row of named.bindings){if(row.path==="source_manifest.json"){check("Manifest self-hash explicitly excluded",row.identity,null);continue;}check("Current dispatch identity "+row.field,row.identity,f[row.path].pin);if(row.field!=="coordinator_sha256"&&row.field!=="plan_sha256")check("Current dispatch plan field "+row.field,p[row.field],f[row.path].pin.sha256);}
 const skip=new Set(["status","source_manifest_sha256","plan_sha256","coordinator_sha256"]);
 for(const[field,value]of Object.entries(s.required_operations_fields))if(field in p&&!skip.has(field))check("Current required operations vs plan "+field,value,p[field]);
 check("Current required status",s.required_operations_fields.status,p.required_review_status);
 check("Source API roles current",[p.source_API_roles_alias_one_exact_Root_record,contracts.source_API_roles_alias_one_exact_Root_record,binding.source_API_roles_alias_one_exact_Root_record],[false,false,false]);
 check("No target execution claims",[p.source_only,p.execution_authorized,p.target_compiled,p.full_kernel_acceptance,p.actual_source_commit,p.actual_run_id,p.actual_job_id,p.actual_object,p.actual_compile_receipt,p.actual_kernel_receipt,p.actual_axiom_receipt],[true,false,false,false,null,null,null,null,null,null,null]);
 const role=o["owned_decoder/role_projection.json"],dc=o["owned_decoder/binding_contract.json"],sc=o["stdout_export_contract.json"];
 check("37 role order agrees",role.roles.map(x=>x.role),dc.roles.map(x=>x.role));
 check("37 producer order agrees",role.roles.map(x=>x.role),sc.roles.map(x=>x.role));
 check("37 role count",[role.roles.length,dc.role_count,sc.role_count],[37,37,37]);
 check("Current protocol agrees",[role.protocol,dc.protocol,sc.protocol],[c.protocol,c.protocol,c.protocol]);
 check("Current decoder scope",[dc.scope.module,dc.scope.source,dc.scope.endpoint_count,dc.scope.accepted_dependencies,dc.scope.prospective_target_closure],[c.module,c.source,2,16,17]);
 check("Root sole intake",[dc.root_original_intake_owner,dc.original_log_requests,dc.decoder_invocations,dc.artifact_reads],[true,0,0,0]);
 for(const name of["actual_provider_workspace","actual_source_commit","actual_run_id","actual_job_id","actual_attempt","actual_log_sha256","actual_log_bytes","actual_original_binding_review","independent_decoder_source_review","current_operations_commit","current_plan","current_source_manifest"])check("Current decoder uninvoked slot "+name,dc[name],null);
 check("Decoder bounds unchanged",[dc.maximum_file_bytes,dc.maximum_total_bytes,dc.chunk_bytes,dc.maximum_original_utf8_bytes],[4194304,16777216,3072,67108864]);
 for(const row of role.roles){check("Current role path scope "+row.role,row.canonical_expected_path.includes(c.donor.runtime)||row.canonical_expected_path.includes(c.donor.prefix)||row.canonical_expected_path.includes(c.donor.staging),false);has("owned_decoder/decode_owned_original.js",row.javascript_expression,"Decoder exact role expression "+row.role);has("print_retained_diagnostics.py",row.python_expression,"Producer exact role expression "+row.role);}
 return{schema:"p196.current398.final_label_cut.current_source_data_checks.v1",status:rows.every(x=>x.pass)?"PASS":"FAIL",checks:rows,passed:rows.filter(x=>x.pass).length,failed:rows.filter(x=>!x.pass).length,source_programs_executed:0,proof_calls:0,old_checks_replayed:0};
}
return inspectFinalLabelCutCurrentPacket;
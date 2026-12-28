function inspectPositiveRepair2CurrentPacket(s,donor,e,H){
 const f=s.files,o=s.objects,c=s.config,checks=[];
 const C=x=>x===null?"null":Array.isArray(x)?"["+x.map(C).join(",")+"]":typeof x==="object"?"{"+Object.keys(x).sort().map(k=>JSON.stringify(k)+":"+C(x[k])).join(",")+"}":JSON.stringify(x);
 const eq=(id,actual,expected)=>checks.push({id,pass:C(actual)===C(expected),expected,actual});
 const yes=(id,actual,detail)=>checks.push({id,pass:actual===true,expected:true,actual,detail});
 const pin=x=>({bytes:x.bytes,sha256:x.sha256,git_blob:x.git_blob});
 const has=(path,literal,id)=>yes(id||path+" contains "+literal,f[path].raw.includes(literal),{path,literal});
 const plan=o["plan.json"],req=o["requirements.json"],inv=o["compile_source/harness/import_inventory.json"],si=o["reference/accepted_source_inventory.json"],xi=o["compile_source/harness/execution_inputs.json"],ai=o["accepted_imports.json"],bind=o["dependency_binding.json"],root=e.Root_API.data,peer=e.peer_API.data;
 eq("target source alias",pin(f["compile_source/"+c.name+".lean.txt"].pin),c.source);
 eq("peer alias",pin(f["compile_source/independent_source_API_review.json"].pin),e.peer_API.pin);
 eq("Root alias",pin(f["reference/current_Root_source_API_review.json"].pin),e.Root_API.pin);
 eq("source status",c.source_status,"UNCOMPILED");eq("distinct API authorities",c.source_API_unique_authority_count,2);
 yes("distinct raw API records",e.peer_API.pin.git_blob!==e.Root_API.pin.git_blob);
 for(const[role,record,selectors]of[["peer",peer,c.source_API_selectors],["Root",root,c.Root_source_API_selectors]])for(const[k,v]of Object.entries(selectors))eq(role+" current consumer selector "+k,record[k],v);
 eq("peer source commit",peer.reviewed_commit,c.source_commit);eq("Root source commit",root.source_commit,c.source_commit);
 eq("Root binds exact peer",pin(root.independent_review.record),e.peer_API.pin);
 eq("two prior failed scopes",c.closed_prior_scopes.length,2);eq("immediate failed source",c.failed_scope.source_bytes,13868);
 eq("immediate closed intake counters",["original","observer","decoder","archive","accepted_endpoints"].map(k=>c.failed_scope[k]),[1,1,1,0,0]);
 eq("immediate closed flag",c.failed_scope.permanently_closed,true);
 eq("accepted donor peer subject",e.donor_peer_ops.data.reviewed_commit,c.donor.commit);
 eq("accepted donor Root subject",e.donor_Root_ops.data.subject.commit,c.donor.commit);
 eq("adopted current donor checks",[c.donor.accepted_current_checks,c.donor.Root_current_checks],[961,272]);
 eq("accepted validators replayed",c.accepted_checks_replayed,0);
 for(const d of s.derivations){
  let current=donor[d.path].raw;eq(d.path+" donor bytes",H.pinText(current),d.donor);
  for(let i=0;i<d.operations.length;i++){
   const a=d.operations[i],id=d.path+" current edit "+i;
   eq(id+" before pin",H.pinText(current),a.before);eq(id+" occurrence count",current.split(a.from).length-1,a.count);
   const forward=current.split(a.from).join(a.to);eq(id+" forward pin",H.pinText(forward),a.after);
   let inverse=forward;
   for(let j=a.result_offsets.length-1;j>=0;j--){const at=a.result_offsets[j];if(inverse.slice(at,at+a.to.length)!==a.to){inverse="INVALID_POSITION";break;}inverse=inverse.slice(0,at)+a.from+inverse.slice(at+a.to.length);}
   yes(id+" exact positional inverse",inverse===current);current=forward;
  }
  yes(d.path+" exact current bytes",current===f[d.path].raw);eq(d.path+" current pin",H.pinText(current),d.result);
 }
 eq("unchanged official helper",f["official/replay_owned_module.py"].pin,donor["official/replay_owned_module.py"].pin);
 for(const[k,path]of Object.entries(s.digest_paths))eq("plan digest "+k,plan[k],f[path].pin.sha256);
 for(const row of plan.compile_source_files)eq("compile_source descriptor "+row.path,pin(row),f["compile_source/"+row.path].pin);
 eq("seven compile_source files",plan.compile_source_files.length,7);
 for(const[path,needle,label]of[
 ["run_first_compile.py",f["plan.json"].pin.sha256,"coordinator PLAN_SHA"],
 ["install_new_source.py",f["compile_source/first_compile_contract.json"].pin.sha256,"installer contract hash"],
 ["compile_source/harness/compile_new_module.py",f["accepted_imports.json"].pin.sha256,"operative import receipt hash"],
 ["compile_source/harness/compile_new_module.py",f["compile_source/harness/execution_inputs.json"].pin.sha256,"operative input hash"],
 ["compile_source/harness/compile_new_module.py","len(rows)!=26","26 physical imports"],
 ["compile_source/harness/compile_new_module.py","len(rows)!=35","35 fixed inputs"],
 ["restore_inputs.py","REQUIREMENTS_SHA = '"+f["requirements.json"].pin.sha256+"'","restorer requirements hash"],
 ["restore_inputs.py","CHECKOUT_INDEX_SHA = '"+f["checkout_payload_index.json"].pin.sha256+"'","restorer index hash"],
 ["restore_inputs.py","CHECKOUT_INDEX_BYTES = "+f["checkout_payload_index.json"].pin.bytes,"restorer index length"],
 ["restore_inputs.py",c.checkout.tree,"restorer checkout tree"],
 ["restore_inputs.py","index['total_payload_bytes'] == "+c.checkout.bytes,"restorer current total"],
 ["restore_inputs.py","requirements['status'] == 'BOUND_EXACT_ACCEPTED_CORE_INPUTS'","strict restoration status"],
 ["run_first_compile.py",'["P196.FoldedDFAMonitor.FinitePrefixCertificate.Core"]',"coordinator direct Core"],
 ["run_first_compile.py","parent_inventory['commit'] == plan['compile_preparation_commit']","coordinator parent commit key"],
 ["run_first_compile.py","len(parent_inventory['files']) == 24","coordinator parent count"],
 ["official/run_same_object.py","fresh_endpoint_audits=4","official invocation endpoint count"],
 ["official/run_same_object.py","'fresh_endpoint_audits': 4","official report endpoint count"],
 ["run_first_compile.py","official['fresh_endpoint_audits'] == 4","coordinator endpoint count"]])has(path,needle,label);
 eq("requirements status",req.status,"BOUND_EXACT_ACCEPTED_CORE_INPUTS");
 eq("pending API flags",[req.source_api_review_pending,bind.source_api_review_pending,xi.source_api_review_pending],[false,false,false]);
 eq("execution input status",xi.status,"FROZEN_ACCEPTED_IMPORTS_ONLY");
 eq("import receipt schema",ai.schema,"p196-candidate110-seven-cell-accepted-imports-v1");
 eq("import receipt status",ai.status,"FROZEN_EXACT_ACCEPTED_SOURCE_OBJECT_IMPORTS");
 eq("current direct import",inv.direct_p196_imports,root.direct_imports);eq("source inventory direct import",si.direct_p196_imports,root.direct_imports);
 eq("actual Core singleton",root.direct_imports,["P196.FoldedDFAMonitor.FinitePrefixCertificate.Core"]);
 eq("accepted thirteen rows retained",inv.modules,donor["compile_source/harness/import_inventory.json"].data.modules);
 eq("current inventory same rows",si.modules,inv.modules);
 eq("current closure counts",[ai.accepted_dependency_modules,ai.target_closure_modules,inv.required_dependency_modules,inv.prospective_total_module_closure,plan.accepted_dependencies,plan.target_closure],[13,14,13,14,13,14]);
 eq("26 exact physical pair rows",ai.protected_files,donor["accepted_imports.json"].data.protected_files);
 eq("physical pair count",ai.protected_files.length,26);
 eq("restoration and payload counts",[req.destinations.length,Object.keys(req.contents).length],[35,35]);
 eq("protected fixed union",xi.protected_files,req.destinations.map(({path,sha256,bytes})=>({path,sha256,bytes})));
 const dest=new Map(req.destinations.map(x=>[x.path,x]));eq("unique destination count",dest.size,35);
 for(const row of req.destinations){const body=req.contents[row.content_key];eq("content "+row.path,{bytes:body?.bytes,sha256:body?.sha256},{bytes:row.bytes,sha256:row.sha256});eq("key "+row.path,row.content_key,row.sha256);}
 eq("accepted pair and tool destinations retained",req.destinations.filter(x=>!x.path.startsWith("/workspace/scratch/41adaf5a294f/"+c.runtime+"/")),donor["requirements.json"].data.destinations.filter(x=>!x.path.startsWith("/workspace/scratch/41adaf5a294f/"+c.donor.runtime+"/")));
 for(const[dst,path]of[["accepted_imports.json","accepted_imports.json"],["accepted_dependencies/accepted_source_inventory.json","reference/accepted_source_inventory.json"],["accepted_dependencies/native_cnf_verification.json","reference/native_cnf_verification.json"],["accepted_dependencies/native_cnf_canonical_summary.json","reference/native_cnf_canonical_summary.json"],["source_api_review.json","compile_source/independent_source_API_review.json"],["source_Root_API_review.json","reference/current_Root_source_API_review.json"],["reviewed_input/"+c.name+".lean.txt","compile_source/"+c.name+".lean.txt"]]){
  const row=dest.get("/workspace/scratch/41adaf5a294f/"+c.runtime+"/"+dst);
  eq("current evidence "+dst,{bytes:row?.bytes,sha256:row?.sha256},{bytes:f[path].pin.bytes,sha256:f[path].pin.sha256});eq("evidence locator "+dst,req.contents[row?.content_key]?.blob,f[path].pin.git_blob);
 }
 const index=o["checkout_payload_index.json"],transport=o["checkout_transport_contract.json"];
 const payloads=Object.values(req.contents).filter(x=>x.kind==="git_blob").map(x=>({sha256:x.sha256,git_blob:x.blob,bytes:x.bytes})).sort((a,b)=>a.sha256.localeCompare(b.sha256));
 eq("checkout entries",index.entries,payloads);eq("checkout count",index.entries.length,20);
 eq("checkout total",index.entries.reduce((n,x)=>n+x.bytes,0),c.checkout.bytes);
 for(const row of index.entries)eq("checkout alias "+row.sha256,pin(f["checkout_payloads/"+row.sha256].pin),pin(row));
 eq("transport requirement",pin(transport.requirements),f["requirements.json"].pin);eq("transport source bytes",transport.source_bytes,13860);eq("transport content count",transport.current_records.payloads,35);
 const shape=o["expected_official_protection_shape.json"];
 eq("official fixed map",shape.original_fixed_files,xi.protected_files);eq("official counts",[shape.original_fixed_count,shape.newly_bound_count,shape.expected_complete_count],[35,23,58]);
 eq("new official unique paths",new Set(shape.newly_bound_paths.map(x=>x.path)).size,23);
 yes("official new scope",shape.newly_bound_paths.every(x=>!x.path.includes(c.donor.runtime)&&!x.path.includes(c.donor.prefix)&&!x.path.includes(c.donor.staging)));
 const parent=o["history/parent_source_inventory.json"],actual=e.source_tree.tree.filter(x=>x.type==="blob");
 eq("parent commit",parent.commit,c.source_commit);eq("parent prefix",parent.prefix,c.source_prefix);eq("parent count",parent.files.length,24);
 eq("parent exact paths",parent.files.map(x=>x.path).sort(),actual.map(x=>x.path).sort());
 for(const row of parent.files){const a=actual.find(x=>x.path===row.path);eq("parent path "+row.path,{bytes:row.bytes,git_blob:row.git_blob},{bytes:a?.size,git_blob:a?.sha});}
 const sparse=f["workflow.yml.draft"].raw.split("sparse-checkout: |")[1]?.split("      - name:")[0]||"";
 yes("sparse exact parent source",sparse.includes(c.source_prefix));yes("sparse exact package",sparse.includes(c.package));yes("workflow no failed-scope path",!f["workflow.yml.draft"].raw.includes(c.donor.prefix));has("workflow.yml.draft",c.branch,"repair2 branch");
 for(const path of["download_bootstrap_artifacts.py","restore_runtime_portable.py"]){eq("bootstrap alias "+path,f[path].pin,f["helpers/"+path].pin);eq("bootstrap accepted bytes "+path,f[path].pin,donor[path].pin);}
 const guard=f["require_actual_dependencies.py"].raw,api={root_review:root,source_review:peer},refs=new Map();
 for(const m of guard.matchAll(/\b(root_review|source_review)((?:\['[^']+'\])+)/g))refs.set(m[0],{role:m[1],keys:[...m[2].matchAll(/\['([^']+)'\]/g)].map(x=>x[1])});
 for(const[label,{role,keys}]of refs){let value=api[role],present=true;for(const k of keys){if(!value||typeof value!=="object"||!(k in value)){present=false;break;}value=value[k];}yes("guard actual field "+label,present);}
 for(const literal of[c.source_API_schema,c.Root_source_API_schema,c.source_API_status,c.Root_source_API_status,c.source_API_commit,c.Root_source_API_commit,"root_review['source_commit'] == source_review['reviewed_commit']","source_review['current_source']['bytes']","root_review['source_status'] == source_review['proof_status'] == 'UNCOMPILED'","source_review['changed_proof_sites'] == 1","source_review['removed_bytes'] == 8","source_review['plain_decide_only'] is True","source_review['local_constructive_match_instance_unchanged'] is True","root_review['failed_actual']['permanently_closed'] is True","root_review['failed_actual']['source_bytes'] == 13868"])has("require_actual_dependencies.py",literal,"guard literal "+literal);
 eq("compile limit",plan.first_timeout_seconds,120);eq("official limits",plan.official_timeout_by_stage,{official_kernel_replay:120,imported_axiom_audit:60});
 eq("memory threads stack fatal",[plan.address_space_limit_bytes,plan.lean_threads,plan.stack_kib,plan.warning_as_error],[8589934592,1,262144,true]);
 eq("accepted runtime retained",plan.runtime,donor["plan.json"].data.runtime);
 eq("contract source length",o["compile_source/first_compile_contract.json"].source_bytes,13860);
 eq("contract source API status",o["compile_source/first_compile_contract.json"].source_review_status,c.source_API_status);
 for(const k of["compiler_timeout_seconds","same_object_kernel_timeout_seconds","fresh_imported_axiom_timeout_seconds"])eq("requested resource "+k,s.required_operations_fields[k],s.resources[k]);
 eq("ordered endpoint plan",o["compile_source/harness/endpoint_plan.json"].endpoints.map(x=>x.qualified_name),c.endpoints);
 eq("fresh ordered query",plan.fresh_imported_audit_query,"import "+c.module+"\n"+c.endpoints.map(x=>"#print axioms "+x+"\n").join(""));
 yes("intake fresh four endpoint prose",o["original_intake_contract.json"].sequence[5].includes("fresh four-endpoint audit"));
 eq("intake branch workflow",[o["original_intake_contract.json"].branch,o["original_intake_contract.json"].workflow_path],[c.branch,c.workflow_path]);
 const proj=o["owned_decoder/role_projection.json"],dec=f["owned_decoder/decode_owned_original.js"].raw,prod=f["print_retained_diagnostics.py"].raw;
 eq("role count",proj.roles.length,37);eq("unique roles",new Set(proj.roles.map(x=>x.role)).size,37);
 for(const row of proj.roles){yes("decoder role "+row.role,dec.includes(row.role)&&dec.includes(row.javascript_expression));yes("producer role "+row.role,prod.includes(row.role)&&prod.includes(row.python_expression));yes("canonical role scope "+row.role,!row.canonical_expected_path.includes(c.donor.runtime)&&!row.canonical_expected_path.includes(c.donor.prefix)&&!row.canonical_expected_path.includes(c.donor.staging));}
 const gate=x=>x.slice(x.indexOf("  const MAX_ORIGINAL_LOG_UTF8_BYTES"),x.indexOf("  const alphabet="));
 eq("whole UTF8 preparse gate unchanged",gate(dec),gate(donor["owned_decoder/decode_owned_original.js"].raw));eq("whole UTF8 gate bytes",H.pinText(gate(dec)).bytes,566);
 for(const literal of["MAX_ORIGINAL_LOG_UTF8_BYTES=67108864","v.files_planned===37","v.maximum_file_bytes===4194304","v.maximum_total_bytes===16777216","v.chunk_bytes===3072"])yes("decoder limit "+literal,dec.includes(literal));
 eq("decoder protocol",o["owned_decoder/binding_contract.json"].protocol,c.protocol);eq("decoder function",o["owned_decoder/binding_contract.json"].function_name,c.decoder_function);
 eq("decoder contract hash",s.required_decoder_fields.contract_sha256,f["owned_decoder/binding_contract.json"].pin.sha256);eq("decoder contract length",s.required_decoder_fields.contract_bytes,f["owned_decoder/binding_contract.json"].pin.bytes);
 for(const[k,path]of[["decoder","owned_decoder/decode_owned_original.js"],["producer","print_retained_diagnostics.py"],["fixed_role_projection","owned_decoder/role_projection.json"]])eq("intake descriptor "+k,pin(o["original_intake_contract.json"][k]),f[path].pin);
 const named=o["metadata/named_dispatch_fields.json"];eq("27 current dispatch fields",named.bindings.length,27);
 for(const row of named.bindings)if(row.path!=="source_manifest.json")eq("dispatch "+row.field,pin(row.identity),f[row.path].pin);else eq("manifest dispatch future bound",row.identity,null);
 eq("dispatch shared exact map",o["activation_dispatch_contract.json"].bindings,named.bindings);
 for(const k of["actual_source_commit","actual_run_id","actual_job_id","actual_compile_receipt","actual_object","actual_kernel_receipt","actual_axiom_receipt"])eq("future null "+k,plan[k],null);
 for(const k of["compiler_calls","checker_calls","decoder_calls","original_requests","workflow_activations","ref_mutations"])eq("preparation zero "+k,plan[k],0);
 eq("current source attempts",plan.current_source_attempts,0);eq("closed prior source attempts",plan.old_target_attempts,2);
 eq("operations fields",Object.keys(s.required_operations_fields).length,122);eq("decoder fields",Object.keys(s.required_decoder_fields).length,49);
 return {schema:"p196.positive_isolation26.repair2.current_static_inspection.v1",status:checks.every(x=>x.pass)?"PASS":"BLOCKED",checks,passed:checks.filter(x=>x.pass).length,failed:checks.filter(x=>!x.pass),subject_programs_executed:0,source_API_checks_replayed:0,old_validator_replays:0};
}
return inspectPositiveRepair2CurrentPacket;
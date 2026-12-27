function checkCurrentElaborationRepair(s,donor,current,parents,H) {
 const f=s.files,o=s.objects,c=s.config,checks=[],canon=v=>Array.isArray(v)?v.map(canon):(v&&typeof v==="object"?Object.fromEntries(Object.keys(v).sort().map(k=>[k,canon(v[k])])):v);
 const eq=(id,a,b)=>checks.push({id,status:JSON.stringify(canon(a))===JSON.stringify(canon(b))?"PASS":"FAIL",actual:a,expected:b});
 const yes=(id,v)=>eq(id,v,true), has=(p,n)=>f[p].raw.includes(n), count=(p,n)=>f[p].raw.split(n).length-1;
 const old=JSON.parse(donor["metadata/current_construction_config.json"].raw);
 for(const[p,x]of Object.entries(f))if(x.raw!==undefined)eq("raw_identity:"+p,H.pinText(x.raw),x.pin);
 eq("target_exact_source",f["compile_source/"+c.name+".lean.txt"].pin,current.source.pin);
 eq("current_peer_exact",f["compile_source/independent_source_API_review.json"].pin,current.peer.pin);
 eq("current_Root_exact",f["reference/current_Root_source_API_review.json"].pin,current.root.pin);
 eq("current_target_bytes",c.source.bytes,9337);
 eq("source_only_subject_calls",s.subject_program_evaluations,0);
 for(const d of s.program_derivations){
   let forward=donor[d.path].raw;
   eq("derivative_donor_pin:"+d.path,H.pinText(forward),donor[d.path].pin);
   d.operations.forEach((op,i)=>{
     eq("derivative_before:"+d.path+":"+i,H.pinText(forward),op.before);
     const positions=[];let p=0;while((p=forward.indexOf(op.from,p))!==-1){positions.push(p);p+=op.from.length;}
     eq("derivative_positions:"+d.path+":"+i,positions,op.positions);
     eq("derivative_count:"+d.path+":"+i,positions.length,op.count);
     forward=forward.split(op.from).join(op.to);
     eq("derivative_after:"+d.path+":"+i,H.pinText(forward),op.after);
   });
   eq("derivative_final:"+d.path,H.pinText(forward),f[d.path].pin);
   let back=f[d.path].raw;
   for(let i=d.operations.length-1;i>=0;i--){const op=d.operations[i];for(let k=op.positions.length-1;k>=0;k--){const pos=op.positions[k]+k*(op.to.length-op.from.length);if(back.slice(pos,pos+op.to.length)!==op.to)throw Error("inverse span "+d.path+" "+i);back=back.slice(0,pos)+op.from+back.slice(pos+op.to.length);}}
   eq("derivative_exact_inverse:"+d.path,H.pinText(back),donor[d.path].pin);
 }
 eq("derivative_program_count",s.program_derivations.length,10);
 eq("generic_official_helper_unchanged",f["official/replay_owned_module.py"].pin,donor["official/replay_owned_module.py"].pin);
 const plan=o["plan.json"],req=o["requirements.json"],inv=o["reference/accepted_source_inventory.json"],ii=o["compile_source/harness/import_inventory.json"],ai=o["accepted_imports.json"],ex=o["compile_source/harness/execution_inputs.json"],db=o["dependency_binding.json"],ac=o["acceptance_contracts.json"];
 eq("fourteen_pairs_unchanged",inv.modules,JSON.parse(donor["reference/accepted_source_inventory.json"].raw).modules);
 eq("runtime_inventory_pairs",ii.modules,inv.modules);
 eq("accepted_import_paths_unchanged",ai.protected_files,JSON.parse(donor["accepted_imports.json"].raw).protected_files);
 eq("module_count",inv.modules.length,14);eq("complete_closure",inv.target_closure_module_count,15);
 eq("physical_import_paths",ai.protected_files.length,28);
 eq("direct_import_inventory",inv.direct_p196_imports,[c.direct_import]);
 eq("direct_import_runtime",ii.direct_p196_imports,[c.direct_import]);
 eq("direct_import_source",current.source.raw.split("\n").filter(x=>/^import /.test(x)).map(x=>x.slice(7).trim()),[c.direct_import]);
 const sourceMap=new Map(inv.modules.flatMap(m=>[[req.workspace_root+"/"+m.source,{sha256:m.source_sha256,bytes:m.source_bytes}],[req.workspace_root+"/"+m.object,{sha256:m.object_sha256,bytes:m.object_bytes}]]));
 for(const row of ai.protected_files)eq("physical_pair_binding:"+row.path,{sha256:row.sha256,bytes:row.bytes},sourceMap.get(row.path));
 eq("strict_requirements_status",req.status,"BOUND_EXACT_ACCEPTED_CORE_AND_GENERIC16_FULL_INPUTS");
 eq("requirements_pending_false",req.source_api_review_pending,false);
 eq("restoration_paths",req.destinations.length,38);eq("restoration_unique_paths",new Set(req.destinations.map(x=>x.path)).size,38);eq("restoration_contents",Object.keys(req.contents).length,38);
 eq("required_bytes",req.required_bytes,req.destinations.reduce((a,b)=>a+b.bytes,0));eq("unique_bytes",req.unique_bytes,Object.values(req.contents).reduce((a,b)=>a+b.bytes,0));
 for(const row of req.destinations){const q=req.contents[row.content_key];eq("content_identity:"+row.path,{sha256:row.sha256,bytes:row.bytes},{sha256:q.sha256,bytes:q.bytes});}
 const oldReq=JSON.parse(donor["requirements.json"].raw);
 const stable=oldReq.destinations.filter(x=>!x.path.includes("/"+old.runtime+"/"));
 eq("unchanged_import_and_tool_destinations",req.destinations.filter(x=>!x.path.includes("/"+c.runtime+"/")),stable);
 eq("unchanged_import_and_tool_count",stable.length,30);
 const runtimeSources={
 "accepted_imports.json":"accepted_imports.json","accepted_dependencies/accepted_source_inventory.json":"reference/accepted_source_inventory.json",
 "accepted_dependencies/native_cnf_verification.json":"reference/native_cnf_verification.json","accepted_dependencies/native_cnf_canonical_summary.json":"reference/native_cnf_canonical_summary.json",
 "source_api_review.json":"compile_source/independent_source_API_review.json","source_Root_API_review.json":"reference/current_Root_source_API_review.json",
 "accepted_dependencies/generic16_Root_FULL.json":"reference/generic16_Root_FULL.json",["reviewed_input/"+c.name+".lean.txt"]:"compile_source/"+c.name+".lean.txt"
 };
 for(const [rel,src] of Object.entries(runtimeSources)){const row=req.destinations.find(x=>x.path===req.workspace_root+"/"+c.runtime+"/"+rel);eq("current_runtime_identity:"+rel,{sha256:row?.sha256,bytes:row?.bytes},{sha256:f[src].pin.sha256,bytes:f[src].pin.bytes});}
 eq("execution_fixed_files",ex.protected_files,req.destinations.map(({path,sha256,bytes})=>({path,sha256,bytes})));
 eq("source_inventory_receipt_hash",ai.source_inventory_sha256,f["reference/accepted_source_inventory.json"].pin.sha256);
 eq("runtime_inventory_hash",ii.source_inventory_sha256,f["reference/accepted_source_inventory.json"].pin.sha256);
 eq("execution_inventory_hash",ex.import_inventory_sha256,f["compile_source/harness/import_inventory.json"].pin.sha256);
 eq("execution_requirements_hash",ex.requirements_sha256,f["requirements.json"].pin.sha256);
 for(const [role,data]of [["source_api",current.peer.data],["Root_source_api",current.root.data]])for(const[k,v]of Object.entries(ac[role].required_fields)){eq("current_API_field:"+role+":"+k,data[k],v);eq("current_API_type:"+role+":"+k,typeof data[k],typeof v);}
 eq("current_peer_subject",current.peer.data.source_commit,c.source_commit);eq("current_Root_subject",current.root.data.source_commit,c.source_commit);
 eq("current_Root_nested_peer_commit",current.root.data.Root_adoption.independent_review.commit,c.source_API_commit);
 eq("current_Root_nested_peer_pin",{bytes:current.root.data.Root_adoption.independent_record.bytes,sha256:current.root.data.Root_adoption.independent_record.sha256,git_blob:current.root.data.Root_adoption.independent_record.git_blob},c.source_API);
 for(const[k,p]of Object.entries(s.digest_paths))eq("plan_current_digest:"+k,plan[k],f[p].pin.sha256);
 for(const row of plan.compile_source_files)eq("plan_compile_file:"+row.path,{bytes:row.bytes,sha256:row.sha256,git_blob:row.git_blob},f["compile_source/"+row.path].pin);
 const parent=o["history/parent_source_inventory.json"];
 eq("parent_commit",parent.commit,c.source_commit);eq("parent_source_commit",parent.source_commit,c.source_commit);eq("parent_prefix",parent.prefix,c.source_prefix);eq("parent_count",parent.files.length,7);
 for(const row of parent.files){eq("parent_raw:"+row.path,{bytes:row.bytes,sha256:row.sha256,git_blob:row.git_blob},parents[row.path].pin);eq("prepared_parent_alias:"+row.path,f["prepared_source/"+row.path].pin,parents[row.path].pin);}
 eq("plan_parent_pin",plan.parent_source_inventory_sha256,f["history/parent_source_inventory.json"].pin.sha256);eq("plan_parent_prefix",plan.parent_source_prefix,parent.prefix);eq("plan_parent_commit",plan.compile_preparation_commit,parent.commit);
 yes("sparse_source_prefix",has("workflow.yml.draft","            "+c.source_prefix+"\n"));yes("sparse_package",has("workflow.yml.draft","            "+c.package+"\n"));
 for(const p of ["download_bootstrap_artifacts.py","restore_runtime_portable.py"])eq("bootstrap_alias:"+p,f[p].pin,f["helpers/"+p].pin);
 const checkout=o["checkout_payload_index.json"],rows=checkout.entries,shape=o["expected_official_protection_shape.json"];
 eq("checkout_count",rows.length,23);eq("checkout_keys_unique",new Set(rows.map(x=>x.sha256)).size,23);eq("checkout_bytes",rows.reduce((a,b)=>a+b.bytes,0),c.checkout.bytes);eq("checkout_maximum",Math.max(...rows.map(x=>x.bytes)),800836);
 eq("checkout_requirements",checkout.origin_requirements.sha256,f["requirements.json"].pin.sha256);
 const rawTree=[];for(const row of rows){rawTree.push(...H.utf8Bytes("100644 "+row.sha256+"\0"));for(let i=0;i<40;i+=2)rawTree.push(parseInt(row.git_blob.slice(i,i+2),16));eq("checkout_content:"+row.sha256,{git_blob:req.contents[row.sha256].blob,bytes:req.contents[row.sha256].bytes,sha256:req.contents[row.sha256].sha256},row);eq("checkout_alias:"+row.sha256,f["checkout_payloads/"+row.sha256].pin,row);}
 eq("checkout_tree",H.sha1Bytes([...H.utf8Bytes("tree "+rawTree.length+"\0"),...rawTree]),checkout.git_tree);
 eq("official_original_map",shape.original_fixed_files,ex.protected_files);eq("official_original_count",shape.original_fixed_count,38);eq("official_future_count",shape.newly_bound_paths.length,23);eq("official_complete_count",shape.expected_complete_count,61);
 eq("official_union_unique",new Set([...shape.original_fixed_files.map(x=>x.path),...shape.newly_bound_paths.map(x=>x.path)]).size,61);
 for(const x of shape.newly_bound_paths){yes("official_future_fresh_scope:"+x.path,!x.path.includes("/"+old.runtime+"/")&&!x.path.includes(old.staging)&&!x.path.includes(old.package+"/"));eq("official_future_unparsed_hash:"+x.path,x.sha256,null);}
 for(const row of o["metadata/named_dispatch_fields.json"].bindings){eq("named_dispatch:"+row.field,row.identity,row.path==="source_manifest.json"?null:f[row.path].pin);if(row.field in s.required_operations_fields&&row.identity)eq("required_dispatch:"+row.field,s.required_operations_fields[row.field],row.identity.sha256);}
 eq("named_dispatch_count",o["metadata/named_dispatch_fields.json"].bindings.length,27);
 const schemaLinks=[["require_actual_dependencies.py","binding",db],["require_actual_dependencies.py","contracts",ac],["require_actual_dependencies.py","source_inventory",inv],["require_actual_dependencies.py","import_receipt",ai],["restore_inputs.py","index",checkout],["install_new_source.py","contract",o["compile_source/first_compile_contract.json"]]];
 for(const[p,v,data]of schemaLinks)yes("current_schema_literal:"+p+":"+v,new RegExp(v+"\\['schema'\\]\\s*==\\s*'"+data.schema.split(".").join("\\.")+"'").test(f[p].raw));
 const literals=[
 ["restore_inputs.py","requirements['status'] == '"+req.status+"'","strict restoration discriminator"],
 ["restore_inputs.py","requirements['source_api_review_pending'] is False","strict pending false"],
 ["restore_inputs.py","'source_object_import_pairs': 14","restoration receipt count"],
 ["restore_inputs.py","CHECKOUT_INDEX_BYTES = "+f["checkout_payload_index.json"].pin.bytes,"checkout size"],
 ["restore_inputs.py","index['total_payload_bytes'] == "+c.checkout.bytes,"checkout sum"],
 ["restore_inputs.py","CHECKOUT_TREE = '"+c.checkout.tree+"'","checkout tree"],
 ["require_actual_dependencies.py","binding['source_bytes'] == plan['source_bytes'] == 9337","source bytes guard"],
 ["require_actual_dependencies.py","'"+c.source_API_status+"'","current peer status"],
 ["require_actual_dependencies.py","root_review['Root_adoption']['independent_review']['commit']","current Root peer provenance"],
 ["require_actual_dependencies.py","root_review['Root_adoption']['independent_record']['sha256']","current Root peer digest"],
 ["require_actual_dependencies.py","root_review['proof_status'] == 'SOURCE_ONLY_UNCOMPILED'","current Root proof scope"],
 ["require_actual_dependencies.py","root_review['source_status'] == 'SOURCE_API_REVIEWED_UNCOMPILED'","current Root source scope"],
 ["require_actual_dependencies.py","root_review['actual_current'] is None and root_review['actual_object'] is None","current Root null actual"],
 ["require_actual_dependencies.py","root_review['compiled'] is False","current Root uncompiled"],
 ["require_actual_dependencies.py","'PASS_EXACT_ACCEPTED_CORE_AND_GENERIC16_FULL_IMPORT_BINDING'","dependency receipt producer"],
 ["run_first_compile.py","dependency_readback['status'] == 'PASS_EXACT_ACCEPTED_CORE_AND_GENERIC16_FULL_IMPORT_BINDING'","dependency receipt consumer"],
 ["run_first_compile.py","parent_inventory['commit'] == plan['compile_preparation_commit']","parent commit consumed"],
 ["run_first_compile.py","len(parent_inventory['files']) == 7","parent file count consumed"],
 ["run_first_compile.py","['"+c.direct_import+"']","exact direct import singleton"],
 ["run_first_compile.py","plan['source_bytes'] == 9337","coordinator source bytes"],
 ["run_first_compile.py","official['source_bytes'] == 9337","official receipt source bytes"],
 ["official/run_same_object.py","SOURCE_BYTES = 9337","wrapper source bytes"],
 ["official/run_same_object.py","fresh_endpoint_audits=7","invocation receipt endpoint count"],
 ["official/run_same_object.py","'fresh_endpoint_audits': 7","report endpoint count"],
 ["run_first_compile.py","official['fresh_endpoint_audits'] == 7","endpoint receipt consumer"],
 ["install_new_source.py","contract['source_boundary_commit']=='"+c.source_commit+"'","installer source commit"],
 ["install_new_source.py","contract['source_review_status']=='"+c.source_API_status+"'","installer API status"]
 ];
 for(const[p,needle,label]of literals)yes("executable_current_literal:"+label,has(p,needle));
 for(const[p,needles]of [
 ["compile_source/harness/compile_new_module.py",[f["accepted_imports.json"].pin.sha256,f["compile_source/harness/execution_inputs.json"].pin.sha256]],
 ["restore_inputs.py",[f["requirements.json"].pin.sha256,f["checkout_payload_index.json"].pin.sha256]],
 ["install_new_source.py",[f["compile_source/first_compile_contract.json"].pin.sha256]],
 ["run_first_compile.py",[f["plan.json"].pin.sha256,c.source.sha256,c.source_API.sha256]],
 ["official/run_same_object.py",[c.source.sha256,f["official/replay_owned_module.py"].pin.sha256]]
 ])for(const needle of needles)yes("operative_hash:"+p+":"+needle,has(p,needle));
 for(const d of s.program_derivations)for(const stale of [old.source.sha256,old.source_API.record.sha256,old.source_API_status,old.source_prefix,old.staging,old.runtime])eq("no_stale_current_literal:"+d.path+":"+stale,f[d.path].raw.includes(stale),false);
 const dp=f["owned_decoder/decode_owned_original.js"].raw,pp=f["print_retained_diagnostics.py"].raw,role=o["owned_decoder/role_projection.json"],dc=o["owned_decoder/binding_contract.json"];
 eq("decoder_role_count",role.roles.length,37);eq("decoder_contract_role_count",dc.roles.length,37);
 for(const r of role.roles){yes("decoder_role_expression:"+r.role,dp.includes("['"+r.role+"',"+r.javascript_expression+"]"));yes("producer_role_expression:"+r.role,pp.includes("('"+r.role+"', "+r.python_expression+", "));eq("role_contract:"+r.role,dc.roles[r.index],{role:r.role,javascript_path_expression:r.javascript_expression});}
 for(const k of ["maximum_file_bytes","maximum_total_bytes","maximum_original_utf8_bytes","chunk_bytes"])eq("decoder_bound:"+k,dc[k],{maximum_file_bytes:4194304,maximum_total_bytes:16777216,maximum_original_utf8_bytes:67108864,chunk_bytes:3072}[k]);
 yes("decoder_new_protocol",dp.includes(c.protocol));yes("producer_new_protocol",pp.includes(c.protocol));
 eq("byte_helpers_prefix_unchanged",dp.slice(0,dp.indexOf("  const ROOT=")),donor["owned_decoder/decode_owned_original.js"].raw.slice(0,donor["owned_decoder/decode_owned_original.js"].raw.indexOf("  const ROOT=")));
 for(const k of ["actual_provider_workspace","actual_source_commit","actual_run_id","actual_job_id","actual_attempt","actual_log_sha256","actual_log_bytes","actual_original_binding_review","independent_decoder_source_review","current_operations_commit","current_plan","current_source_manifest"])eq("decoder_null_future:"+k,dc[k],null);
 eq("fresh_scope",plan.current_scope,c.current_scope);eq("actual_attempts",plan.current_source_attempts,0);eq("prior_compile_count",plan.prior_current_target_compile_calls,1);eq("prior_workflow_count",plan.prior_current_workflow_attempts,3);
 for(const[k,v]of Object.entries({first_timeout_seconds:60,official_timeout_per_step:60,address_space_limit_bytes:8589934592,lean_threads:1,stack_kib:262144,warning_as_error:true,old_import_compiles:0,old_proof_replays:0,planned_new_target_compiles:1,planned_same_object_kernel_replays:1,planned_fresh_imported_axiom_audits:1,planned_fresh_endpoint_count:7}))eq("current_limit:"+k,plan[k],v);
 return {schema:"p196.structural32.elaboration_repair1.current_author_comparisons.v1",status:checks.every(x=>x.status==="PASS")?"PASS":"FAIL",scope:"CURRENT_SOURCE_DATA_AND_REVERSIBLE_PROGRAM_DELTA_ONLY",checks,total:checks.length,passed:checks.filter(x=>x.status==="PASS").length,failed:checks.filter(x=>x.status==="FAIL").length,subject_programs_executed:0,prior_successful_checks_replayed:0};
}
return checkCurrentElaborationRepair;

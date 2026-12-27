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
 "accepted_dependencies/generic16_Root_FULL.json":"reference/generic16_Root_FULL.json","reviewed_input/"+c.name+".lean.txt":"compile_source/"+c.name+".lean.txt"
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

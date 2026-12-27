function checkCurrentStructural32(arg){
 const s=arg.state,H=arg.identity,o=s.objects,f=s.files,c=s.config,old=arg.oldProjection;
 const root="/workspace/scratch/41adaf5a294f",runtime=root+"/"+c.runtime,plan=o["plan.json"],inv=o["compile_source/harness/import_inventory.json"],req=o["requirements.json"],inputs=o["compile_source/harness/execution_inputs.json"];
 const rows=[],canonical=v=>v===null||typeof v!=="object"?JSON.stringify(v):Array.isArray(v)?"["+v.map(canonical).join(",")+"]":"{"+Object.keys(v).sort().map(k=>JSON.stringify(k)+":"+canonical(v[k])).join(",")+"}";
 function ck(id,a,e){const r={id:arg.phase+"/"+id,status:canonical(a)===canonical(e)?"PASS":"FAIL",actual:a,expected:e};rows.push(r);if(arg.onRecord)arg.onRecord(r);if(r.status!=="PASS")throw Error(r.id);}
 const has=(path,text,id)=>ck(id||path+"/"+text,f[path].raw.includes(text),true),keyed=(a,key)=>Object.fromEntries(a.map(x=>[x[key],x])),pin3=x=>({bytes:x.bytes,sha256:x.sha256,git_blob:x.git_blob});
 try {
 
 ck("counts",[inv.modules.length,inv.accepted_dependency_modules,inv.required_dependency_modules,inv.pending_full_dependency_modules,inv.prospective_total_module_closure],[14,14,14,0,15]);
 ck("new_direct",inv.direct_p196_imports,[c.direct_import]);
 const current=keyed(inv.modules,"module"),sourceRows=keyed(o["reference/accepted_source_inventory.json"].modules,"module");
 for(const row of old.modules){ck("inherited_pair/"+row.module,current[row.module],row);ck("inherited_source_inventory/"+row.module,sourceRows[row.module],row);}
 ck("new_pair",current[c.direct_import],s.extra);ck("new_source_inventory",sourceRows[c.direct_import],s.extra);
 const reached=new Set(),todo=[c.direct_import];
 while(todo.length){const name=todo.pop();if(reached.has(name))continue;if(!current[name])throw Error("Missing metadata import "+name);reached.add(name);todo.push(...current[name].direct_p196_imports);}
 ck("full_transitive_graph",Array.from(reached).sort(),Object.keys(current).sort());ck("target_excluded",reached.has(c.module),false);
 const pairFiles={};for(const row of inv.modules)for(const role of ["source","object"]){const path=root+"/"+row[role];pairFiles[path]={path,sha256:row[role+"_sha256"],bytes:row[role+"_bytes"]};}
 ck("28_source_object_paths",Object.keys(pairFiles).length,28);ck("accepted_import_receipt",keyed(o["accepted_imports.json"].protected_files,"path"),pairFiles);
 const destinations=keyed(req.destinations,"path"),protectedMap=keyed(inputs.protected_files,"path");
 ck("38_destinations",Object.keys(destinations).length,38);ck("38_contents",Object.keys(req.contents).length,38);ck("38_protected",Object.keys(protectedMap).length,38);
 for(const [path,row]of Object.entries(destinations)){
  ck("protected/"+path,protectedMap[path],{path,sha256:row.sha256,bytes:row.bytes});
  const content=req.contents[row.content_key];ck("content_key/"+path,row.content_key,row.sha256);
  ck("content_pin/"+path,{sha256:content.sha256,bytes:content.bytes},{sha256:row.sha256,bytes:row.bytes});
  ck("content_kind/"+path,["git_blob","artifact_member","runtime_manifest_field"].includes(content.kind),true);
 }
 for(const [path,row]of Object.entries(pairFiles))ck("pair_protected/"+path,protectedMap[path],row);
 const evidence=[["accepted_imports.json","accepted_imports.json"],["accepted_dependencies/accepted_source_inventory.json","reference/accepted_source_inventory.json"],["accepted_dependencies/native_cnf_verification.json","reference/native_cnf_verification.json"],["accepted_dependencies/native_cnf_canonical_summary.json","reference/native_cnf_canonical_summary.json"],["source_api_review.json","compile_source/independent_source_API_review.json"],["source_Root_API_review.json","reference/current_Root_source_API_review.json"],["accepted_dependencies/generic16_Root_FULL.json","reference/generic16_Root_FULL.json"],["reviewed_input/RollingPairResidueMemory32_0001.lean.txt","compile_source/RollingPairResidueMemory32_0001.lean.txt"]];
 for(const [dest,source]of evidence){const path=runtime+"/"+dest;ck("exact_evidence/"+dest,protectedMap[path],{path,sha256:f[source].pin.sha256,bytes:f[source].pin.bytes});}
 for(const [path,row]of Object.entries(protectedMap))if(!pairFiles[path]&&!evidence.some(([x])=>path===runtime+"/"+x)){const prior=old.destinations.find(x=>x.path===path);ck("exact_tool/"+path,row,prior?{path,sha256:prior.sha256,bytes:prior.bytes}:null);}
 ck("destination_bytes",req.required_bytes,req.destinations.reduce((n,r)=>n+r.bytes,0));ck("contents_bytes",req.unique_bytes,Object.values(req.contents).reduce((n,r)=>n+r.bytes,0));
 ck("only_original_runtime_artifacts",req.artifacts.map(x=>x.artifact_id),[17786433755,17789011542]);ck("runtime_identity",req.runtime,plan.runtime);
 ck("new_target_object_absent",Object.hasOwn(protectedMap,root+"/anchored_successor_normalization/native/lean/"+c.module.replaceAll(".","/")+".olean"),false);
 ck("requirements_counts",[req.required_paths,req.distinct_payloads,req.accepted_dependencies,req.target_closure],[38,38,14,15]);ck("inputs_counts",[inputs.dependency_count,inputs.complete_closure_count],[14,15]);
 return {phase:arg.phase,status:"PASS",checks:rows,subject_calls:0,old_successful_checks_replayed:0};
 } catch(e) {return {phase:arg.phase,status:"FAILED_CURRENT_METADATA_OBLIGATION",error:String(e),checks:rows,subject_calls:0,old_successful_checks_replayed:0};}
}
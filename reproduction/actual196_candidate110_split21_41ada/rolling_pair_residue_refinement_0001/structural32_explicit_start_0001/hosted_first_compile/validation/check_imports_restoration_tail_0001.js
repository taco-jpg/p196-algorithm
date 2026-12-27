function checkCurrentStructural32(arg){
 const s=arg.state,H=arg.identity,o=s.objects,f=s.files,c=s.config,old=arg.oldProjection;
 const root="/workspace/scratch/41adaf5a294f",runtime=root+"/"+c.runtime,plan=o["plan.json"],inv=o["compile_source/harness/import_inventory.json"],req=o["requirements.json"],inputs=o["compile_source/harness/execution_inputs.json"];
 const rows=[],canonical=v=>v===null||typeof v!=="object"?JSON.stringify(v):Array.isArray(v)?"["+v.map(canonical).join(",")+"]":"{"+Object.keys(v).sort().map(k=>JSON.stringify(k)+":"+canonical(v[k])).join(",")+"}";
 function ck(id,a,e){const r={id:arg.phase+"/"+id,status:canonical(a)===canonical(e)?"PASS":"FAIL",actual:a,expected:e};rows.push(r);if(arg.onRecord)arg.onRecord(r);if(r.status!=="PASS")throw Error(r.id);}
 const has=(path,text,id)=>ck(id||path+"/"+text,f[path].raw.includes(text),true),keyed=(a,key)=>Object.fromEntries(a.map(x=>[x[key],x])),pin3=x=>({bytes:x.bytes,sha256:x.sha256,git_blob:x.git_blob});
 try {
 
 const donorReq=JSON.parse(arg.donorFiles["requirements.json"].raw),protectedMap=keyed(inputs.protected_files,"path");
 for(const tool of ["anchored_successor_normalization/toolchain/lean-4.19.0-linux/bin/lean","anchored_successor_normalization/toolchain/p196-checker-4265/bin/lean4checker"]){const path=root+"/"+tool,prior=donorReq.destinations.find(x=>x.path===path);ck("exact_tool/"+tool,protectedMap[path],{path,sha256:prior.sha256,bytes:prior.bytes});}
 ck("destination_bytes",req.required_bytes,req.destinations.reduce((n,r)=>n+r.bytes,0));ck("contents_bytes",req.unique_bytes,Object.values(req.contents).reduce((n,r)=>n+r.bytes,0));
 ck("only_original_runtime_artifacts",req.artifacts.map(x=>x.artifact_id),[17786433755,17789011542]);ck("runtime_identity",req.runtime,plan.runtime);
 ck("new_target_object_absent",Object.hasOwn(protectedMap,root+"/anchored_successor_normalization/native/lean/"+c.module.replaceAll(".","/")+".olean"),false);
 ck("requirements_counts",[req.required_paths,req.distinct_payloads,req.accepted_dependencies,req.target_closure],[38,38,14,15]);ck("inputs_counts",[inputs.dependency_count,inputs.complete_closure_count],[14,15]);

 return {phase:arg.phase,status:"PASS",checks:rows,subject_calls:0,old_successful_checks_replayed:0};
 } catch(e) {return {phase:arg.phase,status:"FAILED_CURRENT_METADATA_OBLIGATION",error:String(e),checks:rows,subject_calls:0,old_successful_checks_replayed:0};}
}
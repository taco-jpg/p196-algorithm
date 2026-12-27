function checkCurrentStructural32(arg){
 const s=arg.state,H=arg.identity,o=s.objects,f=s.files,c=s.config,old=arg.oldProjection;
 const root="/workspace/scratch/41adaf5a294f",runtime=root+"/"+c.runtime,plan=o["plan.json"],inv=o["compile_source/harness/import_inventory.json"],req=o["requirements.json"],inputs=o["compile_source/harness/execution_inputs.json"];
 const rows=[],canonical=v=>v===null||typeof v!=="object"?JSON.stringify(v):Array.isArray(v)?"["+v.map(canonical).join(",")+"]":"{"+Object.keys(v).sort().map(k=>JSON.stringify(k)+":"+canonical(v[k])).join(",")+"}";
 function ck(id,a,e){const r={id:arg.phase+"/"+id,status:canonical(a)===canonical(e)?"PASS":"FAIL",actual:a,expected:e};rows.push(r);if(arg.onRecord)arg.onRecord(r);if(r.status!=="PASS")throw Error(r.id);}
 const has=(path,text,id)=>ck(id||path+"/"+text,f[path].raw.includes(text),true),keyed=(a,key)=>Object.fromEntries(a.map(x=>[x[key],x])),pin3=x=>({bytes:x.bytes,sha256:x.sha256,git_blob:x.git_blob});
 try {
 
 const contracts=o["acceptance_contracts.json"],peer=JSON.parse(f["compile_source/independent_source_API_review.json"].raw),ra=JSON.parse(f["reference/current_Root_source_API_review.json"].raw),fc=contracts.additional_FULL_dependencies[0],full=JSON.parse(f["reference/generic16_Root_FULL.json"].raw);
 for(const [k,v]of Object.entries(contracts.source_api.required_fields))ck("peer/"+k,peer[k],v);
 for(const [k,v]of Object.entries(contracts.Root_source_api.required_fields))ck("Root_API/"+k,ra[k],v);
 ck("genuine_FULL_exact_raw",f["reference/generic16_Root_FULL.json"].pin,{bytes:8720,sha256:"1d9522a19487c74a6d2bb301bfd8e5fc4176a5aebfecd71f2856bab3ba37fbba",git_blob:"ddf75e9ef2f7b47b43f22ad80b594d08b1e77c0f"});
 ck("exact_FULL_commit",fc.accepted_commit,"fa400ab479306e3121e0d170853e04bb163eaa2c");
 for(const [k,v]of Object.entries(fc.required_fields))ck("FULL_import_selector/"+k,full[k],v);
 ck("FULL_source",fc.source,full.source);ck("FULL_object",fc.object,full.object);ck("FULL_tuple",fc.actual_tuple,full.actual);
 ck("FULL_import_source_alias",f["reference/generic16_source.lean"].pin,pin3(full.source));
 ck("FULL_import_object_alias",f["reference/generic16_object.olean"].pin,pin3(full.object));
 ck("FULL_import_row",fc.accepted_module_row,s.extra);
 ck("historical_API_pending_preserved",[peer.pending_dependencies,ra.pending_dependencies],[1,1]);
 ck("current_pending_resolved",[plan.pending_full_dependencies,plan.current_operations_pending_FULL_imports,c.pending_full_dependencies],[0,0,0]);
 for(const key of ["source_commit","run_id","job_id"])ck("future_target_"+key,plan["actual_"+key],null);
 ck("new_target_still_uncompiled",plan.target_compiled,false);ck("FULL_not_target",full.module===c.module,false);
 return {phase:arg.phase,status:"PASS",checks:rows,subject_calls:0,old_successful_checks_replayed:0};
 } catch(e) {return {phase:arg.phase,status:"FAILED_CURRENT_METADATA_OBLIGATION",error:String(e),checks:rows,subject_calls:0,old_successful_checks_replayed:0};}
}
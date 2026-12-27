function checkCurrentStructural32(arg){
 const s=arg.state,H=arg.identity,o=s.objects,f=s.files,c=s.config,old=arg.oldProjection;
 const root="/workspace/scratch/41adaf5a294f",runtime=root+"/"+c.runtime,plan=o["plan.json"],inv=o["compile_source/harness/import_inventory.json"],req=o["requirements.json"],inputs=o["compile_source/harness/execution_inputs.json"];
 const rows=[],canonical=v=>v===null||typeof v!=="object"?JSON.stringify(v):Array.isArray(v)?"["+v.map(canonical).join(",")+"]":"{"+Object.keys(v).sort().map(k=>JSON.stringify(k)+":"+canonical(v[k])).join(",")+"}";
 function ck(id,a,e){const r={id:arg.phase+"/"+id,status:canonical(a)===canonical(e)?"PASS":"FAIL",actual:a,expected:e};rows.push(r);if(arg.onRecord)arg.onRecord(r);if(r.status!=="PASS")throw Error(r.id);}
 const has=(path,text,id)=>ck(id||path+"/"+text,f[path].raw.includes(text),true),keyed=(a,key)=>Object.fromEntries(a.map(x=>[x[key],x])),pin3=x=>({bytes:x.bytes,sha256:x.sha256,git_blob:x.git_blob});
 try {
 
 for(const [path,file]of Object.entries(f)){
  ck(path+"/pin_format",Number.isSafeInteger(file.pin.bytes)&&file.pin.bytes>0&&/^[0-9a-f]{64}$/.test(file.pin.sha256)&&/^[0-9a-f]{40}$/.test(file.pin.git_blob),true);
  if(typeof file.raw==="string")ck(path+"/exact_whole_raw",H.pinText(file.raw),pin3(file.pin));
 }
 for(const [path,value]of Object.entries(o))ck(path+"/parsed_metadata",JSON.parse(f[path].raw),value);
 ck("source_exact",f["compile_source/RollingPairResidueMemory32_0001.lean.txt"].pin,{bytes:9311,sha256:"1634b900c1345f8b2557ead7485834d6b5efd84869052ea8149a54bde853d8e6",git_blob:"4c2ef18fd00b292311d8d3906529b646f253cad7"});
 ck("source_exact_prior_input",f["compile_source/RollingPairResidueMemory32_0001.lean.txt"].raw,arg.sourceRaw);
 ck("direct_import",f["compile_source/RollingPairResidueMemory32_0001.lean.txt"].raw.split("\n").filter(x=>x.startsWith("import ")),["import "+c.direct_import]);
 ck("current_source_prints",f["compile_source/RollingPairResidueMemory32_0001.lean.txt"].raw.split("\n").filter(x=>x.startsWith("#print axioms ")),c.endpoints.map(x=>"#print axioms "+x));
 for(const helper of ["download_bootstrap_artifacts.py","restore_runtime_portable.py"])ck("two_aliases/"+helper,f[helper].pin,f["helpers/"+helper].pin);
 return {phase:arg.phase,status:"PASS",checks:rows,subject_calls:0,old_successful_checks_replayed:0};
 } catch(e) {return {phase:arg.phase,status:"FAILED_CURRENT_METADATA_OBLIGATION",error:String(e),checks:rows,subject_calls:0,old_successful_checks_replayed:0};}
}
export function reproduce(files){
 const loadCJS=(name)=>{const m={exports:{}};new Function("module",files[name])(m);return m.exports;};
 const {H}=loadCJS("hash_runtime.cjs"),I=loadCJS("interface_runtime.cjs");
 const manifest=JSON.parse(files["INPUTS_MANIFEST.json"]),context=JSON.parse(files["AUTHOR_CONTEXT.json"]),artifact=[];
 const verify=(id,ok)=>{artifact.push({id,pass:!!ok});if(!ok)throw Error("Artifact binding failed: "+id);};
 const eq=(x,y)=>JSON.stringify(x)===JSON.stringify(y);
 const text=manifest.parts.map((r,j)=>{const body=files[r.path];verify("part_pin:"+r.path,eq(H(body),{bytes:r.bytes,sha256:r.sha256,git_blob:r.git_blob}));const x=JSON.parse(body);verify("part_index:"+r.path,x.index===j);return x.text;}).join("");
 verify("assembled_input_payload",eq(H(text),manifest.assembled_payload));
 const refs=JSON.parse(text).references;
 verify("reference_count",refs.length===manifest.reference_count);
 verify("reference_total_bytes",refs.reduce((n,x)=>n+H(x.content).bytes,0)===manifest.reference_bytes);
 for(const r of refs)verify("whole_input_pin:"+r.id,eq(H(r.content),{bytes:r.bytes,sha256:r.sha256,git_blob:r.git_blob})&&r.returned_git_blob===r.git_blob&&r.complete===true);
 const get=id=>{const r=refs.find(x=>x.id===id);if(!r)throw Error("Missing input "+id);return r;};
 const json=id=>JSON.parse(get(id).content);
 const d={module:context.module,prefix:context.prefix,context,references:refs,
 oldSource:get("failed-source"),originalAudit:get("original-audit"),original:get("saved-original-diagnostics"),historical:get("historical-genuine"),diagnostics:get("derived-compiler-diagnostics"),
 currentSource:get("core:sources/NineFifteenOneTenIncoming.lean.txt").content,currentAudit:get("core:sources/ImportedAudit.lean.txt").content,
 delta:json("core:REPAIR_DELTA.json"),api:json("bound:API_BINDINGS.json"),failure:json("core:MEASURED_FAILURE_BINDING.json"),status:json("bound:SOURCE_STATUS.json"),
 binding:json("bound:ACTUAL_SOURCE_BINDING.json"),evidence:json("bound:ACTUAL_GIT_METADATA.json")};
 const source=loadCJS("check_source.cjs").checkSource(d,H,I),binding=loadCJS("check_binding.cjs").checkBinding(d,H);
 return{schema:"p196-measured-repair-returned-reproduction-v1",source,binding,artifact_checks:artifact,
 checks_passed:source.checks_passed+binding.checks_passed+artifact.filter(x=>x.pass).length,
 checks_failed:source.checks_failed+binding.checks_failed+artifact.filter(x=>!x.pass).length,
 original_endpoint_calls:0,parser_invocations:0,lean_invocations:0,proof_replays:0};
}

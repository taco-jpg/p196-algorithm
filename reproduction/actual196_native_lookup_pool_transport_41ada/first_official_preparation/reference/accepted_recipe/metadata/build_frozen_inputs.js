function buildSignedCaptureFrozenInputs(F,C,A) {
 const map={}, provenance={};
 const add=(path,pin,origin)=>{
  if(path.startsWith(C.root+"/"))path=path.slice(C.root.length+1);
  if(path.startsWith("/")||path.includes("\\")||path.split("/").some(x=>!x||x==="."||x===".."))throw Error("canonical input path");
  const d={path,sha256:pin.sha256,bytes:pin.bytes};
  if(!/^[0-9a-f]{64}$/.test(d.sha256)||!Number.isSafeInteger(d.bytes)||d.bytes<0)throw Error("descriptor");
  if(map[path]&&(map[path].sha256!==d.sha256||map[path].bytes!==d.bytes))throw Error("input conflict "+path);
  map[path]=d;(provenance[path]??=[]).push(origin);
 };
 const inputs=JSON.parse(F["original_hosted_compile_source/compile_source/harness/execution_inputs.json"]);
 for(const row of inputs.protected_files)add(row.path,row,"original_201_input");
 const source="anchored_successor_normalization/native/lean/"+C.module.replaceAll(".","/")+".lean";
 add(source,{sha256:C.source_sha256,bytes:C.source_bytes},"genuine_compiled_source");
 add(source.replace(/\.lean$/,".olean"),{sha256:C.object_sha256,bytes:C.object_bytes},"genuine_compiled_object");
 for(const [path,pin]of Object.entries(A)){
  if(path.startsWith("original_hosted_compile_source/")&&!path.startsWith("original_hosted_compile_source/checkout_payloads/"))add(C.d+"/"+path,pin,"exact_original_prepared_source");
  if(path.startsWith("original_compile_evidence/")){
   add(C.d+"/"+path,pin,"exact_original_published_evidence");
   if(pin.original_path?.startsWith(C.root+"/"))add(pin.original_path,pin,"observed_original_workspace_path");
  }
 }
 const attempt=C.d+"/compile_history/"+C.group+"/attempt_0001/";
 const mirrors={"compiler_stage_log.log":"compiler.log","compiler_stage_started.json":"started.json","compiler_stage_receipt.json":"receipt.json","compiler_stage_mirrors.json":"mirrors.json","compiler_stage_object.olean":"module.olean","compiler_stage_source_snapshot.lean":"source.lean.snapshot"};
 for(const [p,q]of Object.entries(mirrors))add(attempt+q,A["original_compile_evidence/"+p],"exact_original_stage_copy");
 for(const name of ["execution_inputs.json","import_inventory.json","endpoint_plan.json","compile_new_module.py"])add(C.d+"/harness/"+name,A["original_hosted_compile_source/compile_source/harness/"+name],"original_harness_copy");
 add(C.d+"/first_compile_operations_review.json",A["history/original_compile_operations_review.json"],"original_operations_review");
 for(const name of ["source_scope.py.inc","run_first_replay.py.template","replay_owned_module.py","plan_seed.json","actual_compile_acceptance.json"])add(C.d+"/official_gate/"+name,A[name],"current_source_reviewed_official_input");
 const rows=Object.values(map).sort((a,b)=>a.path<b.path?-1:a.path>b.path?1:0);
 if(rows.some(x=>x.path.startsWith(C.d+"/hosted_official_runtime/")))throw Error("runtime collision");
 return {map,provenance,inventory:{schema:"p196-native-signed-capture-semantics-first-official-frozen-inputs-v1",original_input_count:201,original_compile_protection_count:202,source_sha256:C.source_sha256,object_sha256:C.object_sha256,files:rows,subject_calls:0,compiler_calls:0,proof_calls:0}};
}

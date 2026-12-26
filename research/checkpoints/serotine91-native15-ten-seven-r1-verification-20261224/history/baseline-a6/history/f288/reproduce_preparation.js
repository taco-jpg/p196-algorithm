
function reproduceSeventeenPairPreparation(payload,spec) {
 const P=raw=>{const b=utf8(raw);return {bytes:b.length,sha256:sha256(b),git_blob:gitBlob(b)};};
 const B=x=>typeof x==="string"?x:x.content,save=v=>JSON.stringify(v,null,2)+"\n";
 const staged={},receipts={};const stage=(path,rawOrPin)=>{
  if(Object.hasOwn(staged,path))throw Error("Duplicate prepared path "+path);
  const pin=typeof rawOrPin==="string"?P(rawOrPin):rawOrPin;staged[path]={bytes:pin.bytes,sha256:pin.sha256};
 };
 const F="P196.Foundations.LychrelDigitSums",R="P196.Direct196Nongrowth.ElevenFiveFourFiveRepeatZero",I="P196.Direct196Nongrowth.ElevenFiveFourFiveRepeatZeroIncoming";
 for(const name of ["seventeen_nine_following_two_gate.py","successor_gate.py","consumer_runtime_hydrate.py","lean_source.py","repeat_zero_binding.py","incoming_binding.py"])stage(name,B(payload[name]));
 for(const row of spec.modules){
  const short=row.module.split(".").pop();
  stage("work/"+row.module.replaceAll(".","/")+".lean",B(payload["sources/"+short+".lean.txt"]));
  stage(row.audit_path,B(payload[row.audit_path]));
  for(const name of ["SOURCE_PACKET.json","ENDPOINTS.json","independent_source_delta_review.json","original_full_source_packet.json","original_full_source_review.json"]){
   const rel="targets/"+short+"/"+name;stage("provenance/"+rel,B(payload[rel]));
  }
 }
 const origin=JSON.parse(B(payload["FOUNDATION_ORIGIN.json"])),copied=[];
 for(const suffix of [".lean",".olean",".trace"]){
  const d=origin.material[suffix];stage("work/"+F.replaceAll(".","/")+suffix,d);
  copied.push({suffix,bytes:d.bytes,sha256:d.sha256,git_blob:d.git_blob});
 }
 for(const [key,folder]of [["accepted_repeat_zero","repeat-zero"],["accepted_incoming","incoming"]]){
  const bound=spec[key];
  for(const [role,suffix]of [["source",".lean"],["object",".olean"]])stage("work/"+bound.module.replaceAll(".","/")+suffix,bound.files[role]);
  for(const [role,d]of Object.entries(bound.files))if(!["source","object"].includes(role))stage("provenance/"+folder+"/"+role,d);
 }
 for(const name of ["input.json","FOUNDATION_ORIGIN.json","repeat-zero/EXPECTED_ROW.json","incoming/EXPECTED_ROW.json"])stage("provenance/"+name,B(payload[name]));
 const pins=b=>Object.fromEntries(Object.entries(b.files).map(([k,d])=>[k,{bytes:d.bytes,sha256:d.sha256,git_blob:d.git_blob}]));
 const r=spec.accepted_repeat_zero;
 const repeat={status:"EXACT_ORIGINAL_REPEAT_ZERO_FULL2_BATCH_CONTEXT_VALIDATED_COPY_ONLY",module:R,
  identity:r.identity,source_candidate:r.source_candidate,workflow_run:String(r.workflow_run),original_batch_index:3,
  original_batch_modules:r.original_batch_modules,original_endpoint_counts:r.original_endpoint_counts,original_accepted_prefix:r.original_accepted_prefix,
  restored_modules:[F,R],original_files:pins(r),native_processes:0,dependency_compilations:0,dependency_replays:0};
 const i=spec.accepted_incoming;
 const incoming={status:"EXACT_ORIGINAL_INCOMING_FULL2_BATCH_PREFIX_VALIDATED_COPY_ONLY",module:I,
  identity:i.identity,source_candidate:i.source_candidate,workflow_run:String(i.workflow_run),original_batch_index:1,
  original_batch_modules:i.original_batch_modules,original_endpoint_counts:i.original_endpoint_counts,
  original_dependencies:i.original_dependencies,original_accepted_prefix:i.original_accepted_prefix,restored_modules:[F,R,I],
  prefix_objects_restored:false,original_files:pins(i),native_processes:0,dependency_compilations:0,dependency_replays:0};
 const foundation={status:"EXACT_ORIGINAL_FOUNDATION_GIT_BLOBS_COPIED_NO_NATIVE",carrier:origin.carrier,files:copied,
  native_processes:0,dependency_compilations:0,dependency_replays:0,provider_proof_archives_downloaded:0};
 for(const [name,value]of [["REPEAT_ZERO_COPY_RECEIPT.json",repeat],["INCOMING_COPY_RECEIPT.json",incoming],["FOUNDATION_COPY_RECEIPT.json",foundation]]){
  const raw=save(value);stage("provenance/"+name,raw);receipts[name]={value,raw,pin:P(raw)};
 }
 const files=Object.fromEntries(Object.keys(staged).sort().map(k=>[k,staged[k]]));
 const control={schema:"p196-r91-seventeen-nine-following-two-control-v1",status:spec.status,modules:spec.modules,
  dependencies:spec.dependencies,accepted_repeat_zero:r,accepted_incoming:i,toolchain:spec.toolchain,checker_commit:spec.checker_commit,
  runtime:spec.runtime,source_origins:spec.source_origins,dependency_compilations:0,dependency_replays:0,files};
 const raw=save(control);return {control,raw,pin:P(raw),files,receipts};
}

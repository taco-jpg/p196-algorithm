
function reproduceModesFoundationPreparation(payload,spec,driver,controlSchema) {
 const B=x=>typeof x==="string"?x:x.content,P=raw=>{const b=utf8(raw);return {bytes:b.length,sha256:sha256(b),git_blob:gitBlob(b)};},save=x=>JSON.stringify(x,null,2)+"\n";
 const files={};
 const stage=(path,body)=>{if(Object.hasOwn(files,path))throw Error("Repeated staging path "+path);const p=typeof body==="string"?P(body):body;files[path]={bytes:p.bytes,sha256:p.sha256};};
 for(const name of [driver,"successor_gate.py","consumer_runtime_hydrate.py","lean_source.py"])stage(name,B(payload[name]));
 for(const row of spec.modules){
  const short=row.module.split(".").pop();
  stage("work/"+row.module.replaceAll(".","/")+".lean",B(payload["sources/"+short+".lean.txt"]));
  stage(row.audit_path,B(payload[row.audit_path]));
  for(const name of ["SOURCE_PACKET.json","ENDPOINTS.json","support_source_review.json","original_source_packet.json","original_full_source_review.json"]){
   const path="targets/"+short+"/"+name;stage("provenance/"+path,B(payload[path]));
  }
 }
 const origin=JSON.parse(B(payload["FOUNDATION_ORIGIN.json"])),copied=[];
 for(const suffix of [".lean",".olean",".trace"]){
  const p=origin.material[suffix];stage("work/P196/Foundations/LychrelDigitSums"+suffix,p);
  copied.push({suffix,bytes:p.bytes,sha256:p.sha256,git_blob:p.git_blob});
 }
 for(const name of ["input.json","FOUNDATION_ORIGIN.json"])stage("provenance/"+name,B(payload[name]));
 const receipt={status:"EXACT_ORIGINAL_FOUNDATION_GIT_BLOBS_COPIED_NO_NATIVE",carrier:origin.carrier,files:copied,
  native_processes:0,dependency_compilations:0,dependency_replays:0,provider_proof_archives_downloaded:0};
 const receiptRaw=save(receipt);stage("provenance/FOUNDATION_COPY_RECEIPT.json",receiptRaw);
 const sorted=Object.fromEntries(Object.keys(files).sort().map(k=>[k,files[k]]));
 const control={schema:controlSchema,status:spec.status,modules:spec.modules,dependencies:spec.dependencies,toolchain:spec.toolchain,
  checker_commit:spec.checker_commit,runtime:spec.runtime,source_origins:spec.source_origins,dependency_compilations:0,dependency_replays:0,files:sorted};
 const raw=save(control);return {control,raw,pin:P(raw),files:sorted,foundationReceipt:{value:receipt,raw:receiptRaw,pin:P(receiptRaw)}};
}

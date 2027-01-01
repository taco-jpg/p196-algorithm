async function recoverNextOriginal36Batch(){
 const IO=new Function("tools","store","load",load("io_raw")+";return{H,raw,get,put};")(tools,store,load),H=IO.H();
 const batches=load("g36_recovery_batches"),done=load("g36_recovery_completed_batches")||[];
 const index=batches.findIndex((_,i)=>!done.includes(i));if(index<0)return{status:"ALL_BATCHES_COMPLETE",batches:done.length};
 const wanted=new Set(batches[index]),C=new Function(load("cloud_codec_raw")+";return{inflateP196Zlib,decodeP196Utf8,recoveryBase64,encodeP196Base64};")(),dec=new Function(load("selected_cloud_decoder_raw")+";return decodeCloudFilesSelected;")();
 const d=dec(load("g36_whole_log_raw"),H,C.inflateP196Zlib,C.decodeP196Utf8,C.recoveryBase64,C.encodeP196Base64,path=>wanted.has(path));
 if(d.files.length!==wanted.size)throw Error("selected recovery count");
 const records=[];
 for(const f of d.files){
  store("g36_recovered_file_"+f.pin.git_blob,f.content);
  const r=await tools.mcp__codex_apps__github_create_blob({repository_full_name:"taco-jpg/p196-algorithm",content:f.content,encoding:f.encoding});
  if(r.isError||r.structuredContent?.sha!==f.pin.git_blob)throw Error("recovered create identity "+f.path);
  records.push({path:f.path,pin:f.pin,encoding:f.encoding,cloud_whole_identity_verified:true,created:true,binary_physical_readback_pending:f.encoding==="base64"});
 }
 const texts=records.filter(r=>r.encoding==="utf-8");
 const rbs=await Promise.allSettled(texts.map(async r=>{const x=await IO.raw(r.pin);if(x.raw!==load("g36_recovered_file_"+r.pin.git_blob))throw Error("full text readback "+r.path);return{path:r.path,pin:r.pin,full_readback:true};}));
 for(const r of rbs)if(r.status!=="fulfilled")throw r.reason;
 for(const r of records)if(r.encoding==="utf-8")r.full_readback=true;
 const old=load("g36_published_original_files")||[],by=new Map(old.map(r=>[r.path,r]));
 for(const r of records){if(by.has(r.path)&&!H.equal(by.get(r.path).pin,r.pin))throw Error("original path changed");by.set(r.path,r);}
 const all=[...by.values()];store("g36_published_original_files",all);done.push(index);store("g36_recovery_completed_batches",done);
 const progress={schema:"P196_ORIGINAL36_BOUNDED_EVIDENCE_RECOVERY_PROGRESS_V1",whole_log:{git_blob:"ef5bdf637f291e489bff84b805cba88c35a23bef",bytes:7035164,sha256:"3502e294a5070c83122778745df4d9afb91cb2b19b8a4418feb59fd4cf111d43"},decoder:load("selected_cloud_decoder_pin"),decoder_inverse:load("selected_cloud_decoder_inverse_pin"),completed_batches:done,batch_count:batches.length,recovered_files:all.length,expected_files:402,files:all,actual_observer_invocations:0,original_endpoint_reacquisitions:0,source_reexecutions:0,status:all.length===402?"ALL_EXPORTED_BYTES_RECOVERED_PHYSICAL_BINARY_READBACK_PENDING":"PARTIAL_RECOVERY_NO_ADOPTION"};
 const pin=await IO.put("g36_recovery_progress",progress);store("g36_recovery_progress",progress);
 return{index,batch_files:records.length,total_recovered:all.length,batches_done:done.length,total_batches:batches.length,progress:pin,status:progress.status};
}
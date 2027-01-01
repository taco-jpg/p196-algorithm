async function checkOriginal36BinaryBatch(start,end){
 const IO=new Function("tools","store","load",load("io_raw")+";return{H,raw,get,put};")(tools,store,load),H=IO.H();
 const C=new Function(load("cloud_codec_raw")+";return{recoveryBase64,encodeP196Base64};")();
 const stage=load("cp626_publish_result"),verified=load("cp626_stage_verification");
 if(!stage||verified?.status!=="ALL_PATHS_MATCH"||verified.commit!==stage.commit)throw Error("Stage not verified");
 const files=load("g36_published_original_files").filter(x=>x.encoding==="base64").slice(start,end);
 const results=await Promise.allSettled(files.map(async f=>{
  const path="research/checkpoints/494839-original-guard36/completed/raw/"+f.path;
  const r=await tools.mcp__codex_apps__github_fetch_file({repository_full_name:"taco-jpg/p196-algorithm",path,ref:stage.commit,encoding:"base64"});
  const d=r.structuredContent;if(r.isError||d?.encoding!=="base64"||d.git_lfs_pointer||d.sha!==f.pin.git_blob)throw Error("Binary path "+f.path);
  const b64=d.content.replace(/\s/g,""),b=C.recoveryBase64(b64),head=H.utf8("blob "+b.length+"\0"),joined=new Uint8Array(head.length+b.length);joined.set(head);joined.set(b,head.length);
  const actual={git_blob:H.sha1(joined),bytes:b.length,sha256:H.sha256(b)};
  if(!H.equal(actual,f.pin)||b64!==load("g36_recovered_file_"+f.pin.git_blob))throw Error("Binary complete identity "+f.path);
  return{original_path:f.path,physical_path:path,commit:stage.commit,pin:actual,complete_byte_readback:true,original_base64_equal:true};
 }));
 const saved=load("g36_binary_readbacks")||[];
 for(let i=0;i<results.length;i++){const r=results[i];if(r.status==="fulfilled"){if(saved.some(x=>x.original_path===r.value.original_path))throw Error("Duplicate binary readback");saved.push(r.value);store("g36_binary_readbacks",saved);}else throw Error(files[i].path+": "+String(r.reason));}
 return{start,end,completed:saved.length,total:22};
}
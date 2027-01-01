async function publishRecovered33(limit=20){
 const IO=new Function("tools","store","load",load("io_raw")+";return{H,raw,get,put};")(tools,store,load);
 const files=load("g33_unique_payloads"), published=load("g33_published_blobs"), pending=load("g33_binary_path_readback_pending")||[];
 const known=new Set(published.map(r=>r.pin.git_blob));let created=0;
 for(const f of files){if(known.has(f.pin.git_blob))continue;if(created>=limit)break;
  const r=await tools.mcp__codex_apps__github_create_blob({repository_full_name:"taco-jpg/p196-algorithm",content:f.content,encoding:f.encoding});
  if(r.isError||r.structuredContent?.sha!==f.pin.git_blob)throw Error("Payload create mismatch "+f.path);
  if(f.encoding==="utf-8"){const rb=await IO.raw(f.pin);if(rb.raw!==f.content)throw Error("Payload readback mismatch "+f.path);}
  else pending.push({path:f.path,pin:f.pin,status:"GIT_CREATE_SHA_MATCH_PHYSICAL_PATH_READBACK_PENDING"});
  published.push({pin:f.pin,path:f.path,encoding:f.encoding,status:f.encoding==="utf-8"?"CREATED_FULL_READBACK_MATCH":"CREATED_SHA_MATCH_PATH_READBACK_PENDING"});
  known.add(f.pin.git_blob);created++;store("g33_published_blobs",published);store("g33_binary_path_readback_pending",pending);
 }
 return{created,published:published.length,total:files.length,binary_pending:pending.length,remaining:files.length-published.length};
}
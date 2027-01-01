async function prefetchOriginal37MembersBatch(maxCount=24,maxBytes=8000000){
 const IO=new Function("tools","store","load",load("io_raw")+";return{H,raw,get,put};")(tools,store,load),H=IO.H();
 const decode=new Function(load("cloud_codec_raw")+";return recoveryBase64;")();
 const unique=load("g37_original_unique_members"),done=load("g37_original_member_readbacks")||{},batch=[];let planned=0;
 for(const row of unique){if(done[row.pin.git_blob])continue;if(batch.length>=maxCount||(batch.length&&planned+row.pin.bytes>maxBytes))break;batch.push(row);planned+=row.pin.bytes;}
 const results=await Promise.allSettled(batch.map(async row=>{
  const k="g37_member_base64_"+row.pin.git_blob;
  let encoded=load(k),cached=typeof encoded==="string";
  if(!cached){
   const r=await tools.mcp__codex_apps__github_fetch_file({repository_full_name:"taco-jpg/p196-algorithm",path:"research/checkpoints/494839-original-guard37/original-result/raw/"+row.path,ref:load("cp632_publish_result").commit,encoding:"base64"});
   if(r.isError||r.structuredContent?.encoding!=="base64"||r.structuredContent?.sha!==row.pin.git_blob||r.structuredContent?.git_lfs_pointer)throw Error("Git file read "+row.path+" "+JSON.stringify({isError:r.isError,error:r.isError?r.content:undefined,encoding:r.structuredContent?.encoding,sha:r.structuredContent?.sha}));
   encoded=r.structuredContent.content.replace(/[\r\n\t ]/g,"");store(k,encoded);
  }
  const bytes=decode(encoded),head=H.utf8("blob "+bytes.length+"\0"),git=new Uint8Array(head.length+bytes.length);git.set(head);git.set(bytes,head.length);
  const pin={git_blob:H.sha1(git),bytes:bytes.length,sha256:H.sha256(bytes)};
  if(!H.equal(pin,row.pin))throw Error("Recovered original member identity "+row.path);
  return{path:row.path,pin,cached,whole_bytes_read:true};
 }));
 const failures=[];
 for(let i=0;i<results.length;i++){const r=results[i];if(r.status==="fulfilled")done[r.value.pin.git_blob]=r.value;else failures.push({path:batch[i].path,error:String(r.reason)});}
 store("g37_original_member_readbacks",done);
 const report={complete:Object.keys(done).length,total:unique.length,verified_unique_bytes:Object.values(done).reduce((n,x)=>n+x.pin.bytes,0),batch:batch.length,failures};
 store("g37_original_prefetch_progress",report);return report;
}
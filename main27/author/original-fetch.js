return async function(H,S,tools,store,load,rounds=4){
 const all=load("m27:original_versions").filter(x=>!x.generated);
 const completed=()=>all.filter(v=>load("m27:blob:"+v.git_blob)).length;
 for(let round=0;round<rounds;round++){
  const todo=all.filter(v=>!load("m27:blob:"+v.git_blob)).slice(0,12);
  if(!todo.length)break;
  const rs=await Promise.allSettled(todo.map(async v=>{
   const provider=await tools.mcp__codex_apps__github_fetch_blob({repository_full_name:"taco-jpg/p196-algorithm",blob_sha:v.git_blob});
   const raw=provider.structuredContent?.content??provider.structuredContent?.structuredContent?.content;
   if(typeof raw!=="string")throw Error("no complete content "+v.git_blob);
   const h=S.createBlobHasher(v.bytes);for(let i=0;i<raw.length;i+=100000)h.updateUtf8(raw.slice(i,i+100000));
   const identity=h.digest();if(identity.git_blob!==v.git_blob||identity.bytes!==v.bytes)throw Error("original identity "+v.git_blob);
   let doc;try{doc=JSON.parse(raw);}catch{}
   const record={raw,doc,identity,whole_readback:true};
   store("m27:blob:"+v.git_blob,record);
   const keys=load("m27:blob_keys")??[];const k="m27:blob:"+v.git_blob;if(!keys.includes(k)){keys.push(k);store("m27:blob_keys",keys);}
   return identity;
  }));
  const failures=rs.flatMap((r,i)=>r.status==="rejected"?[{version:todo[i],error:String(r.reason)}]:[]);
  if(failures.length){store("m27:blob_failures",failures);throw Error(JSON.stringify(failures));}
 }
 return {whole_read:completed(),total:all.length,complete_bytes:all.filter(v=>load("m27:blob:"+v.git_blob)).reduce((n,v)=>n+v.bytes,0)};
};
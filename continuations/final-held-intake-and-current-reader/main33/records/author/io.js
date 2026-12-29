return function(H,tools,store,load){
 const repo="taco-jpg/p196-algorithm";
 const same=(a,b)=>["git_blob","bytes","sha256"].every(k=>a[k]===b[k]);
 async function fetch(pin,key){
  const r=await tools.mcp__codex_apps__github_fetch_blob({repository_full_name:repo,blob_sha:pin.git_blob});
  const body=r.structuredContent&&r.structuredContent.content;
  if(typeof body!=="string"||!same(H.pin(body),pin))throw Error("Whole literal identity differs: "+key);
  const value={identity:pin,text:body};store(key,value);return value;
 }
 async function publish(body,key){
  const pin=H.pin(body);store(key+":intent",{identity:pin,text:body,status:"PREPARED"});
  const created=await tools.mcp__codex_apps__github_create_blob({repository_full_name:repo,content:body,encoding:"utf-8"});
  store(key+":create-provider",created);
  if(created.structuredContent?.sha!==pin.git_blob)throw Error("Created Git identity differs: "+key);
  const actual=await fetch(pin,key);store(key+":publication",{identity:pin,created:true,whole_literal_readback:true});return actual;
 }
 return {fetch,publish};
}
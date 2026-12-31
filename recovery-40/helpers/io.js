return function(H,tools){
 async function get(sha,expected=null){
  let timer;const result=await Promise.race([tools.mcp__codex_apps__github_fetch_blob({repository_full_name:"taco-jpg/p196-algorithm",blob_sha:sha}),new Promise((_,reject)=>{timer=setTimeout(()=>reject(Error("PROVIDER_DEADLINE:"+sha)),20000);})]);clearTimeout(timer);
  if(result.isError||typeof result.structuredContent?.content!=="string")throw Error("PROVIDER:"+sha);
  const body=result.structuredContent.content,identity=H.pin(body);
  if(identity.git_blob!==sha||expected&&Object.entries(expected).some(([k,v])=>identity[k]!==v))throw Error("WHOLE_PIN:"+sha);
  return {body,identity};
 }
 async function host(body){
  const identity=H.pin(body),reply=await tools.mcp__codex_apps__github_create_blob({repository_full_name:"taco-jpg/p196-algorithm",content:body,encoding:"utf-8"});
  if(reply.isError||reply.structuredContent?.sha!==identity.git_blob)throw Error("CREATE_ACK");
  const got=await get(identity.git_blob,identity);if(got.body!==body)throw Error("FULL_READBACK");
  return {identity,CREATE_acknowledged:true,whole_readback:true};
 }
 return {get,host};
};
async function publishRetainedCompressedOriginal(key,tools,load,store,C) {
  const x=load(key);
  if(x?.status==="REMOTE_FULL_BINARY_READBACK")return x.pin;
  if(x?.status!=="PREPARED")throw Error("compressed publication state "+key);
  const bytes=C.decode(x.base64),pin=C.pinBytes(bytes);
  if(JSON.stringify(pin)!==JSON.stringify(x.pin)||C.encode(bytes)!==x.base64)throw Error("compressed original byte identity");
  store(key,{...x,status:"CREATE_DISPATCHED"});
  const created=await tools.mcp__codex_apps__github_create_blob({repository_full_name:"taco-jpg/p196-algorithm",content:x.base64,encoding:"base64"});
  store(key,{...load(key),create_response:created,status:"CREATE_RESPONSE_RECEIVED"});
  if(created.isError||created.structuredContent?.sha!==pin.git_blob)throw Error("compressed create outcome");
  const response=await tools.mcp__codex_apps__github_fetch({url:"https://api.github.com/repos/taco-jpg/p196-algorithm/git/blobs/"+pin.git_blob});
  store(key,{...load(key),read_response:response});
  if(response.isError||typeof response.structuredContent?.content!=="string")throw Error("compressed readback unavailable");
  const obj=JSON.parse(response.structuredContent.content);
  if(obj.encoding!=="base64"||obj.size!==pin.bytes||obj.sha!==pin.git_blob||typeof obj.content!=="string")throw Error("Git blob metadata");
  const encoded=obj.content.replace(/\n/g,"");
  if(encoded!==x.base64||JSON.stringify(C.pinBytes(C.decode(encoded)))!==JSON.stringify(pin))throw Error("complete compressed readback");
  store(key,{...x,status:"REMOTE_FULL_BINARY_READBACK",git_readback:{sha:obj.sha,size:obj.size,encoding:obj.encoding},raw_gzip_decodes:0,raw_identity_verified:false,installed:false});
  return pin;
}

async function createRetainedCompressedOnce(key,tools,load,store,C) {
  const x=load(key);
  if(x?.status==="REMOTE_FULL_BINARY_READBACK"||x?.status==="CREATED_COMMITTED_BASE64_READBACK_PENDING")return x.pin;
  const pin=C.pinBytes(C.decode(x.base64));
  if(JSON.stringify(pin)!==JSON.stringify(x.pin))throw Error("compressed original byte identity");
  if(x.status==="CREATE_RESPONSE_RECEIVED"){
    if(x.create_response?.isError||x.create_response?.structuredContent?.sha!==pin.git_blob)throw Error("unknown previous compressed creation");
    store(key,{...x,status:"CREATED_COMMITTED_BASE64_READBACK_PENDING",prior_read_failure_preserved:true});
    return pin;
  }
  if(x.status!=="PREPARED")throw Error("compressed creation state");
  store(key,{...x,status:"CREATE_DISPATCHED"});
  const r=await tools.mcp__codex_apps__github_create_blob({repository_full_name:"taco-jpg/p196-algorithm",content:x.base64,encoding:"base64"});
  store(key,{...load(key),create_response:r,status:"CREATE_RESPONSE_RECEIVED"});
  if(r.isError||r.structuredContent?.sha!==pin.git_blob)throw Error("compressed create outcome");
  store(key,{...load(key),status:"CREATED_COMMITTED_BASE64_READBACK_PENDING"});
  return pin;
}

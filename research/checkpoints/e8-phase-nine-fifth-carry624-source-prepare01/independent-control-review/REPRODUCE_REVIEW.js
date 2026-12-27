function reproduceFifthReview(ordinaryTexts,H,G){
 const parse=sha=>{const text=ordinaryTexts[sha];if(typeof text!=="string")throw Error("Missing ordinary body "+sha);const pin=G.textPin(text);if(pin.git_blob!==sha)throw Error("Git body mismatch "+sha);let json;try{json=JSON.parse(text);}catch{}return {pin,text,...(json===undefined?{}:{json}),full_readback:true};};
 const manifest=parse("61ce2cfd1770c6c3375e1f96a7ab59e26f54c3b9").json;
 const bodies=Object.fromEntries(manifest.artifacts.map(x=>[x.pin.git_blob,parse(x.pin.git_blob)]));
 const roles={};for(const x of manifest.artifacts)for(const role of x.roles)if(role.startsWith("verifier input "))roles[role.slice(15)]=bodies[x.pin.git_blob];
 const api=parse("65dcd9c29e95d8324af9a719d4a23a2727ce0934").json,inverse=parse("59b4ac67200c42581a12fb5b74db4435692e7183").json;
 const control=eval("("+ordinaryTexts["ff6ec6c0a9f056715941c441e28994391f9f85e1"]+")")({roles,inverse,api},H,G);
 const packet=parse("baaf9dee3a5c3dadc023f7fb8cfcee272b290a5b");
 const binding=eval("("+ordinaryTexts["20308646e54bee65f4c2d9ff7900ae143363eb43"]+")")({roles,constants:control.constants,packet:packet.json,manifest,bodies},H,G);
 const saved=parse("c6dfb2f195a69ee441493e3f59022e28df82571f").json;
 const tree=eval("("+ordinaryTexts["8bc1cc90d901a7000fbcb02dafdcdb8f8e473be8"]+")")({
  roles,constants:control.constants,selectors:control.selectors,packet:packet.json,packet_pin:packet.pin,
  whole:parse("48908cdc85a335306b1a5d03b8173ecfd74f1799").json,manifest,
  custody:parse("3918fd7af6732669aac154c1086b9b8ee65d3a56").json,
  handoff:parse("f9e31176b978f12606b876d61e251e35a3f616c4").json,
  trees:saved.complete_canonical_trees,bodies,
  baseline_bindings:parse("71fed3bbc58552248d074b66179f65dbf908509c").json,
  commits:saved.commits,detached_receipt:parse("b0a153814f852c3f39b95b10818c192c341aca16").json
 },H,G);
 const parts=[control,binding,tree];
 if(parts.some(x=>x.status!=="PASS"))throw Error(JSON.stringify(parts.flatMap(x=>x.failures)));
 return {status:"PASS",check_counts:parts.map(x=>x.check_count),total:parts.reduce((s,x)=>s+x.check_count,0),candidate:tree.candidate,tree:tree.tree};
}

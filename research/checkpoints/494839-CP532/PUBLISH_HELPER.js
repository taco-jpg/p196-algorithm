async function publish(key,raw){
 const H=new Function(load("hash_helpers")+";return{textPin};")(),pin=H.textPin(raw);
 store(key+"_raw",raw);store(key+"_pin",pin);
 const r=await tools.mcp__codex_apps__github_create_blob({repository_full_name:"taco-jpg/p196-algorithm",content:raw,encoding:"utf-8"});
 if(r.isError||r.structuredContent?.sha!==pin.git_blob)throw Error("Blob publication mismatch "+key);
 store(key+"_published",true);return pin;
}

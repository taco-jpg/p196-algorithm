
async function publish(key,raw){
const H=new Function(load("hash_helpers")+";return{textPin};")();
const pin=H.textPin(raw);
const r=await tools.mcp__codex_apps__github_create_blob({repository_full_name:"taco-jpg/p196-algorithm",content:raw,encoding:"utf-8"});
if(r.structuredContent?.sha!==pin.git_blob)throw Error("Git blob identity mismatch for "+key);
store(key+"_raw",raw);store(key+"_pin",pin);return pin;}

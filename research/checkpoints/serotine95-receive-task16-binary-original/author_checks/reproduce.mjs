import { readFileSync } from "node:fs";
// Run from the checkpoint directory after materializing the pinned ordinary references
// under author_checks/inputs/<reference key>. No original endpoints are used.
const manifest=JSON.parse(readFileSync("author_checks/INPUTS.json","utf8"));
const scripts={};
for(const name of Object.keys(manifest.script_pins)){
 if(!/^[A-Za-z0-9_.-]+$/.test(name))throw Error("Unsafe script name");
 scripts[name]=readFileSync("author_checks/"+name,"utf8");
}
const files={};
for(const key of Object.keys(manifest.references)){
 if(key.startsWith("/")||key.includes("\\")||key.split("/").some(x=>!x||x==="."||x===".."))throw Error("Unsafe reference key");
 files[key]=readFileSync("author_checks/inputs/"+key,"utf8");
}
const allowed=["hash_runtime.js","check_source.js","run_reproduction.js"],cache={};
function required(name){
 const key=name.startsWith("./")?name.slice(2):name;
 if(!allowed.includes(key))throw Error("Unsupported dependency "+name);
 if(cache[key])return cache[key].exports;
 const module={exports:{}};cache[key]=module;
 Function("require","module","exports",scripts[key])(required,module,module.exports);
 return module.exports;
}
const result=required("./run_reproduction.js").runTask16ReceiverReproduction(manifest,files,scripts);
process.stdout.write(JSON.stringify(result,null,2)+"\n");
if(result.checks_failed)process.exitCode=1;

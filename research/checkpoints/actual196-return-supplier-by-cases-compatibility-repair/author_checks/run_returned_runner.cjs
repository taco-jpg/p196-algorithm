module.exports=function runReturned(files){
 const hm={exports:{}};new Function("module",files["hash_runtime.cjs"])(hm);
 const cm={exports:{}};new Function("module",files["check_source.cjs"])(cm);
 const runner=files["reproduce.mjs"];
 const imports=['import fs from "node:fs";','import path from "node:path";','import { fileURLToPath } from "node:url";','import { createRequire } from "node:module";'];
 let source=runner;
 for(const line of imports){if(source.split(line).length-1!==1)throw Error("Unexpected runner import");source=source.replace(line,"");}
 if(source.split("import.meta.url").length-1!==2)throw Error("Unexpected runner metadata");
 source=source.split("import.meta.url").join("__meta");
 const captures=[],fs={readFileSync(p,encoding){if(encoding!=="utf8")throw Error("Unexpected read mode");const name=p.split("/").pop();if(!(name in files))throw Error("Unbound input:"+name);return files[name];}};
 const path={dirname(){return"/returned";},join(a,b){return a+"/"+b;}};
 const createRequire=()=>name=>{if(name==="./hash_runtime.cjs")return hm.exports;if(name==="./check_source.cjs")return cm.exports;throw Error("Unbound module");};
 new Function("fs","path","fileURLToPath","createRequire","__meta","console",source)(fs,path,x=>x,createRequire,"/returned/reproduce.mjs",{log(s){captures.push(s);}});
 if(captures.length!==1)throw Error("Unexpected runner output");
 return{runner_pin:hm.exports.H(runner),result:JSON.parse(captures[0]),entrypoint:"whole returned reproduce.mjs; exact static import bindings only",native_processes:0,receiver_invocations:0,original_parser_invocations:0};
};

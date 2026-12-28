"use strict";
module.exports=function runReturned(files){
 const modules={};
 for(const name of ["hash_runtime.cjs","check_control.cjs","check_report.cjs"]){
  const m={exports:{}};new Function("module",files[name])(m);modules["./"+name]=m.exports;
 }
 const imports=['import fs from "node:fs";','import path from "node:path";','import { fileURLToPath } from "node:url";','import { createRequire } from "node:module";'];
 let source=files["reproduce.mjs"];
 for(const line of imports){if(source.split(line).length!==2)throw new Error("Unexpected static import");source=source.replace(line,"");}
 if(source.split("import.meta.url").length!==3)throw new Error("Unexpected module URL count");
 source=source.split("import.meta.url").join("__meta");
 const captures=[],fs={readFileSync(p,encoding){if(encoding!=="utf8")throw new Error("Unexpected encoding");const n=p.split("/").pop();if(!(n in files))throw new Error("Missing returned file "+n);return files[n];}};
 const path={dirname(){return"/returned";},join(a,b){return a+"/"+b;}};
 const createRequire=()=>name=>{if(!(name in modules))throw new Error("Undeclared require "+name);return modules[name];};
 new Function("fs","path","fileURLToPath","createRequire","__meta","console",source)(fs,path,x=>x,createRequire,"/returned/reproduce.mjs",{log(s){captures.push(s);}});
 if(captures.length!==1)throw new Error("Unexpected returned output count");
 return{runner_pin:modules["./hash_runtime.cjs"].H(files["reproduce.mjs"]),result:JSON.parse(captures[0]),entrypoint:"Complete returned MJS body with exact read-only static Node import adapters in V8",host_mjs_claimed:false,candidate_python_executions:0,native_processes:0,original_parser_invocations:0};
};

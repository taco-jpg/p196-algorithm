"use strict";
module.exports=function executeReturnedMjs(files){
 const required=[
  'import { readFileSync } from "node:fs";',
  'import { createRequire } from "node:module";',
  'import { fileURLToPath } from "node:url";',
  'import path from "node:path";'
 ];
 let body=files["reproduce.mjs"];
 for(const line of required){if(!body.includes(line+"\n"))throw new Error("Unexpected MJS import");body=body.replace(line+"\n","");}
 const occurrences=body.split("import.meta.url").length-1;
 if(occurrences!==2)throw new Error("Unexpected import-meta use");
 body=body.replaceAll("import.meta.url",JSON.stringify("file:///review/reproduce.mjs"));
 const capture=[],process={exitCode:0},path={dirname:x=>{if(x!=="/review/reproduce.mjs")throw new Error("Unexpected directory");return"/review";},join:(a,b)=>{if(a!=="/review")throw new Error("Unexpected root");return a+"/"+b;}};
 const readFileSync=(name,encoding)=>{if(encoding!=="utf8"||!name.startsWith("/review/"))throw new Error("Unexpected read");const key=name.slice(8);if(!(key in files))throw new Error("Missing returned file "+key);return files[key];};
 const createRequire=()=>name=>{if(name!=="./run_returned_runner.cjs")throw new Error("Unexpected module");const module={exports:{}};Function("module","exports",files["run_returned_runner.cjs"])(module,module.exports);return module.exports;};
 const fileURLToPath=url=>{if(url!=="file:///review/reproduce.mjs")throw new Error("Unexpected URL");return"/review/reproduce.mjs";};
 Function("readFileSync","createRequire","fileURLToPath","path","console","process",body)(readFileSync,createRequire,fileURLToPath,path,{log:x=>capture.push(x)},process);
 if(capture.length!==1||process.exitCode!==0)throw new Error("Returned MJS failure");
 return{result:JSON.parse(capture[0]),adapter:{static_import_bindings:4,import_meta_url_substitutions:2,filesystem:"Read-only in-memory map of wholly returned review files",node_processes:0,candidate_programs:0}};
};

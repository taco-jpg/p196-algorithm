"use strict";
function runReturnedSourceData(mjs,support,references,candidates){
 const modules={};for(const n of["hash_runtime.cjs","api_helpers.cjs","check_source_data.cjs"]){const m={exports:{}};new Function("module","exports",support[n])(m,m.exports);modules["./"+n]=m.exports;}
 const bytes=modules["./hash_runtime.cjs"].U;
 const fs={readFileSync:p=>{const n=String(p);let t;if(/^\/author\/[A-Za-z0-9_.-]+$/.test(n))t=support[n.slice(8)];else if(/^\/references\/r[0-9]+\.txt$/.test(n))t=references[n.slice(12,-4)];else if(n.startsWith("/candidate/")&&!n.includes(".."))t=candidates[n.slice(11)];else throw Error("Unlisted path "+n);if(typeof t!=="string")throw Error("Missing whole text "+n);return bytes.utf8encode(t);}};
 const path={dirname:p=>String(p).slice(0,String(p).lastIndexOf("/")),join:(...a)=>a.join("/").replace(/\/+/g,"/")};
 const fileURLToPath=u=>{if(u!=="file:///author/reproduce.mjs")throw Error("Unlisted URL");return "/author/reproduce.mjs";};
 const createRequire=()=>n=>{if(!(n in modules))throw Error("Unlisted module "+n);return modules[n];};
 let output="";const process={argv:["node","/author/reproduce.mjs","/references","/candidate"],stdout:{write:s=>{output+=s;}},exitCode:0};
 const code=mjs.replace(/^#![^\n]*\n/,"").replace(/^import .*;\n/gm,"").replaceAll("import.meta.url",JSON.stringify("file:///author/reproduce.mjs"));
 new Function("fs","path","fileURLToPath","createRequire","process",code)(fs,path,fileURLToPath,createRequire,process);
 return {result:JSON.parse(output),exit_code:process.exitCode,whole_returned_mjs_evaluated:true,original_calls:0,native_processes:0};
}
module.exports={runReturnedSourceData};

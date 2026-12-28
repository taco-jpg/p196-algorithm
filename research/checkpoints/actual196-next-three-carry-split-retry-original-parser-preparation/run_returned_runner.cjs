"use strict";
/* Evaluate the complete returned read-only MJS against supplied complete UTF8 texts.
 * Restricted file maps only: no disk, network, native process or original transcript.
 */
function runReturnedParserRebinding(mjs,files,referenceTexts){
 const modules={};
 for(const name of ["hash_runtime.cjs","check_rebinding.cjs"]){
  const m={exports:{}};new Function("module","exports",files[name])(m,m.exports);modules["./"+name]=m.exports;
 }
 const bytes=modules["./hash_runtime.cjs"].U;
 const fs={readFileSync:p=>{
  const name=String(p);let text;
  if(/^\/author\/[A-Za-z0-9_.-]+$/.test(name))text=files[name.slice(8)];
  else if(/^\/references\/[A-Za-z0-9_-]+\.txt$/.test(name))text=referenceTexts[name.slice(12,-4)];
  else throw Error("Unlisted read-only path "+name);
  if(typeof text!=="string")throw Error("Missing complete text "+name);
  return bytes.utf8encode(text);
 }};
 const path={dirname:p=>String(p).slice(0,String(p).lastIndexOf("/")),join:(...parts)=>parts.join("/").replace(/\/+/g,"/")};
 const fileURLToPath=value=>{if(value!=="file:///author/reproduce.mjs")throw Error("Unlisted file URL");return"/author/reproduce.mjs";};
 const createRequire=()=>name=>{if(!(name in modules))throw Error("Unlisted source import "+name);return modules[name];};
 let output="";const process={argv:["node","/author/reproduce.mjs","/references"],stdout:{write:s=>{output+=s;}},exitCode:0};
 const adapted=mjs.replace(/^#![^\n]*\n/,"").replace(/^import .*;\n/gm,"").replaceAll("import.meta.url",JSON.stringify("file:///author/reproduce.mjs"));
 new Function("fs","path","fileURLToPath","createRequire","process",adapted)(fs,path,fileURLToPath,createRequire,process);
 return {result:JSON.parse(output),exit_code:process.exitCode,whole_returned_mjs_evaluated:true,original_calls:0,synthetic_parser_calls:0,native_processes:0};
}
module.exports={runReturnedParserRebinding};

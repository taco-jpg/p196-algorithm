"use strict";
function runReturnedAuthor(mjs,files){
 const modules={};for(const n of ["hash_runtime.cjs","check_current.cjs"]){const m={exports:{}};new Function("module","exports",files[n])(m,m.exports);modules["./"+n]=m.exports;}
 const createRequire=()=>n=>{if(!(n in modules))throw Error("Unlisted import");return modules[n];};
 const URL=function(n,b){if(n!=="./INPUTS.json"||b!=="file:///author/reproduce.mjs")throw Error("Unlisted URL");this.name="INPUTS.json";};
 const fs={readFileSync:(p,e)=>{if(p?.name!=="INPUTS.json"||e!=="utf8")throw Error("Unlisted read");return files["INPUTS.json"];}};
 let output="";const process={stdout:{write:s=>{output+=s;}},exitCode:0};
 const source=mjs.replace(/^#![^\n]*\n/,"").replace(/^import .*;\n/gm,"").replaceAll("import.meta.url",JSON.stringify("file:///author/reproduce.mjs"));
 new Function("fs","createRequire","URL","process",source)(fs,createRequire,URL,process);
 return{result:JSON.parse(output),exit_code:process.exitCode,whole_returned_mjs_evaluated:true,native_invocations:0,actual_parser_invocations:0,original_requests:0};
}
module.exports={runReturnedAuthor};

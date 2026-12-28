"use strict";
function runReturnedSyntheticReproducer(mjs,files) {
 const modules={};for(const name of ["native_transcript_parser.cjs","synthetic_fixtures.cjs","check_synthetic.cjs","hash_runtime.cjs"]){const m={exports:{}};new Function("module","exports",files[name])(m,m.exports);modules["./"+name]=m.exports;}
 const base="file:///synthetic/reproduce.mjs";let stdout="";
 const fs={readFileSync:url=>{const name=new URL(String(url)).pathname.split("/").at(-1);if(typeof files[name]!=="string")throw Error("Missing returned parser file "+name);return new TextEncoder().encode(files[name]);}};
 const createRequire=()=>name=>{if(!(name in modules))throw Error("Unlisted require "+name);return modules[name];};
 const process={stdout:{write:s=>{stdout+=s;}},exitCode:0};
 const adapted=mjs.replace(/^#![^\n]*\n/,"").replace(/^import .*;\n/gm,"").replaceAll("import.meta.url",JSON.stringify(base));
 new Function("fs","createRequire","process","URL","TextDecoder",adapted)(fs,createRequire,process,URL,TextDecoder);
 return {result:JSON.parse(stdout),exitCode:process.exitCode,mjs_whole_body_evaluated:true,synthetic_only:true,actual_original_calls:0};
}
module.exports={runReturnedSyntheticReproducer};

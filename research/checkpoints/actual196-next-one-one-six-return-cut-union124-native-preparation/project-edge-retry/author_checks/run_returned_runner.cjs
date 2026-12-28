"use strict";
function runReturnedReproducer(mjs,manifestText,files,checkerText,hashText) {
 const moduleCache={};
 const evaluate=(name,text)=>{const m={exports:{}};new Function("module","exports",text)(m,m.exports);moduleCache[name]=m.exports;};
 evaluate("./check_source.cjs",checkerText);evaluate("./hash_runtime.cjs",hashText);
 const base="file:///checkout/research/checkpoints/actual196-next-one-one-six-return-cut-union124-native-preparation/project-edge-retry/author_checks/reproduce.mjs";
 let stdout="";const process={stdout:{write:s=>{stdout+=s;}},exitCode:0};
 const fs={readFileSync:url=>{const s=String(url);let text;if(s===new URL("./INPUTS.json",base).href)text=manifestText;else{const p=s.replace("file:///checkout/","");text=files[p];}if(typeof text!=="string")throw Error("Missing whole returned input "+s);return new TextEncoder().encode(text);}};
 const createRequire=()=>name=>{if(!(name in moduleCache))throw Error("Unlisted require "+name);return moduleCache[name];};
 const adapted=mjs.replace(/^#![^\n]*\n/,"").replace(/^import .*;\n/gm,"").replaceAll("import.meta.url",JSON.stringify(base));
 new Function("fs","createRequire","process","URL","TextDecoder",adapted)(fs,createRequire,process,URL,TextDecoder);
 return {result:JSON.parse(stdout),exitCode:process.exitCode,mjs_whole_body_evaluated:true,actual_filesystem_or_native_execution:false};
}
module.exports={runReturnedReproducer};

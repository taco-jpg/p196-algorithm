"use strict";
module.exports=function(files){
const M={exports:{}};new Function("module","exports",files["hash_runtime.cjs"])(M,M.exports);const {H}=M.exports;
const manifest=JSON.parse(files["INPUTS_MANIFEST.json"]),binding=[];
const eq=(a,b)=>a.bytes===b.bytes&&a.sha256===b.sha256&&a.git_blob===b.git_blob;
let input="";for(const p of manifest.parts){if(!eq(H(files[p.file]),p))throw Error("part pin "+p.file);input+=files[p.file];binding.push(p.file);}
if(!eq(H(input),manifest.assembled_input))throw Error("assembled input pin");
const C={exports:{}};new Function("module","exports",files["admit_current.cjs"])(C,C.exports);
const result=C.exports(JSON.parse(input),H);
if(JSON.stringify(result)!==JSON.stringify(JSON.parse(files["CHECK_RESULTS.json"])))throw Error("returned result differs");
return{...result,returned_parts:binding.length,assembled_input_verified:true,current_result_exact:true};
};

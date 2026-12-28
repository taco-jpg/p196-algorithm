"use strict";
module.exports=function run(files){
const modules={};
function requireLocal(name){
 const key=name.replace(/^\.\//,"");
 if(modules[key])return modules[key].exports;
 if(!Object.prototype.hasOwnProperty.call(files,key))throw Error("Missing complete returned module "+key);
 const m={exports:{}};modules[key]=m;new Function("module","exports","require",files[key])(m,m.exports,requireLocal);return m.exports;
}
const {H}=requireLocal("hash_runtime.cjs"),manifest=JSON.parse(files["INPUTS_MANIFEST.json"]);
const equal=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
let input="";
for(const p of manifest.parts){const raw=files[p.file];if(!equal(H(raw),{bytes:p.bytes,sha256:p.sha256,git_blob:p.git_blob}))throw Error("Segment pin "+p.file);const part=JSON.parse(raw);if(part.index!==p.index)throw Error("Segment order");input+=part.content;}
if(!equal(H(input),manifest.input_pin))throw Error("Complete input pin");
const result=requireLocal("check_current.cjs")(JSON.parse(input),H);
if(!equal(result,JSON.parse(files["CHECK_RESULTS.json"])))throw Error("Returned current result differs");
return result;
};

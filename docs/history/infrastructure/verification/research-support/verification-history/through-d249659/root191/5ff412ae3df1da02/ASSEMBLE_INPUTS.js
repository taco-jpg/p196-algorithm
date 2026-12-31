"use strict";
const canonical=v=>Array.isArray(v)?v.map(canonical):v&&typeof v==="object"?Object.fromEntries(Object.keys(v).sort().map(k=>[k,canonical(v[k])])):v;
const eq=(a,b)=>JSON.stringify(canonical(a))===JSON.stringify(canonical(b));
function fetch(pin){
 const body=byGit[pin.git_blob];
 if(typeof body!=="string")throw Error("Missing exact text "+pin.git_blob);
 if(!eq(H.pin(body),pin))throw Error("Whole text identity differs "+pin.git_blob);
 return {body,pin,physical:true,whole_readback:true};
}
if(index.schema!=="p196.consumer646137.complete-peer-input-index.v2")throw Error("Wrong input index");
const files={},successor={};
for(const r of index.files){
 if(typeof r.path!=="string"||Object.prototype.hasOwnProperty.call(files,r.path))throw Error("Duplicate input path");
 files[r.path]=fetch(r.pin);
}
for(const r of index.successor){
 if(typeof r.name!=="string"||Object.prototype.hasOwnProperty.call(successor,r.name))throw Error("Duplicate successor name");
 successor[r.name]=fetch(r.pin);
}
return {schema:index.input_schema,capsule:fetch(index.capsule),files,findings:fetch(index.findings),
 review_orchestration_diagnostics:index.review_orchestration_diagnostics,scope:index.scope,successor};

"use strict";
const U=require("./review_utils.cjs");
function assembleInput(M,read){
 const I={...M.scalar_fields},cache=new Map(),checks=[];
 for(const r of M.values){
  let p=cache.get(r.file);if(!p){const raw=read(r.file);if(typeof raw!=="string")throw Error("Missing whole input "+r.file);p={raw,pin:U.H(raw)};cache.set(r.file,p);}
  const pass=U.same(p.pin,{bytes:r.bytes,sha256:r.sha256,git_blob:r.git_blob});checks.push({name:r.group+"/"+r.key,pass});
  if(!pass)throw Error("Input pin "+r.group+"/"+r.key);
  if(!I[r.group])I[r.group]={};if(Object.prototype.hasOwnProperty.call(I[r.group],r.key))throw Error("Duplicate input key");
  I[r.group][r.key]=p.raw;
 }
 if(checks.length!==M.input_value_count||cache.size!==M.unique_file_count)throw Error("Input count mismatch");
 const old=new Set(JSON.parse(I.baseline.cache).entries.map(e=>e.original_commit+"\n"+e.original_path));
 I.new_origin_entries=JSON.parse(I.files["GIT_ORIGIN_CACHE_MANIFEST.json"]).entries.filter(e=>!old.has(e.original_commit+"\n"+e.original_path));
 return {input:I,checks};
}
module.exports={assembleInput};

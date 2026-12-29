"use strict";
function assemble(manifest,read,H){
 const out={},checks=[],eq=(a,b)=>a.bytes===b.bytes&&a.sha256===b.sha256&&a.git_blob===b.git_blob;
 for(const e of manifest.entries){
  let value="";
  for(const p of e.parts){const s=read(p.path);if(typeof s!=="string")throw new Error("Missing complete input "+p.path);const pass=eq(H(s),p);checks.push({label:"part "+p.path,pass});if(!pass)throw new Error("Input pin mismatch "+p.path);value+=s;}
  const pass=eq(H(value),e.value_pin);checks.push({label:"complete value "+e.id,pass});if(!pass)throw new Error("Complete value mismatch "+e.id);
  let target=out;for(const key of e.input_path.slice(0,-1))target=target[key]||(target[key]={});
  target[e.input_path[e.input_path.length-1]]=e.encoding==="json"?JSON.parse(value):value;
 }
 return {input:out,checks,checks_passed:checks.length,checks_failed:0};
}
module.exports={assemble};

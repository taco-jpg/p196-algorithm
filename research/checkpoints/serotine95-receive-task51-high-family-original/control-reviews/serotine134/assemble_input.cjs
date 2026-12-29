"use strict";
function assembleInput(manifest,readText,H){
 const checks=[],c=(id,pass)=>checks.push({id,pass:pass===true}),out={};
 c("assembly/value-count",manifest.entries.length===manifest.input_values);
 c("assembly/file-count",manifest.entries.reduce((n,e)=>n+e.parts.length,0)===manifest.input_files);
 c("assembly/ordinary-count",manifest.entries.filter(e=>e.ordinary_origin).length===manifest.whole_ordinary_references);
 for(const e of manifest.entries){
  let text="";
  for(const p of e.parts){const s=readText(p.path),h=H(s);c("assembly/part/"+p.path,h.bytes===p.bytes&&h.sha256===p.sha256&&h.git_blob===p.git_blob);text+=s;}
  const h=H(text);c("assembly/value/"+e.id,h.bytes===e.bytes&&h.sha256===e.sha256&&h.git_blob===e.git_blob);
  let target=out;for(const key of e.key_path.slice(0,-1)){if(!target[key])target[key]={};target=target[key];}
  target[e.key_path.at(-1)]=e.kind==="json"?JSON.parse(text):text;
 }
 if(checks.some(c=>!c.pass))throw Error("Complete input pin failure");
 return{input:out,checks};
}
module.exports={assembleInput};

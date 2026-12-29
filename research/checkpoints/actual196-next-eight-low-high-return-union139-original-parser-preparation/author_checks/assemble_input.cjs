"use strict";
function assemble(manifest,read,H){
 const out={cfg:manifest.cfg},checks=[];
 for(const e of manifest.entries){const body=read(e.path),pin=H(body),pass=pin.bytes===e.pin.bytes&&pin.sha256===e.pin.sha256&&pin.git_blob===e.pin.git_blob;checks.push({label:"complete ordinary input "+e.id,pass});if(!pass)throw new Error("Input pin mismatch "+e.id);let parent=out;for(const key of e.target.slice(0,-1))parent=parent[key]||(parent[key]={});parent[e.target.at(-1)]=e.representation==="reference"?{origin:e.origin,pin:e.pin,text:body}:e.representation==="json"?JSON.parse(body):body;}
 return {input:out,checks,checks_passed:checks.length,checks_failed:0};
}
module.exports={assemble};

"use strict";
const {H}=require("./hash_runtime.cjs");
function assemble(readText){
 const manifest=JSON.parse(readText("INPUTS_MANIFEST.json")),out={},checks=[],memo=new Map();
 const pin=t=>{if(!memo.has(t))memo.set(t,H(t));return memo.get(t);};
 const same=(a,b)=>a.bytes===b.bytes&&a.sha256===b.sha256&&a.git_blob===b.git_blob;
 let partCount=0;
 for(const e of manifest.entries){
  const pieces=e.parts.map(p=>{const text=readText(p.path),actual=pin(text);if(!same(actual,p))throw Error("Input part pin: "+p.path);checks.push({name:p.path,pass:true});partCount++;return text;});
  const text=pieces.join("");if(!same(pin(text),e.value_pin))throw Error("Complete input pin: "+e.id);checks.push({name:e.id,pass:true});
  const value=e.encoding==="json"?JSON.parse(text):text;
  let target=out;for(const k of e.input_path.slice(0,-1)){if(!Object.prototype.hasOwnProperty.call(target,k))target[k]={};target=target[k];}
  const key=e.input_path.at(-1);if(Object.prototype.hasOwnProperty.call(target,key))throw Error("Duplicate input path");target[key]=value;
 }
 if(manifest.entry_count!==manifest.entries.length||manifest.part_count!==partCount)throw Error("Input count");
 return {input:out,checks,entry_count:manifest.entry_count,part_count:partCount};
}
module.exports={assemble};

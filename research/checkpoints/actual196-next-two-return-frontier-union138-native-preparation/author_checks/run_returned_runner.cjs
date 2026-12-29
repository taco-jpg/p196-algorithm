"use strict";
module.exports=function runReturned(manifestText,scripts,readPart){
 const loadModule=code=>{const m={exports:{}};Function("module","exports",code)(m,m.exports);return m.exports;};
 const rawH=loadModule(scripts["hash_runtime.cjs"]).H,memo=new Map(),H=t=>{if(!memo.has(t))memo.set(t,rawH(t));return memo.get(t);};
 const eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b),manifest=JSON.parse(manifestText),segments=new Map(),artifactChecks=[];
 const C=(name,pass)=>{artifactChecks.push({name,pass:!!pass});if(!pass)throw Error(name);};
 for(const part of manifest.parts){
  const text=readPart(part.path);C("complete input part "+part.path,eq(H(text),{bytes:part.bytes,sha256:part.sha256,git_blob:part.git_blob}));
  const parsed=JSON.parse(text);C("part index "+part.path,parsed.index===part.index&&parsed.fragments.length===part.fragment_count);
  for(const [slot,f]of parsed.fragments.entries()){
   const a=manifest.body_assembly[f.body_key];if(!a)throw Error("Unlisted body");
   const link=a.fragments.find(x=>x.part===part.path&&x.slot===slot);if(!link||link.index!==f.index||f.total!==a.total_fragments)throw Error("Fragment binding");
   if(!segments.has(f.body_key))segments.set(f.body_key,[]);const list=segments.get(f.body_key);if(list[f.index]!==undefined)throw Error("Duplicate fragment");list[f.index]=f.text;
  }
 }
 const bodies=new Map();for(const [key,a]of Object.entries(manifest.body_assembly)){const list=segments.get(key);C("complete body fragments "+key,!!list&&list.length===a.total_fragments&&Array.from({length:a.total_fragments},(_,i)=>typeof list[i]==="string").every(Boolean));const text=list.join("");C("complete assembled body "+key,eq(H(text),{bytes:a.bytes,sha256:a.sha256,git_blob:a.git_blob}));bodies.set(key,text);}
 C("body count",bodies.size===manifest.unique_complete_body_count);C("reference count",manifest.references.length===manifest.reference_count);
 const result=loadModule(scripts["check_source.cjs"])(manifest,k=>bodies.get(k),H,loadModule(scripts["check_current_source.cjs"]),loadModule(scripts["check_binding.cjs"]),loadModule(scripts["json_delta.cjs"]));
 return{...result,returned_artifact_checks:artifactChecks.length,returned_artifact_failures:artifactChecks.filter(c=>!c.pass).length,artifact_checks:artifactChecks,whole_input_parts:manifest.parts.length,whole_ordinary_references:manifest.references.length,whole_unique_bodies:bodies.size,parser_invocations:0,native_processes:0};
};

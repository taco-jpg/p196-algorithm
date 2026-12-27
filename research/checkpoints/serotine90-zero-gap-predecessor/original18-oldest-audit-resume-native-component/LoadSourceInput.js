"use strict";
function loadOldestAuditResumeSourceInput(manifest,parts,U){
 function require(v,m){if(!v)throw Error(m);}
 function pin(r){return{bytes:r.bytes,sha256:r.sha256,git_blob:r.git_blob||r.computed_git_blob};}
 function same(a,b){return a.bytes===b.bytes&&a.sha256===b.sha256&&a.git_blob===b.git_blob;}
 require(manifest.schema==="p196-original18-oldest-audit-source-input-manifest-v1","manifest schema");
 require(Array.isArray(parts)&&parts.length===manifest.parts.length&&parts.length===7,"seven input parts");
 let whole="";
 for(let i=0;i<parts.length;i++){
  require(manifest.parts[i].index===i&&typeof parts[i]==="string","ordered UTF8 part");
  require(same(pin(U.rawIdentity(U.utf8Encode(parts[i],U.LIMITS.logical_record_bytes))),pin(manifest.parts[i].record)),"part identity "+i);
  whole+=parts[i];
 }
 require(same(pin(U.rawIdentity(U.utf8Encode(whole,U.LIMITS.logical_record_bytes))),pin(manifest.assembled_record)),"whole assembly identity");
 const input=JSON.parse(whole);
 require(input.schema==="p196-original18-oldest-audit-resume-complete-source-input-v1","input schema");
 return input;
}

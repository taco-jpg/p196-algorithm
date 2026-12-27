"use strict";
function loadOldestAuditOnlyPeerInput(manifest,parts,U) {
 const require=(ok,label)=>{if(!ok)throw Error(label);};
 const pin=r=>({bytes:r.bytes??r.size,sha256:r.sha256,computed_git_blob:r.computed_git_blob??r.git_blob});
 require(manifest.schema==="p196-oldest-audit-only-independent-input-manifest-v1","Input manifest schema");
 require(Array.isArray(parts)&&parts.length===9&&manifest.parts.length===9,"Nine complete parts");
 let whole="",offset=0;
 for(let i=0;i<parts.length;i++){
  const p=manifest.parts[i];require(p.index===i&&p.offset_bytes===offset&&typeof parts[i]==="string","Ordered original part "+i);
  const bytes=U.utf8Encode(parts[i],33554432);U.assertIdentity(U.rawIdentity(bytes),pin(p.record),"Part "+i);
  offset+=bytes.length;require(p.end_bytes===offset,"Exact part byte end "+i);whole+=parts[i];
 }
 U.assertIdentity(U.rawIdentity(U.utf8Encode(whole,33554432)),pin(manifest.assembled_record),"Complete independent input");
 const input=JSON.parse(whole);
 require(input.schema==="p196-oldest-original356-audit-only-independent-input-v1","Complete source-input schema");
 return input;
}

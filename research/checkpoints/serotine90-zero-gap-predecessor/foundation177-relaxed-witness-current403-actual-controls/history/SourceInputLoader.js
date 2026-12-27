"use strict";
function loadFoundation177OuterSourceInput(manifest,parts,U){
 const need=(v,m)=>{if(!v)throw Error("Foundation177 source recovery: "+m);};
 need(manifest.schema==="p196-foundation177-outer-source-input-manifest-v1","manifest schema");
 need(Array.isArray(parts)&&parts.length===manifest.parts.length,"complete part count");
 let whole="";
 for(let i=0;i<parts.length;i++){
  const w=parts[i],expected=manifest.parts[i];
  need(typeof w.body==="string"&&expected.index===i+1,"ordered complete body");
  U.assertIdentity(U.rawIdentity(U.utf8Encode(w.body,33554432)),expected.record,"source part"+(i+1));
  const p=JSON.parse(w.body);
  need(p.schema==="p196-foundation177-outer-source-input-part-v1"&&p.index===i+1&&p.total===parts.length,"part join");
  need(U.equalLosslessValues(p.whole,manifest.whole)&&typeof p.fragment==="string","whole source identity");
  whole+=p.fragment;
 }
 U.assertIdentity(U.rawIdentity(U.utf8Encode(whole,33554432)),manifest.whole,"whole source input");
 const value=JSON.parse(whole);
 need(value.schema==="p196-foundation177-relaxed-witness-outer-actual-source-input-v1","source-only input");
 return value;
}

"use strict";
function assembleActual408IndependentInput(manifest,parts,supplement,U){
 const need=(v,m)=>{if(!v)throw new Error("Actual408 input: "+m);};
 const same=(a,b)=>U.equalLosslessValues(a,b);
 const identity=s=>U.rawIdentity(U.utf8Encode(s,33554432));
 need(manifest.schema==="p196-actual408-independent-input-manifest-v1","schema");
 need(Array.isArray(parts)&&parts.length===8&&manifest.parts.length===8,"eight complete parts");
 const bodies=parts.map((p,i)=>{
  const body=typeof p==="string"?p:p.body;
  need(typeof body==="string","complete part "+(i+1));
  need(manifest.parts[i].ordinal===i+1,"part order");
  need(same(identity(body),manifest.parts[i].record),"part identity "+(i+1));
  return body;
 });
 const raw=bodies.join("");
 need(same(identity(raw),manifest.base_input_record),"complete base assembly");
 const supplementBody=typeof supplement==="string"?supplement:supplement.body;
 need(typeof supplementBody==="string"&&same(identity(supplementBody),manifest.supplement.record),"complete supplement");
 const s=JSON.parse(supplementBody);
 need(s.schema==="p196-actual408-runtime-custody-input-supplement-v1"&&same(s.base_input_record,manifest.base_input_record),"supplement authority");
 const value=JSON.parse(raw);
 need(!Object.prototype.hasOwnProperty.call(value,"runtime_authority"),"no overwritten runtime authority");
 value.runtime_authority=s.runtime_authority;
 const merged=JSON.stringify(value,null,2)+"\n",record=identity(merged);
 need(same(record,manifest.assembled_input_record),"complete final input");
 return {raw:merged,record,value};
}

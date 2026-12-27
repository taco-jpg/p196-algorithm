"use strict";
function loadFull34Failed366RecoveryInput(manifest, parts, U) {
  const need=(x,m)=>{if(!x)throw new Error(m);};
  const id=s=>U.rawIdentity(U.utf8Encode(s,U.LIMITS.logical_record_bytes));
  const eq=(a,b)=>["bytes","computed_git_blob","sha256"].every(k=>a[k]===b[k]);
  need(manifest.schema==="p196-full34-failed366-recovery-source-input-parts-v1" && Array.isArray(parts) && parts.length===manifest.parts.length,"Wrong complete input parts");
  let raw="",bytes=0;
  for(let i=0;i<parts.length;i++){
    const row=manifest.parts[i],body=parts[i];
    need(row.index===i && row.utf16_start===raw.length && row.utf8_start===bytes && typeof body==="string","Wrong ordered literal part");
    const record=id(body);need(eq(record,row.record),"Incomplete or altered source input part");
    raw+=body;bytes+=record.bytes;
  }
  need(eq(id(raw),manifest.logical_record),"Wrong complete source input identity");
  return JSON.parse(raw);
}

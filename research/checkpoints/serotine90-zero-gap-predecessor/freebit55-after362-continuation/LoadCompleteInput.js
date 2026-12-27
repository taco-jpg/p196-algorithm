function loadFreebit55ContinuationInput(manifest,parts,U) {
 if(manifest.schema!=="p196-freebit55-complete-source-input-parts-v1"||!Array.isArray(parts)||parts.length!==manifest.parts.length)throw Error("input parts schema/count");
 let body="",offset=0;
 for(let i=0;i<parts.length;i++){
  const d=manifest.parts[i],part=parts[i];
  if(d.index!==i||d.utf16_offset!==offset||typeof part!=="string"||part.length!==d.utf16_length)throw Error("part order/span");
  U.assertIdentity(U.rawIdentity(U.utf8Encode(part,U.LIMITS.logical_record_bytes)),d.record,"source input part"+i);
  body+=part;offset+=part.length;
 }
 U.assertIdentity(U.rawIdentity(U.utf8Encode(body,U.LIMITS.logical_record_bytes)),manifest.logical_input,"complete source input");
 return JSON.parse(body);
}

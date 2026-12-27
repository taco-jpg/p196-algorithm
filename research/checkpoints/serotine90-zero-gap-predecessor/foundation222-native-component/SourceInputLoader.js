function assembleFoundation222SourceInput(manifest,parts,U){
  if(manifest.schema!=="p196-foundation222-complete-source-input-manifest-v1"||!Array.isArray(parts)||parts.length!==manifest.parts.length)throw Error("Wrong Foundation222 source input parts");
  let body="";
  for(let i=0;i<parts.length;i++){
    const entry=manifest.parts[i],part=parts[i],raw=typeof part==="string"?part:part.body;
    if(entry.index!==i+1||typeof raw!=="string")throw Error("Missing ordered complete source-input part");
    U.assertIdentity(U.rawIdentity(U.utf8Encode(raw,33554432)),entry.record,"source input part "+(i+1));
    body+=raw;
  }
  U.assertIdentity(U.rawIdentity(U.utf8Encode(body,33554432)),manifest.assembled_identity,"whole source input");
  return {body,record:manifest.assembled_identity,value:JSON.parse(body)};
}
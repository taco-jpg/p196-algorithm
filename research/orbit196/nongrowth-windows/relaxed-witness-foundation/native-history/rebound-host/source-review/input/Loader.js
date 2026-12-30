function assembleFoundation177HostSourceInput(manifest,parts,U){
  if(!manifest||manifest.schema!=="p196-foundation177-current403-source-input-parts-v1"||
     !Array.isArray(parts)||parts.length!==14||manifest.parts.length!==14)throw Error("Wrong complete source input parts");
  let body="",position=0;
  for(let i=0;i<parts.length;i++){
    const row=manifest.parts[i],part=typeof parts[i]==="string"?parts[i]:parts[i].body;
    if(typeof part!=="string"||row.index!==i||row.char_start!==position||
       row.char_end-row.char_start!==part.length)throw Error("Source part order/boundary mismatch");
    U.assertIdentity(U.rawIdentity(U.utf8Encode(part,33554432)),row.record,"Exact complete source part");
    body+=part;position=row.char_end;
  }
  const record=U.rawIdentity(U.utf8Encode(body,33554432));
  U.assertIdentity(record,manifest.assembled_record,"Whole assembled complete source input");
  return {body,record,value:JSON.parse(body),qualification:"EXACT_ASSEMBLY_OF_ALL_WHOLE_READBACK_PARTS_NOT_WHOLE_BLOB_READBACK"};
}

function assembleRecovery385IndependentSourceInput(manifest,parts,U){
  if(manifest.schema!=="p196-currentgaps-recovery385-native-actual-independent-source-input-parts-v1"||manifest.part_count!==6||parts.length!==6)throw Error("Exact six-part source input required");
  let text="",offset=0;
  for(let i=0;i<6;i++){
    const row=manifest.parts[i],part=parts[i];
    if(row.index!==i||row.offset_characters!==offset||typeof part.body!=="string")throw Error("Ordered complete text part required");
    U.assertIdentity(U.rawIdentity(U.utf8Encode(part.body,U.LIMITS.logical_record_bytes)),row.record,"Source input part "+i);
    text+=part.body;offset+=part.body.length;
  }
  U.assertIdentity(U.rawIdentity(U.utf8Encode(text,U.LIMITS.logical_record_bytes)),manifest.assembled_record,"Whole source input assembly");
  return {record:manifest.assembled_record,value:JSON.parse(text),part_count:6,whole_blob_remote_readback_claimed:false};
}

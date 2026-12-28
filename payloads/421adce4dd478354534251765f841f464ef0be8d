function assembleA0IndependentActualInput(manifest,parts,U){
 if(manifest.schema!=="p196-a0-independent-actual-input-parts-v1"||manifest.state!=="ALL_PARTS_SAVED_AND_EXACT_READ_BACK"||!Array.isArray(parts)||parts.length!==manifest.parts.length||parts.length>64)throw Error("Input part manifest");
 let body="",byteOffset=0,charOffset=0;
 for(let k=0;k<parts.length;k++){
  const p=parts[k],m=manifest.parts[k];if(m.index!==k||m.char_offset!==charOffset||m.byte_offset!==byteOffset||typeof p.body!=="string"||p.body.length!==m.characters)throw Error("Part order/range "+k);
  const bytes=U.utf8Encode(p.body,524288),record=U.rawIdentity(bytes);U.assertIdentity(record,m.record,"Exact saved input part "+k);
  if(p.record)U.assertIdentity(record,p.record,"Supplied input part "+k);
  body+=p.body;byteOffset+=bytes.length;charOffset+=p.body.length;
 }
 if(byteOffset!==manifest.whole_record.bytes||charOffset!==manifest.whole_characters)throw Error("Complete input range");
 const record=U.rawIdentity(U.utf8Encode(body,33554432));U.assertIdentity(record,manifest.whole_record,"Complete actual input bytes");
 const value=JSON.parse(body);if(value.schema!=="p196-a0-consumer25-independent-actual-input-v1")throw Error("Actual input schema");
 return {body,record,value};
}

function assembleFoundation222OuterSourceInput(manifest,parts,U){
 const req=(v,m)=>{if(!v)throw Error("Foundation222 source assembly: "+m);};
 req(manifest&&manifest.schema==="p196-foundation222-outer-source-input-parts-v1"&&manifest.status==="COMPLETE_EXACT_ORDERED_PARTS","manifest");
 req(Array.isArray(parts)&&parts.length===manifest.part_count&&manifest.parts.length===parts.length,"complete part set");
 let body="",offset=0;
 for(let i=0;i<parts.length;i++){
  const expected=manifest.parts[i],part=parts[i];
  req(expected.index===i&&expected.utf16_start===offset&&part&&typeof part.body==="string"&&part.body.length===expected.utf16_length,"ordered exact text span "+i);
  const record=U.rawIdentity(U.utf8Encode(part.body,1048576));
  U.assertIdentity(record,expected.record,"source part "+i);
  if(part.record)U.assertIdentity(record,part.record,"supplied source part "+i);
  body+=part.body;offset+=part.body.length;
 }
 req(offset===manifest.utf16_length,"whole text extent");
 const record=U.rawIdentity(U.utf8Encode(body,33554432));
 U.assertIdentity(record,manifest.whole,"complete source input");
 const value=JSON.parse(body);
 req(value.schema==="p196-foundation222-outer-controls-source-input-v1","source input schema");
 return {body,record,value,part_count:parts.length,source_only:true,actual_invocations:0};
}

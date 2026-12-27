function loadFreebit55FixedCohortSourceInput(manifest,parts,U) {
 "use strict";
 if(manifest.schema!=="p196-freebit55-complete-source-input-parts-v1"||!Array.isArray(parts)||parts.length!==manifest.parts.length)throw Error("Wrong complete source input");
 let raw="",position=0;
 for(let i=0;i<parts.length;i++){
  const row=manifest.parts[i],body=parts[i];
  if(row.index!==i||row.start_utf16!==position||typeof body!=="string"||body.length!==row.length_utf16)throw Error("Missing or reordered exact part "+i);
  U.assertIdentity(U.rawIdentity(U.utf8Encode(body,33554432)),row.record,"complete source input part "+i);
  raw+=body;position+=body.length;
 }
 U.assertIdentity(U.rawIdentity(U.utf8Encode(raw,33554432)),manifest.logical_input,"complete logical source input");
 if(position!==manifest.logical_utf16_length)throw Error("Wrong logical length");
 return JSON.parse(raw);
}

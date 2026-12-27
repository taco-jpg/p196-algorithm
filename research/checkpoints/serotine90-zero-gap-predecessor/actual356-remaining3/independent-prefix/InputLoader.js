function loadActual356IndependentInput(manifest, partBodies, U) {
"use strict";
if(manifest.schema!=="p196-actual356-independent-complete-input-parts-v1"||manifest.part_count!==14||!Array.isArray(partBodies)||partBodies.length!==manifest.parts.length)throw Error("Exact independent input part set required");
let byteOffset=0,charOffset=0;const bodies=[];
for(let i=0;i<manifest.parts.length;i++){
 const row=manifest.parts[i],body=partBodies[i];
 if(row.number!==i+1||typeof body!=="string"||row.byte_start!==byteOffset||row.char_start!==charOffset)throw Error("Part order or start differs");
 const bytes=U.utf8Encode(body,1048576);U.assertIdentity(U.rawIdentity(bytes),row.record,"Independent input part"+row.number);
 byteOffset+=bytes.length;charOffset+=body.length;
 if(row.byte_end!==byteOffset||row.char_end!==charOffset)throw Error("Part end differs");bodies.push(body);
}
const body=bodies.join("");
if(charOffset!==manifest.total_utf16_units)throw Error("Whole text unit count differs");
U.assertIdentity(U.rawIdentity(U.utf8Encode(body,33554432)),manifest.assembled_record,"Complete independent input");
return JSON.parse(body);
}

function loadRestoredFull34RecoverySourceInput(manifest,parts,U){
"use strict";
if(manifest.schema!=="p196-full34-recovery-restored-source-input-parts-v1"||!Array.isArray(parts)||parts.length!==manifest.parts.length)throw Error("Wrong complete source input parts");
const bodies=parts.map((body,i)=>{if(typeof body!=="string"||manifest.parts[i].index!==i)throw Error("Wrong ordered source input part");U.assertIdentity(U.rawIdentity(U.utf8Encode(body,U.LIMITS.logical_record_bytes)),manifest.parts[i].record);return body;});
const whole=bodies.join("");
U.assertIdentity(U.rawIdentity(U.utf8Encode(whole,U.LIMITS.logical_record_bytes)),manifest.assembled_record);
return JSON.parse(whole);
}

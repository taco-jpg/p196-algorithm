function loadRecovery385OuterPeerInput(manifest, parts, U) {
"use strict";
const fail=m=>{throw Error(m);};
const equal=(a,b)=>U.equalLosslessValues(a,b);
const ident=s=>U.rawIdentity(U.utf8Encode(s,33554432));
if(manifest.schema!=="p196-strip-recovery385-outer-actual-independent-input-manifest-v1")fail("Wrong manifest schema");
if(parts.length!==manifest.parts.length)fail("Incomplete source parts");
let text="",offset=0;
for(let i=0;i<manifest.parts.length;i++){
 const row=manifest.parts[i],body=parts[i];
 if(typeof body!=="string"||!equal(ident(body),row.record))fail("Source part byte authentication "+(i+1));
 const p=JSON.parse(body);
 if(p.schema!=="p196-strip-complete-source-input-part-v1"||p.part!==i+1||p.parts!==parts.length)fail("Source part order");
 if(!equal(p.whole_record,manifest.whole_input_record)||p.offset_utf16!==offset||p.offset_utf16!==row.offset_utf16||p.text.length!==row.text_utf16_length)fail("Source part continuity");
 text+=p.text;offset+=p.text.length;
}
if(!equal(ident(text),manifest.whole_input_record))fail("Complete input identity");
return JSON.parse(text);
}

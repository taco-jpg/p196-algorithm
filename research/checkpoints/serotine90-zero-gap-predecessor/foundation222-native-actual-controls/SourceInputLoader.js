"use strict";
function assembleFoundation222ActualSourceInput(manifest,parts,U){
 if(manifest.schema!=="p196-foundation222-native-actual-source-input-manifest-v1"||!Array.isArray(parts)||parts.length!==manifest.parts.length)throw Error("Wrong complete source manifest or part count");
 let body="";
 for(let i=0;i<parts.length;i++){
  const raw=typeof parts[i]==="string"?parts[i]:parts[i].body;
  if(typeof raw!=="string")throw Error("Missing complete source part");
  U.assertIdentity(U.rawIdentity(U.utf8Encode(raw,33554432)),manifest.parts[i].record,"Source part "+(i+1));
  const p=JSON.parse(raw);
  if(p.schema!=="p196-foundation222-native-actual-source-input-part-v1"||p.index!==i+1||p.total!==parts.length||p.encoding!=="EXACT_UNICODE_TEXT_CONCATENATION"||typeof p.chunk!=="string")throw Error("Wrong ordered part");
  U.assertIdentity(p.whole,manifest.whole,"Source part whole subject");
  body+=p.chunk;
 }
 const record=U.rawIdentity(U.utf8Encode(body,33554432));U.assertIdentity(record,manifest.whole,"Complete recovered source input");
 return{body,record,value:JSON.parse(body)};
}

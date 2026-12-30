function assembleFoundation222HostSourceInput(manifest,parts,U){
 if(manifest.schema!=="p196-foundation222-reusable177-source-input-manifest-v1"||parts.length!==manifest.parts.length)throw Error("Wrong complete source manifest");
 let raw="";
 for(let i=0;i<parts.length;i++){
  const body=typeof parts[i]==="string"?parts[i]:parts[i].body;
  U.assertIdentity(U.rawIdentity(U.utf8Encode(body,33554432)),manifest.parts[i].record,"Exact source part "+(i+1));
  const value=JSON.parse(body);
  if(value.schema!=="p196-foundation222-reusable177-source-input-part-v1"||value.index!==i+1||manifest.parts[i].index!==i+1||value.total!==parts.length||value.encoding!=="EXACT_UNICODE_TEXT_CONCATENATION"||!U.equalLosslessValues(value.whole,manifest.whole))throw Error("Wrong source part order or identity");
  raw+=value.chunk;
 }
 const record=U.rawIdentity(U.utf8Encode(raw,33554432));
 U.assertIdentity(record,manifest.whole,"Complete source input");
 const value=JSON.parse(raw);
 if(value.schema!=="p196-foundation222-reusable177-complete-source-input-v1")throw Error("Wrong source input schema");
 return {raw,record,value};
}

function assembleFoundation222HostIndependentSourceInput(manifest,parts,supplement,U) {
 if(manifest.schema!=="p196-foundation222-host-independent-input-manifest-v1")throw Error("Wrong independent manifest");
 U.assertIdentity(U.rawIdentity(U.utf8Encode(JSON.stringify(manifest.source_manifest,null,2)+"\n",33554432)),manifest.source_manifest_record,"Literal source manifest");
 const original=assembleFoundation222HostSourceInput(manifest.source_manifest,parts,U);
 const rawSupplement=typeof supplement==="string"?supplement:supplement.body;
 U.assertIdentity(U.rawIdentity(U.utf8Encode(rawSupplement,33554432)),manifest.supplement,"Whole independent supplement");
 const value={schema:"p196-foundation222-host-independent-complete-source-input-v1",source_input:{body:original.raw,record:original.record},evidence:JSON.parse(rawSupplement)};
 const raw=JSON.stringify(value,null,2)+"\n",record=U.rawIdentity(U.utf8Encode(raw,33554432));
 U.assertIdentity(record,manifest.whole,"Complete independent input");
 return {raw,record,value};
}

function loadFoundation222IntegrationInput(manifest,sourceParts,support,U){
  if(manifest.schema!=="p196-foundation222-independent-complete-input-manifest-v1"||!Array.isArray(sourceParts)||sourceParts.length!==manifest.source_parts.length)throw Error("Wrong complete source parts");
  let source="";
  for(let i=0;i<sourceParts.length;i++){const raw=typeof sourceParts[i]==="string"?sourceParts[i]:sourceParts[i].body;const part=manifest.source_parts[i];if(part.index!==i+1||typeof raw!=="string")throw Error("Missing ordered source part");U.assertIdentity(U.rawIdentity(U.utf8Encode(raw,33554432)),part.record,"source part "+(i+1));source+=raw;}
  U.assertIdentity(U.rawIdentity(U.utf8Encode(source,33554432)),manifest.author_source_input_record,"complete author source input");
  const supportBody=typeof support==="string"?support:support.body;
  U.assertIdentity(U.rawIdentity(U.utf8Encode(supportBody,33554432)),manifest.support_record,"complete reviewer supplement");
  const value={schema:"p196-foundation222-independent-complete-integration-input-v1",source_input:{body:source,record:manifest.author_source_input_record},review_support:{body:supportBody,record:manifest.support_record}};
  const body=JSON.stringify(value,null,2)+"\n";
  U.assertIdentity(U.rawIdentity(U.utf8Encode(body,33554432)),manifest.logical_input_record,"complete independent input");
  return{value,body,record:manifest.logical_input_record};
}

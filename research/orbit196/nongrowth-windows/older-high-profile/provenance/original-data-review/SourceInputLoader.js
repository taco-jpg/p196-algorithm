function assembleOlderHighIndependentSourceInput(manifestWrapper,parts,supplement,U){
 const auth=(w,r,label)=>{if(!w||typeof w.body!=="string")throw Error(label+" missing body");U.assertIdentity(U.rawIdentity(U.utf8Encode(w.body,33554432)),w.record,label);if(r)U.assertIdentity(w.record,r,label);};
 auth(manifestWrapper,null,"independent manifest");const m=JSON.parse(manifestWrapper.body);
 if(m.schema!=="p196-older-high-data-independent-input-manifest-v1")throw Error("Wrong source manifest");
 auth(m.author_manifest,null,"author parts manifest");const p=JSON.parse(m.author_manifest.body);
 if(!Array.isArray(parts)||parts.length!==p.part_count)throw Error("Incomplete source parts");
 const pieces=parts.map((body,i)=>{if(typeof body!=="string"||p.parts[i].index!==i)throw Error("Source part order");U.assertIdentity(U.rawIdentity(U.utf8Encode(body,1048576)),p.parts[i].record,"source part");return body;});
 const joined=pieces.join("");U.assertIdentity(U.rawIdentity(U.utf8Encode(joined,33554432)),p.assembled_record,"whole original author source input");
 auth(supplement,m.supplement,"peer source supplement");
 const value={schema:"p196-older-high-data-independent-source-input-v1",author_input:{body:joined,record:p.assembled_record},supplement};
 const body=JSON.stringify(value,null,2)+"\n",record=U.rawIdentity(U.utf8Encode(body,33554432));U.assertIdentity(record,m.assembled_input,"whole independent input");
 return{value,record,assembly_only:true};
}

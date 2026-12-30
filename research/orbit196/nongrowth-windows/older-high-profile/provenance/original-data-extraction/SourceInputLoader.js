function assembleOlderHighDataSourceInput(manifest,parts,U){
 if(manifest.schema!=="p196-older-high-data-source-input-manifest-v1"||parts.length!==manifest.part_count)throw Error("Bad complete source input manifest");
 const text=[];
 for(let i=0;i<parts.length;i++){if(manifest.parts[i].index!==i||typeof parts[i]!=="string")throw Error("Wrong source part order");U.assertIdentity(U.rawIdentity(U.utf8Encode(parts[i],1048576)),manifest.parts[i].record,"source part "+i);text.push(parts[i]);}
 const body=text.join("");U.assertIdentity(U.rawIdentity(U.utf8Encode(body,33554432)),manifest.assembled_record,"whole source input");
 return {body,record:manifest.assembled_record,value:JSON.parse(body)};
}

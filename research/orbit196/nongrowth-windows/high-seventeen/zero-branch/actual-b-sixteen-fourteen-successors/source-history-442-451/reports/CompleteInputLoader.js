function assembleActualQ14ThreeSuccessorsInput436(manifest,parts,U){
 const git=r=>r.computed_git_blob||r.git_blob;
 const same=(a,b)=>a.bytes===b.bytes&&git(a)===git(b)&&a.sha256===b.sha256;
 if(manifest.schema!=="p196-stripstates436-actual-q14-three-successors-input-manifest-v1")throw Error("Manifest schema");
 if(!Array.isArray(parts)||parts.length!==manifest.parts.length||parts.length<1||parts.length>32)throw Error("Part count");
 let offset=0,body="";const observations=[];
 for(let k=0;k<parts.length;k++){
  const row=manifest.parts[k],part=parts[k],text=typeof part==="string"?part:part.body;
  if(typeof text!=="string"||row.ordinal!==k+1||row.offset_utf16!==offset||row.length_utf16!==text.length)throw Error("Part order or offset "+(k+1));
  const record=U.rawIdentity(U.utf8Encode(text,2097152));
  if(!same(record,row.record))throw Error("Whole part identity "+(k+1));
  observations.push({ordinal:k+1,offset_utf16:offset,record});body+=text;offset+=text.length;
 }
 if(offset!==manifest.whole_utf16_length)throw Error("Whole character length");
 const record=U.rawIdentity(U.utf8Encode(body,33554432));
 if(!same(record,manifest.whole_record))throw Error("Whole input identity");
 return {body,record,value:JSON.parse(body),observations};
}
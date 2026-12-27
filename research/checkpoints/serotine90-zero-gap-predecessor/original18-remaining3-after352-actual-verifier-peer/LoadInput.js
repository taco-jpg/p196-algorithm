function loadRemainingThreeActualPeerInput(manifest,parts,U){
 const need=(ok,message)=>{if(!ok)throw Error(message);};
 const match=(text,p,label)=>{const a=U.rawIdentity(U.utf8Encode(text,U.LIMITS.logical_record_bytes));need(a.bytes===p.bytes&&a.sha256===p.sha256&&a.computed_git_blob===(p.git_blob||p.computed_git_blob),label+" identity mismatch");return a.bytes;};
 need(manifest.schema==="p196-remaining3-actual-verifier-peer-input-manifest-v1","Wrong peer input manifest");
 need(manifest.parts.length===5&&parts.length===5&&manifest.assembled_record.bytes<=U.LIMITS.logical_record_bytes,"Wrong peer input part bounds");
 let offset=0;
 for(let i=0;i<parts.length;i++){
  const row=manifest.parts[i];need(row.number===i+1&&row.offset===offset&&row.record.bytes<=1048576,"Noncontiguous peer source input");
  offset+=match(parts[i],row.record,"Peer part "+(i+1));
 }
 const raw=parts.join("");need(offset===manifest.assembled_record.bytes,"Incomplete peer input");
 match(raw,manifest.assembled_record,"Whole peer source input");
 const input=JSON.parse(raw);
 need(input.schema==="p196-remaining3-actual-verifier-independent-source-input-v1","Wrong source input schema");
 match(input.utility.body,manifest.byte_utility,"Peer byte utility");
 return input;
}

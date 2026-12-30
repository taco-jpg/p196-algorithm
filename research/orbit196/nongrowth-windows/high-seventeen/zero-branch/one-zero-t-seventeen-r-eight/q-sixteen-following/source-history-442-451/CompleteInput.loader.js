function assembleQ16FollowingSourceInput436(manifestWrapper,orderedParts,U){
 const id=s=>U.rawIdentity(U.utf8Encode(s,33554432));
 const same=(a,b)=>a.bytes===b.bytes&&a.computed_git_blob===b.computed_git_blob&&a.sha256===b.sha256;
 if(!same(id(manifestWrapper.body),manifestWrapper.record))throw Error("manifest whole identity");
 const M=JSON.parse(manifestWrapper.body);
 if(M.schema!=="p196-436-q16-following-source-input-recovery-v1"||M.storage!=="ASSEMBLY_ONLY")throw Error("manifest schema");
 if(orderedParts.length!==M.parts.length)throw Error("part count");
 let body="",bytes=0;
 for(let i=0;i<M.parts.length;i++){
  const row=M.parts[i],w=orderedParts[i];
  if(row.ordinal!==i+1||row.utf16_offset!==body.length||row.byte_offset!==bytes||w.body.length!==row.utf16_length)throw Error("part position");
  if(!same(id(w.body),w.record)||!same(w.record,row.record))throw Error("part whole identity");
  body+=w.body;bytes+=w.record.bytes;
 }
 const record=id(body);
 if(!same(record,M.complete_input)||bytes!==record.bytes)throw Error("complete input identity");
 const value=JSON.parse(body);
 if(value.whole_body_count!==M.whole_body_count||Object.keys(value.pool).length!==M.whole_body_count)throw Error("source body count");
 return{body,record,value,parts:orderedParts.length,qualification:"Exact DATA reassembly only; no source checker, Lean/native, finite search, actual or provider operation is invoked."};
}

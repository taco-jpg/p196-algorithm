return function(manifestWrapper,orderedParts,U) {
 const m=JSON.parse(manifestWrapper.body);let body="",offset=0;
 if(orderedParts.length!==m.parts.length)throw Error("part count");
 for(let i=0;i<orderedParts.length;i++){
  const p=orderedParts[i],s=m.parts[i],r=U.rawIdentity(U.utf8Encode(p.body,33554432));
  if(s.index!==i||s.offset!==offset||r.bytes!==s.record.bytes||r.sha256!==s.record.sha256||r.computed_git_blob!==s.record.computed_git_blob)throw Error("part identity/order");
  body+=p.body;offset+=r.bytes;
 }
 const record=U.rawIdentity(U.utf8Encode(body,33554432));
 if(record.bytes!==m.whole.bytes||record.sha256!==m.whole.sha256||record.computed_git_blob!==m.whole.computed_git_blob)throw Error("whole identity");
 return{body,record,value:JSON.parse(body)};
};
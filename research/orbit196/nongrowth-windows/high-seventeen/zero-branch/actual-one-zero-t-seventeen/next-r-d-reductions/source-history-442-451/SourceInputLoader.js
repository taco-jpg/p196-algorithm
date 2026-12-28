function assembleActualRX9EAFSourceInput437(manifestWrapper,parts,U){
 const identity=s=>U.rawIdentity(U.utf8Encode(s,33554432));
 const same=(a,b)=>a&&b&&a.bytes===b.bytes&&a.computed_git_blob===b.computed_git_blob&&a.sha256===b.sha256;
 if(typeof manifestWrapper?.body!=="string"||!same(identity(manifestWrapper.body),manifestWrapper.record))throw Error("manifest identity");
 const m=JSON.parse(manifestWrapper.body);
 if(m.schema!=="p196-actual13-rx9-eaf-source-input-manifest-437-v1"||m.parts.length!==16||m.complete_input.computed_git_blob!=="ec886f21cc68496d159e2b86351f2e5e185d0474")throw Error("manifest contract");
 if(!Array.isArray(parts)||parts.length!==m.parts.length)throw Error("ordered part count");
 let body="";
 for(let i=0;i<parts.length;i++){
  const w=parts[i],expected=m.parts[i];
  if(typeof w?.body!=="string")throw Error("part body "+i);
  const actual=identity(w.body);
  if(actual.bytes>786432||!same(actual,w.record)||!same(actual,expected.record)||expected.order!==i+1)throw Error("part identity "+i);
  body+=w.body;
 }
 const record=identity(body);
 if(!same(record,m.complete_input))throw Error("whole input identity");
 const value=JSON.parse(body);
 if(value.schema!=="p196-actual13-rx9-eaf-complete-source-input-437-v1"||Object.keys(value.pool).length!==197)throw Error("whole input schema");
 return {body,record,value};
}

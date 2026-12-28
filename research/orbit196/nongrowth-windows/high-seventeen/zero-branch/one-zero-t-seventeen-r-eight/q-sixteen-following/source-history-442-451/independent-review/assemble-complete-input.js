function assembleQ16FollowingPeer437(recoveryWrapper,templateWrapper,parts,U){
 const id=s=>U.rawIdentity(U.utf8Encode(s,8388608));
 const same=(a,b)=>a.bytes===b.bytes&&a.computed_git_blob===b.computed_git_blob&&a.sha256===b.sha256;
 const require=(p,m)=>{if(!p)throw Error(m);};
 require(same(id(recoveryWrapper.body),recoveryWrapper.record),"Recovery wrapper identity");
 const R=JSON.parse(recoveryWrapper.body);
 require(same(id(templateWrapper.body),templateWrapper.record)&&same(templateWrapper.record,R.template),"Template whole identity");
 const I=JSON.parse(templateWrapper.body);
 require(I.author_input.body===null,"Template author body must be NULL");
 require(same(id(I.external.manifest.body),I.external.manifest.record),"Author manifest identity");
 const M=JSON.parse(I.external.manifest.body);
 require(parts.length===8&&M.parts.length===8&&R.parts.length===8,"Exactly eight original text parts");
 let raw="",bytes=0;
 for(let k=0;k<8;k++){
  const w=parts[k],e=M.parts[k];
  require(e.ordinal===k+1&&R.parts[k].ordinal===k+1,"Ordered part");
  require(same(id(w.body),w.record)&&same(w.record,e.record)&&same(w.record,R.parts[k].record),"Part identity");
  require(raw.length===e.utf16_offset&&bytes===e.byte_offset&&w.body.length===e.utf16_length,"Exact whole part offsets");
  raw+=w.body;bytes+=w.record.bytes;
 }
 require(same(id(raw),M.complete_input)&&same(M.complete_input,I.author_input.record)&&same(M.complete_input,R.author_input),"Whole author assembly");
 I.author_input.body=raw;
 const complete=JSON.stringify(I,null,2)+"\n",record=id(complete);
 require(same(record,R.complete_input),"Whole independent input assembly");
 return{body:complete,record,value:I};
}

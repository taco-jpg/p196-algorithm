function assembleActualD1FollowingPeer437(recoveryWrapper,templateWrapper,orderedParts,U){
 const identity=s=>U.rawIdentity(U.utf8Encode(s,33554432));
 const equal=(a,b)=>a&&b&&a.bytes===b.bytes&&a.computed_git_blob===b.computed_git_blob&&a.sha256===b.sha256;
 const require=(ok,message)=>{if(!ok)throw Error(message);};
 require(recoveryWrapper&&typeof recoveryWrapper.body==="string"&&equal(identity(recoveryWrapper.body),recoveryWrapper.record),"recovery wrapper");
 const R=JSON.parse(recoveryWrapper.body);
 require(R.schema==="p196-independent437-actual13-d1-following-recovery-v1","recovery schema");
 require(R.complete_input.computed_git_blob==="89184b5b3a0a28d45ba476dfdae5a95b8e3f8f4e","selected complete independent input");
 require(templateWrapper&&typeof templateWrapper.body==="string"&&equal(identity(templateWrapper.body),templateWrapper.record)&&equal(templateWrapper.record,R.template),"template identity");
 require(templateWrapper.record.computed_git_blob==="8dd391f7c1302f8482e27eea926b8089d2db5c5c","selected template");
 const value=JSON.parse(templateWrapper.body),mw=value.supplemental.manifest;
 require(equal(identity(mw.body),mw.record)&&mw.record.computed_git_blob==="22845010f83d489c99f0f35237555219e4ad1aaf","original manifest");
 const M=JSON.parse(mw.body);
 require(Array.isArray(orderedParts)&&orderedParts.length===7&&M.parts.length===7,"seven original parts");
 let body="",chars=0,bytes=0;
 for(let k=0;k<7;k++){
  const W=orderedParts[k],P=M.parts[k];require(W&&typeof W.body==="string","part body");
  const record=identity(W.body);
  require(equal(record,W.record)&&equal(record,P.record),"part identity "+k);
  require(P.ordinal===k+1&&P.character_offset===chars&&P.byte_offset===bytes&&P.characters===W.body.length,"part offsets "+k);
  require(!(/[\uD800-\uDBFF]$/.test(W.body)||/^[\uDC00-\uDFFF]/.test(W.body)),"UTF8 split boundary");
  body+=W.body;chars+=W.body.length;bytes+=record.bytes;
 }
 const authorRecord=identity(body);
 require(equal(authorRecord,M.complete_input)&&equal(authorRecord,value.author_input_record)&&equal(authorRecord,R.author_input),"original whole input");
 require(chars===M.characters&&bytes===authorRecord.bytes,"original lengths");
 require(value.author_input===null,"empty template slot");
 value.author_input=JSON.parse(body);
 require(Object.keys(value.author_input.pool).length===64,"complete 64-body author pool");
 const completeBody=JSON.stringify(value,null,2)+"\n",record=identity(completeBody);
 require(equal(record,R.complete_input),"independent complete input identity");
 return{status:"PASS_DATA_ONLY_INDEPENDENT_SOURCE_INPUT_ASSEMBLY",body:completeBody,value,record,original_parts:7,source_comparison_invocations:0,native_invocations:0};
}

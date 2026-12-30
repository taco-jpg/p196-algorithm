function assembleActualD1FollowingSourceInput433(manifestWrapper,orderedParts,U){
 const rid=s=>U.rawIdentity(U.utf8Encode(s,33554432));
 const same=(a,b)=>a.bytes===b.bytes&&a.computed_git_blob===b.computed_git_blob&&a.sha256===b.sha256;
 function req(ok,m){if(!ok)throw Error(m);}
 req(manifestWrapper&&typeof manifestWrapper.body==="string","manifest body required");
 req(same(rid(manifestWrapper.body),manifestWrapper.record),"manifest whole identity");
 const m=JSON.parse(manifestWrapper.body);
 req(m.schema==="p196-actual13-d1-following-source-input-transport-v1","manifest schema");
 req(m.complete_input.computed_git_blob==="c99fc45077816ab87a238283eb602f0c968e5cb7","selected whole input");
 req(m.selected.source.computed_git_blob==="9ba865fca86a9d633ceef92081834a5e289f704a","selected source");
 req(m.selected.audit.computed_git_blob==="7e5466b1b58aa9982482dbb377ad27f98aac6e7c","selected audit");
 req(Array.isArray(orderedParts)&&orderedParts.length===m.part_count&&m.parts.length===m.part_count,"part count");
 let out="",byteOffset=0,charOffset=0;
 for(let k=0;k<m.parts.length;k++){
  const p=m.parts[k],w=orderedParts[k];req(p.ordinal===k+1,"ordinal");
  req(w&&typeof w.body==="string","part body");
  const r=rid(w.body);req(same(r,w.record)&&same(r,p.record),"part identity");
  req(p.character_offset===charOffset&&p.byte_offset===byteOffset&&p.characters===w.body.length,"part offsets");
  req(w.body.length===0||!(/[\uD800-\uDBFF]$/.test(w.body)||/^[\uDC00-\uDFFF]/.test(w.body)),"UTF8 safe boundary");
  out+=w.body;charOffset+=w.body.length;byteOffset+=r.bytes;
 }
 const full=rid(out);req(same(full,m.complete_input),"full identity");
 req(out.length===m.characters&&byteOffset===full.bytes,"full lengths");
 const value=JSON.parse(out);
 req(value.schema==="p196-actual13-d1-following-guard20-complete-source-input-v1","input schema");
 req(Object.keys(value.pool).length===m.whole_body_count,"whole-body count");
 return {status:"PASS_DATA_ONLY_COMPLETE_SOURCE_INPUT_ASSEMBLY",body:out,value,record:full,parts:m.part_count,whole_bodies:m.whole_body_count,source_comparison_invocations:0,native_invocations:0};
}
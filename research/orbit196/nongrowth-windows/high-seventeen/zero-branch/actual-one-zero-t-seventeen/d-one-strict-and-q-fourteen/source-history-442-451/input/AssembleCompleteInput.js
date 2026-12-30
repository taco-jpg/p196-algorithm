function assembleActualD1Q14SourceInput433(manifestWrapper,parts,U){
 const identity=s=>U.rawIdentity(U.utf8Encode(s,33554432));
 const same=(a,b)=>a.bytes===b.bytes&&a.computed_git_blob===b.computed_git_blob&&a.sha256===b.sha256;
 if(!manifestWrapper||typeof manifestWrapper.body!=="string"||!same(identity(manifestWrapper.body),manifestWrapper.record))throw Error("manifest identity");
 const M=JSON.parse(manifestWrapper.body);
 if(M.schema!=="p196-actual13-d1-strict-q14-input-transport-v1"||!Array.isArray(parts)||parts.length!==M.part_count||M.parts.length!==M.part_count)throw Error("manifest shape");
 const bodies=[];let chars=0,bytes=0;
 for(let i=0;i<parts.length;i++){
  const p=parts[i],r=M.parts[i];
  if(!p||typeof p.body!=="string"||r.ordinal!==i+1||r.utf16_offset!==chars||r.byte_offset!==bytes||p.body.length!==r.utf16_length||p.body.length>M.max_part_utf16_length)throw Error("ordered part shape "+(i+1));
  const observed=identity(p.body);
  if(!same(observed,r.record)||!same(observed,p.record))throw Error("part identity "+(i+1));
  bodies.push(p.body);chars+=p.body.length;bytes+=observed.bytes;
 }
 const body=bodies.join(""),record=identity(body);
 if(!same(record,M.whole_record)||record.bytes!==bytes||body.length!==chars)throw Error("complete input identity");
 const value=JSON.parse(body);
 if(value.schema!=="p196-actual13-d1-strict-q14-complete-source-input-v1"||Object.keys(value.pool).length!==M.whole_body_count)throw Error("complete input shape");
 return {body,record,value,part_count:parts.length,qualification:"Exact DATA reassembly of saved source input; no Lean or source-checker invocation."};
}

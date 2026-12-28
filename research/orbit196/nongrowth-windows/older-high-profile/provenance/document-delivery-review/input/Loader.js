function assembleOlderHighInlineRootPeerInput(manifest,parts,U){
 const need=(p,s)=>{if(!p)throw Error("OlderHigh peer input: "+s);};
 const id=s=>U.rawIdentity(U.utf8Encode(s,U.LIMITS.logical_record_bytes));
 const eq=(a,b)=>a.bytes===b.bytes&&a.computed_git_blob===b.computed_git_blob&&a.sha256===b.sha256;
 need(manifest.schema==="p196-older-high-inline-root-independent-input-manifest-v1","schema");
 need(parts.length===manifest.part_count&&parts.length===manifest.parts.length,"exact ordered parts");
 let body="",offset=0;
 for(let i=0;i<parts.length;i++){
  const raw=typeof parts[i]==="string"?parts[i]:parts[i].body;
  need(typeof raw==="string"&&eq(id(raw),manifest.parts[i].record),"whole part "+i);
  const p=JSON.parse(raw);
  need(p.schema==="p196-older-high-inline-root-independent-input-part-v1"&&p.ordinal===i&&p.offset_utf16===offset,"ordinal and offset "+i);
  need(eq(id(p.fragment),p.fragment_record)&&eq(p.fragment_record,manifest.parts[i].fragment_record),"fragment "+i);
  body+=p.fragment;offset+=p.fragment.length;
 }
 const record=id(body);need(eq(record,manifest.assembled_record),"whole assembled input");
 return {body,record,value:JSON.parse(body)};
}

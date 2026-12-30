function assembleFoundation222ScalarRepairInput(manifest,parts,U) {
  const need=(p,s)=>{if(!p)throw Error("Foundation222 scalar input: "+s);};
  const identity=s=>U.rawIdentity(U.utf8Encode(s,U.LIMITS.logical_record_bytes));
  const same=(a,b)=>a.bytes===b.bytes&&a.computed_git_blob===b.computed_git_blob&&a.sha256===b.sha256;
  need(manifest.schema==="p196-foundation222-scalar-source-input-manifest-v1","manifest schema");
  need(parts.length===manifest.part_count&&manifest.parts.length===parts.length,"part set");
  let text="",offset=0;
  for(let i=0;i<parts.length;i++){
    const raw=typeof parts[i]==="string"?parts[i]:parts[i].body;
    need(typeof raw==="string"&&same(identity(raw),manifest.parts[i].record),"whole part identity "+i);
    const p=JSON.parse(raw);
    need(p.schema==="p196-foundation222-scalar-source-input-part-v1"&&p.ordinal===i&&p.offset_utf16===offset,"ordered offset "+i);
    need(same(identity(p.fragment),p.fragment_record)&&same(p.fragment_record,manifest.parts[i].fragment_record),"fragment identity "+i);
    text+=p.fragment;offset+=p.fragment.length;
  }
  const record=identity(text);need(same(record,manifest.assembled_record),"assembled identity");
  return {body:text,record,value:JSON.parse(text)};
}

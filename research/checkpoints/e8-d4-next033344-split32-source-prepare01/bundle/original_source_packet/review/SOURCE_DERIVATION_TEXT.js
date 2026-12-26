function deriveNext033344(collection, textPin) {
  if (collection.source_count !== 160 || collection.scope.start !== 29248 ||
      collection.scope.end_exclusive !== 33344) throw Error("wrong fixed baseline");
  const pad = n => String(n).padStart(6, "0");
  const name = (n,c) => "Source" + pad(n) + "Count" + pad(c);
  const offsets = (s,t) => { const a=[]; let p=0; for (;;) { const i=s.indexOf(t,p); if(i<0)return a; a.push(i);p=i+t.length; } };
  const apply = (before, groups) => {
    let current=before; const evidence=[];
    for (const g of groups) {
      const positions=offsets(current,g.before);
      if(positions.length!==g.occurrences)throw Error("fixed source occurrence count");
      const after=current.split(g.before).join(g.after);
      evidence.push({...g,before_offsets:positions,after_offsets:offsets(after,g.after)});
      current=after;
    }
    let inverse=current;
    for(const g of [...evidence].reverse())inverse=inverse.split(g.after).join(g.before);
    if(inverse!==before)throw Error("source inverse");
    return {text:current,groups:evidence};
  };
  const shiftName = s => s.replace(/Source(\d{6})Count(\d{6})/g,(_,n,c)=>name(Number(n)+4096,Number(c)));
  const sources=[], inverses=[];
  for(const old of collection.sources) {
    const a=old.range.start,b=a+4096,c=old.range.count;
    if(!(a>=29248&&a+c<=33344&&(c===32||c===128)))throw Error("baseline range");
    let groups;
    if(c===32) groups=[
      {name:"fixed_block_documentation",before:"[29248,33344)",after:"[33344,37440)",occurrences:1},
      {name:"child_namespace",before:name(a,32),after:name(b,32),occurrences:2},
      {name:"child_bound",before:" "+a+" 32",after:" "+b+" 32",occurrences:4}
    ];
    else groups=[
      {name:"original128_namespace",before:name(a,128),after:name(b,128),occurrences:2},
      ...[0,32,64,96].map(d=>({name:"child_"+d,before:name(a+d,32),after:name(b+d,32),occurrences:2})),
      {name:"left_and_public_bound",before:" "+a+" ",after:" "+b+" ",occurrences:4},
      {name:"right_half_bound",before:" "+(a+64)+" ",after:" "+(b+64)+" ",occurrences:2}
    ];
    const derived=apply(old.text,groups);
    const fresh={...old,path:shiftName(old.path),module:shiftName(old.module),
      source_plan_path:shiftName(old.source_plan_path),...textPin(derived.text),
      range:{start:b,count:c,end_exclusive:b+c},endpoint:shiftName(old.endpoint),
      imports:old.imports.map(shiftName),parent_original_module:shiftName(old.parent_original_module),
      text:derived.text};
    sources.push(fresh);
    inverses.push({module:fresh.module,path:fresh.path,range:fresh.range,
      before:{git_blob:old.git_blob,sha256:old.sha256,bytes:old.bytes},
      after:textPin(fresh.text),groups:derived.groups,forward_exact:true,reverse_exact:true});
  }
  return {sources,inverses};
}

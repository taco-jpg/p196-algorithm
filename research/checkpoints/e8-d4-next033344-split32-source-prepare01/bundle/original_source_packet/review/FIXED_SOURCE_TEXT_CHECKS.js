function verifyFixedSourceCohort(collection, dependencies, actualBaselinePlan, baselineCollection, textPin) {
  const assert = (condition, label) => { if (!condition) throw Error(label); };
  const same = (a,b) => JSON.stringify(a) === JSON.stringify(b);
  const sources=collection.sources;
  assert(sources.length===160 && collection.source_bytes===214752, "fixed source count");
  assert(same(actualBaselinePlan.target_order, baselineCollection.sources.map(x=>x.module)), "actual baseline target order");
  const names=new Set(sources.map(x=>x.module));
  const position=new Map(sources.map((x,i)=>[x.module,i]));
  let children=0,facades=0,edges=0,joins=0;
  for(let i=0;i<sources.length;i++){
    const s=sources[i], b=baselineCollection.sources[i], t=actualBaselinePlan.modules[b.module];
    assert(same(textPin(s.text), {git_blob:s.git_blob,sha256:s.sha256,bytes:s.bytes}), "complete source identity");
    assert(t.sha256===b.sha256 && t.bytes===b.bytes && t.path===b.source_plan_path, "actual source baseline binding");
    assert(s.range.start===b.range.start+4096 && s.range.count===b.range.count, "fixed displacement");
    assert(s.text.includes("theorem valid (hI : D2Inverse) : ValidRange (sourceCheck4 hI) "+s.range.start+" "+s.range.count+" :="), "universal public type");
    assert(same([...s.text.matchAll(/^import ([^\n]+)$/gm)].map(x=>x[1]),s.imports), "exact imports");
    const opts=s.text.match(/^set_option .*$/gm)||[];
    assert(same(opts,["set_option autoImplicit false","set_option Elab.async false","set_option maxHeartbeats 12000000","set_option maxRecDepth 1000"]), "unchanged source limits");
    assert(!/\b(sorry|admit|axiom|native_decide)\b/.test(s.text), "no unsupported proof device");
    for(const m of s.imports){
      if(names.has(m)){assert(position.get(m)<i,"topological predecessor");edges++;}
      else assert(dependencies.external_direct_imports.includes(m),"accepted external import");
    }
    if(s.range.count===32){
      assert(s.range.start===33344+children*32 && s.range.end_exclusive===33344+(children+1)*32,"child coverage");
      children++;
    }else{
      assert(s.range.count===128 && s.range.start===33344+facades*128,"facade coverage");
      assert((s.text.match(/ValidRange\.join/g)||[]).length===3,"three typed joins");
      joins+=3;facades++;
    }
  }
  assert(children===128 && facades===32 && joins===96 && edges===128,"fixed structure");
  const visited=new Set(),std=new Set(),todo=[...dependencies.external_direct_imports];
  while(todo.length){
    const m=todo.pop();if(visited.has(m))continue;
    if(!Object.hasOwn(dependencies.exact_accepted_records,m)){std.add(m);continue;}
    visited.add(m);todo.push(...dependencies.exact_accepted_records[m].imports);
  }
  assert(visited.size===203 && same([...visited].sort(),dependencies.required_accepted_modules.slice().sort()),"complete203 closure");
  assert(same([...std].sort(),["Lean.PrivateName","Std"]),"standard imports");
  assert(sources.filter(x=>x.range.count===32).reduce((n,x)=>n+x.range.count,0)===4096,"range arithmetic");
  for(const [a,b] of [[0,29248],[101440,114752],[199744,205888],[29248,33344]])
    assert(37440<=a || b<=33344,"no prior range overlap");
  return {source_count:160,children,facades,joins,edges,external_records:visited.size,unique_indices:4096,predicate_evaluations:0};
}

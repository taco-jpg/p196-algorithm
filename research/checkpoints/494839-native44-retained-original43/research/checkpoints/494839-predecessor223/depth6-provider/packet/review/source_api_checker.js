function checkSourceApi(input,H) {
  const checks=[],failures=[];const eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
  const check=(id,ok,evidence)=>{const row={id,pass:!!ok,...(evidence===undefined?{}:{evidence})};checks.push(row);if(!ok)failures.push(row);};
  const {sources,ownApi,calledApi,references,index,nativeInventory}=input;
  const allSources=new Map([...sources,...references].map(x=>[x.pin.git_blob,x]));
  const byteMaps=new Map();
  function sliceBytes(s,a,b){
    let map=byteMaps.get(s);if(!map){map=new Map([[0,0]]);let bytes=0,chars=0;for(const ch of s){bytes+=H.utf8(ch).length;chars+=ch.length;map.set(bytes,chars);}byteMaps.set(s,map);}
    return map.has(a)&&map.has(b)?s.slice(map.get(a),map.get(b)):null;
  }
  check("own.declaration_count",ownApi.records.length===1116,ownApi.records.length);
  check("called.declaration_count",calledApi.records.length===91,calledApi.records.length);
  check("source.count",sources.length===48,sources.length);
  check("reference.count",references.length===24,references.length);
  const seen=new Set();
  for(const [scope,records] of [["own",ownApi.records],["called",calledApi.records]]){
    for(const r of records){
      const id=scope+"."+r.qualified_name,src=allSources.get(r.source.git_blob);
      check(id+".source_present",!!src,r.source);
      if(!src)continue;
      check(id+".source_pin",eq(src.pin,r.source));
      const span=r.span??{start_byte:r.start_byte,end_byte:r.end_byte};
      check(id+".full_span",sliceBytes(src.text,span.start_byte,span.end_byte)===r.full,span);
      check(id+".reconstruction",r.type+r.separator+r.body===r.full);
      for(const field of ["full","type","body"])check(id+"."+field+"_pin",eq(H.pin(r[field]),r[field+"_pin"]));
      if(scope==="own"){check(id+".unique",!seen.has(r.qualified_name));seen.add(r.qualified_name);}
    }
  }
  const ownByModule=new Map();for(const r of ownApi.records){const xs=ownByModule.get(r.module)??[];xs.push(r);ownByModule.set(r.module,xs);}
  const ownModules=new Set(sources.map(s=>s.module)),earlier=new Set(),printRows=[];
  for(const s of sources){
    const m=s.module,decls=ownByModule.get(m)??[],imps=[...s.text.matchAll(/^import ([^\n]+)$/gm)].map(x=>x[1]);
    check(m+".whole_pin",eq(H.pin(s.text),s.pin));
    const lexical=[...s.text.matchAll(/^(?:private )?(?:def|theorem|structure|inductive|abbrev)\s+([^\s:(]+)/gm)].map(x=>x[1]);
    check(m+".complete_declaration_inventory",eq(lexical,decls.map(r=>r.name)));
    check(m+".no_holes_or_custom_axioms",!/(?:^|\s)(?:sorry|admit|axiom|unsafe|native_decide|implemented_by|run_tac|sorryAx)(?:\s|$)/m.test(s.text.replace(/\/-[\s\S]*?-\//g,"").replace(/--[^\n]*/g,"")));
    const prints=[...s.text.matchAll(/^#print axioms ([^\n]+)$/gm)].map(x=>x[1]);
    check(m+".audit_each_theorem",eq(prints,decls.filter(r=>r.kind==="theorem").map(r=>r.name)));
    for(const name of prints)printRows.push({module:m,name});
    check(m+".new_imports_precede",imps.filter(x=>ownModules.has(x)).every(x=>earlier.has(x)),imps);
    check(m+".options",s.text.includes("set_option autoImplicit false")&&s.text.includes("set_option Elab.async false")&&s.text.includes("set_option maxHeartbeats 8000000")&&s.text.includes("set_option maxRecDepth 100000"));
    check(m+".author_index",index.files.some(f=>f.path===s.path&&f.git_blob===s.pin.git_blob&&f.bytes===s.pin.bytes&&f.sha256===s.pin.sha256));
    earlier.add(m);
  }
  check("prints.total",printRows.length===304,printRows.length);
  for(const [label,cone] of [["core",nativeInventory.core],["canonical",nativeInventory.canonical]]){
    const rows=new Map(cone.rows.map(r=>[r.module,r])),done=new Set(["Std"]);
    check(label+".inventory_order",eq(cone.dependency_order,cone.rows.map(r=>r.module)));
    check(label+".no_missing",cone.missing.length===0,cone.missing);
    check(label+".module_count",cone.rows.length===cone.counts.total,cone.counts);
    for(const r of cone.rows){
      check(label+"."+r.module+".topological",r.imports.every(x=>done.has(x)),r.imports);done.add(r.module);
      const src=sources.find(s=>s.module===r.module)??references.find(s=>s.module===r.module);
      if(src){
        const imps=[...src.text.matchAll(/^import ([^\n]+)$/gm)].map(x=>x[1]);
        check(label+"."+r.module+".exact_imports",eq(imps,r.imports));
        const p=r.source??r.record?.source;const sha=p?.sha256??r.record?.source_sha256;
        check(label+"."+r.module+".source_identity",sha===src.pin.sha256,{expected:src.pin.sha256,retained:sha});
      }
      if(ownModules.has(r.module))check(label+"."+r.module+".native_pending",r.category==="NEW_SOURCE_PENDING"&&/NATIVE_PENDING/.test(r.qualification));
    }
    const visit=new Set();function walk(m){if(m==="Std"||visit.has(m))return;visit.add(m);const r=rows.get(m);if(r)for(const d of r.imports)walk(d);}
    walk(cone.target);
    check(label+".minimal_named_closure",visit.size===rows.size&&[...rows.keys()].every(m=>visit.has(m)),{reachable:visit.size,inventory:rows.size});
  }
  return {schema:"p196-depth6-concrete-independent-source-api-comparison-v1",counts:{checks:checks.length,failures:failures.length,whole_subjects:sources.length,whole_references:references.length,own:ownApi.records.length,called:calledApi.records.length,prints:printRows.length},checks,failures,print_inventory:printRows,qualification:"Static exact-byte/source/import review only; native outcomes are not inferred."};
}

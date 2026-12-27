function projectSuffixSlice(input) {
  const clone = x => JSON.parse(JSON.stringify(x));
  const checks = [];
  const check = (label, pass) => { checks.push({label,pass:!!pass}); if(!pass) throw new Error(label); };
  const extractImports = text => Array.from(text.matchAll(/^import\s+([^\n]+)$/gm), m=>m[1].trim()).flatMap(s=>s.split(/\s+/));
  const originals = new Set(input.current33.originals.map(r=>r.module));
  const subjects = new Set(input.current33.subjects.map(r=>r.module));
  const external = new Set(input.external);
  function apply(base) {
    const graph=clone(base);
    for(const [m,imps] of Object.entries(input.current33.imports)) {
      if(m in graph) check("exact_current33_header:"+m,JSON.stringify(graph[m])===JSON.stringify(imps));
      graph[m]=imps;
    }
    for(const r of input.overlay) {
      check("outside_current33:"+r.module,!subjects.has(r.module)&&!originals.has(r.module));
      graph[r.module]=extractImports(r.text);
    }
    return graph;
  }
  function walk(graph,roots) {
    const seen=new Set(),missing=new Set(),active=new Set(),order=[];
    function visit(m) {
      if(external.has(m)) return;
      if(active.has(m)) throw new Error("Import cycle: "+m);
      if(seen.has(m)) return;
      seen.add(m);
      if(!(m in graph)){missing.add(m);return;}
      active.add(m);
      for(const d of graph[m]) visit(d);
      active.delete(m);order.push(m);
    }
    roots.forEach(visit);
    return {roots,nodes:[...seen].sort(),missing:[...missing].sort(),topological_order:order};
  }
  function counts(c) {
    return {modules:c.nodes.length,missing_headers:c.missing.length,retained_originals:c.nodes.filter(m=>originals.has(m)).length,current33_subjects:c.nodes.filter(m=>subjects.has(m)).length,additional_unaccepted:c.nodes.filter(m=>!originals.has(m)&&!subjects.has(m)).length};
  }
  const conditionalGraph=apply(input.conditional_graph);
  const actualGraph=apply(input.actual_graph);
  const routeRoots=Array.from({length:17},(_,i)=>"P196.W20ScalarT240.Terminal22PersistentTwoColumnFourCutStep"+(36+i));
  const provider=walk(conditionalGraph,[input.new_module]);
  const route=walk(conditionalGraph,routeRoots);
  const conditional=walk(conditionalGraph,[input.suffix_root]);
  const combined=walk(conditionalGraph,[input.suffix_root,...subjects]);
  const actual=walk(actualGraph,[input.suffix_root]);
  for(const [n,c] of Object.entries({provider,route,conditional,combined})) check("complete_headers:"+n,c.missing.length===0);
  check("actual_missing_only_Free65Guards",JSON.stringify(actual.missing)===JSON.stringify(["P196.W20ScalarT240.Terminal22Selected16Free65Guards"]));
  const forbidden=input.aggregate_modules;
  for(const m of forbidden) check("aggregate_removed_from_mixed_route:"+m,!route.nodes.includes(m));
  const before=new Set(input.prior630),after=new Set(conditional.nodes);
  const removed=[...before].filter(m=>!after.has(m)).sort(),added=[...after].filter(m=>!before.has(m)).sort();
  check("old630_boundary",before.size===630);
  check("new549_boundary",after.size===549);
  check("removed82",removed.length===82);
  check("added_new_slice_only",JSON.stringify(added)===JSON.stringify([input.new_module]));
  return {schema:"p196-last-column-suffix-slice-import-projection-v1",status:"SOURCE_ONLY_UNFROZEN_NO_NATIVE_ADOPTION",
    counts:{provider:counts(provider),mixed36_to52:counts(route),conditional_suffix:counts(conditional),conditional_union_current33:counts(combined),actual_unsliced_suffix:counts(actual)},
    provider,route,conditional,combined,actual,
    conditional_graph:conditionalGraph,actual_graph:actualGraph,
    removed_from_prior630:removed,added_to_prior630:added,
    conditional_requirements:input.conditional_requirements,
    checks,
    qualification:"Only the eleven-source slice is authored here. The 549/550 projections also require the separately proposed EarlierFinite import narrowing and Free65-stop separation; those two source changes are not authored by this packet. Current unsliced suffix remains a lower-bound projection with the explicitly missing Free65Guards header. Existing original classifications are copied from the frozen current33 readiness; no new object or execution is adopted."
  };
}

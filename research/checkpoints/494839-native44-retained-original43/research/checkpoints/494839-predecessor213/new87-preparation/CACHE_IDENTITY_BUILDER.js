function buildSavedCache(originals,inputs,programs,H) {
  "use strict";
  const same=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
  const checks=[],ck=(name,pass,detail={})=>{
    checks.push({name,pass,...detail});
    if(!pass)throw Error(name);
  };
  const combined=new Map(),originsByFamily={},labels=["old87","old43"];
  for(const label of labels) {
    const f=originals[label],v=f.value,input=inputs[label];
    ck(label+" complete",v.status==="COMPLETE");
    ck(label+" context exact",same(v.context_table,input.value.context_table));
    const byId=new Map(v.nodes.map(n=>[n.id,n]));
    ck(label+" distinct node ids",byId.size===v.nodes.length);
    const oldkeys=new Set(),bits=new Map();
    for(const e of v.edges) {
      const n=byId.get(e.source_id);
      ck(label+" source binding "+e.id,!!n&&n.phase===e.phase&&e.eta>=0&&e.eta<=1&&Number.isInteger(e.eta));
      const key=e.phase+"|"+n.prefix.join(",")+"|"+e.eta;
      ck(label+" unique bit "+e.id,!oldkeys.has(key));
      oldkeys.add(key);
      bits.set(e.source_id,(bits.get(e.source_id)||0)|(1<<e.eta));
      const payload={key,phase:e.phase,prefix:n.prefix,eta:e.eta,raw:e.raw,
        destination:e.destination,partial_edge:e.partial_edge,target_guard:e.target_guard};
      const origin={family:label,result:f.pin,input:input.pin,edge_id:e.id,
        source_id:e.source_id,record_origin:e.record_origin??null};
      const existing=combined.get(key);
      if(existing) {
        ck("duplicate payload exact "+label+" "+e.id,same(existing.payload,payload));
        existing.origins.push(origin);
      } else combined.set(key,{payload,origins:[origin]});
    }
    ck(label+" both bit completeness",v.nodes.filter(n=>n.phase<53).every(n=>bits.get(n.id)===3));
    ck(label+" edge count",v.edges.length===2*v.nodes.filter(n=>n.phase<53).length);
    ck(label+" root prefixes",same(v.layers[0].node_ids.map(id=>byId.get(id).prefix),input.value.roots.map(r=>r.prefix)));
    originsByFamily[label]={records:v.edges.length,unique:oldkeys.size};
  }
  const old43=originals.old43.value;
  for(const e of old43.edges.filter(e=>e.record_origin?.kind==="SAVED_OLD87")) {
    const n=old43.nodes[e.source_id],r=combined.get(e.phase+"|"+n.prefix.join(",")+"|"+e.eta);
    ck("old43 explicit cached origin "+e.id,r.origins.some(o=>o.family==="old87"&&o.edge_id===e.record_origin.edge_id&&o.source_id===e.record_origin.source_id));
  }
  for(const field of ["left_rows","terminal_domains","pair53_domain"])
    ck("input exact "+field,same(inputs.old43.value[field],inputs.old87.value[field]));
  const block=s=>s.slice(s.indexOf("  const div ="),s.indexOf("  const nodeKey="));
  ck("complete physical guard depth block exact",block(programs.old43)===block(programs.old87));
  const records=[...combined.values()].map(x=>({...x.payload,origins:x.origins}))
    .sort((a,b)=>a.key<b.key?-1:a.key>b.key?1:0);
  const comparison={schema:"p196-new87-saved-cache-identity-comparison-v1",
    status:"PASS",checks:checks.length,passed:checks.filter(c=>c.pass).length,
    originsByFamily,unique_records:records.length,
    duplicate_record_keys:records.filter(r=>r.origins.length>1).length,
    physical_guard_block:H.pin(block(programs.old43)),physical_evaluations:0,
    guard_evaluations:0,comparisons:checks};
  return {records,comparison,physical_guard_block:block(programs.old43)};
}

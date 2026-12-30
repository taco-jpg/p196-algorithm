function recoverResidual87Metadata(original, own) {
  "use strict";
  const m=new Map(own.map(a=>[a.name,a]));
  const literal=n=>JSON.parse(m.get(n).body.trim());
  const dead_root_ids=original.root_summaries.filter(r=>r.status==="DEAD_BY53").map(r=>r.root);
  const live_root_ids=original.root_summaries.filter(r=>r.status==="SURVIVES_THROUGH53").map(r=>r.root);
  const dead=new Set(dead_root_ids),nodes=new Map(original.nodes.map(n=>[n.id,n]));
  const layers=[];
  for(let s=45;s<=53;s++){
    const ids=original.layers.find(l=>l.phase===s).node_ids;
    layers.push({phase:s,full_node_ids:ids,dead_node_ids:ids.filter(id=>nodes.get(id).context_ids.some(c=>dead.has(c))),full_rows:literal("fullAt"+s),dead_rows:literal("deadAt"+s)});
  }
  const partitions=[];
  for(let s=45;s<53;s++)for(const family of ["full","dead"]){
    const ps=own.filter(a=>new RegExp("^"+family+"Part"+s+"_\\d+$").test(a.name));
    ps.sort((a,b)=>a.name.localeCompare(b.name));
    for(let index=0;index<ps.length;index++){
      const definition=ps[index].name;
      partitions.push({phase:s,family,index,start:index*16,rows:literal(definition),definition,theorem:family+"PartStep"+s+"_"+String(index).padStart(3,"0"),maximum_rows:16});
    }
  }
  return {layers,partitions,initial45:literal("initial45"),live45:literal("live45"),dead_root_ids,live_root_ids,original_witnesses:original.witnesses,original_counts:original.counts};
}

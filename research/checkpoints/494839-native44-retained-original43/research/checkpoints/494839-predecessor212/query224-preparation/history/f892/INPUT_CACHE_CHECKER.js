function checkFrozen224InputBindings(cache, partition, parent, specText, terminalText, partitionText, oldInput){
 const checks=[];function ck(ok,label,detail){checks.push({label,pass:!!ok,...detail});if(!ok)throw Error(label);}
 const same=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
 const widths=[10,9,9,9,9,8,8,8,8,7];
 ck(cache.schema==="p196-fresh-residual36-through45-result-v1"&&cache.status==="COMPLETE","cache exact schema/status");
 ck(cache.nodes.length===1814&&cache.edges.length===3460,"cache exact record counts");
 const nodeKeys=new Set(),masks=new Map(),keys=new Set(),keyRows=[];
 for(const [i,node] of cache.nodes.entries()){
  const k=node.phase+"|"+node.prefix.join(",");
  ck(node.id===i&&node.phase>=36&&node.phase<=45&&node.prefix.length===widths[node.phase-36]&&!nodeKeys.has(k),"cache node identity "+i);
  nodeKeys.add(k);
 }
 for(const [i,e] of cache.edges.entries()){
  const src=cache.nodes[e.source_id],key=e.phase+"|"+src.prefix.join(",")+"|"+e.eta;
  ck(e.id===i&&src.phase===e.phase&&e.phase>=36&&e.phase<=44&&(e.eta===0||e.eta===1)&&!keys.has(key),"cache exact key "+i);
  ck(Array.isArray(e.raw)&&e.raw.length===src.prefix.length&&Array.isArray(e.destination)&&e.destination.length===widths[e.phase+1-36]&&typeof e.partial_edge.value==="boolean"&&typeof e.target_guard.value==="boolean","cache copied field shape "+i);
  const accepted=e.partial_edge.value&&e.target_guard.value;
  ck(accepted?(Number.isInteger(e.target_id)&&cache.nodes[e.target_id]?.phase===e.phase+1&&same(cache.nodes[e.target_id].prefix,e.destination)):e.target_id===null,"cache saved target join "+i);
  keys.add(key);masks.set(e.source_id,(masks.get(e.source_id)||0)|(1<<e.eta));
  keyRows.push({edge_id:e.id,key,source_id:e.source_id,target_id:e.target_id,cached_physical_value:e.partial_edge.value,cached_guard_value:e.target_guard.value});
 }
 for(const node of cache.nodes)ck(node.phase===45?!masks.has(node.id):masks.get(node.id)===3,"cache both-inlet binding "+node.id);
 ck(keys.size===3460&&masks.size===1730,"cache complete exact key universe");
 ck(partition.remaining36.length===224&&parent.status==="COMPLETE"&&parent.layers.at(-1).phase===36&&parent.layers.at(-1).node_ids.length===288,"new root source scope");
 const literal=partitionText.match(/def remaining36 : List \(List Nat\) := (\[[^\n]+\])/);
 ck(!!literal&&same(JSON.parse(literal[1]),partition.remaining36),"new roots exact Lean remaining36 literal");
 const recMap=new Map(partition.classifications.map(r=>[r.prefix.join(","),r]));
 const rootKeys=new Set(),ancestry=[];
 for(const [i,q] of partition.remaining36.entries()){
  const r=recMap.get(q.join(",")),source=r&&parent.nodes[r.id];
  ck(q.length===10&&q.every(x=>Number.isSafeInteger(x)&&0<=x&&x<=18)&&!rootKeys.has(q.join(",")),"new root literal "+i);
  ck(r&&r.phase===36&&source?.phase===36&&same(source.prefix,q)&&same(source.context_ids,r.context_ids),"new root original node/context join "+i);
  ck(r.context_ids.length>0&&r.context_ids.every(c=>Number.isInteger(c)&&c>=0&&c<12),"new root ancestry domain "+i);
  rootKeys.add(q.join(","));
  ancestry.push({root:i,phase:36,prefix:q,original_node_id:r.id,original_context_ids:r.context_ids.slice()});
 }
 const left=JSON.parse(specText.match(/def leftRows : List \(List Nat\) := (\[[\s\S]*?\n\])/)[1]);
 const terminal=JSON.parse(terminalText.match(/\| 45 => (\[[^\n]+\])/)[1]);
 ck(same(left,oldInput.left_rows),"same complete Spec leftRows");
 ck(terminal.length===97&&same(terminal,oldInput.terminal_domain45),"same exact 97-row phase45 terminal domain");
 return {schema:"p196-fixed224-input-cache-static-comparison-v1",status:"PASS",checks,counts:{checks:checks.length,cache_nodes:cache.nodes.length,cache_keys:keys.size,cache_two_bit_sources:masks.size,new_roots:ancestry.length,new_upstream_incidences:ancestry.reduce((a,r)=>a+r.original_context_ids.length,0)},cache_key_rows:keyRows,root_ancestry:ancestry,left_rows:left,terminal_domain45:terminal,qualification:"Exact saved field/identity/lookup comparisons only. No physical predicate, guard predicate, recurrence, or old query was evaluated."};
}

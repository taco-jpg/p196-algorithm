function savedGraphAudit(p){
 const out=[],failed=[],eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
 const sorted=a=>[...a].sort((x,y)=>x-y),pinEq=(a,b)=>a.git_blob===b.git_blob&&a.bytes===b.bytes&&a.sha256===b.sha256;
 function add(kind,id,checks,detail){out.push({kind,id,checks,...(detail===undefined?{}:{detail})});for(const[k,v]of Object.entries(checks))if(v!==true)failed.push({kind,id,check:k,detail})}
 const raw=p.raw,input=p.input,projection=p.projection,key=(s,q)=>s+"|"+JSON.stringify(q);
 const nodes=new Map(raw.nodes.map(n=>[n.id,n])),nodeKeys=new Map();
 const oldNodes=new Map(input.old_cache.nodes.map(n=>[n.id,n]));
 const oldKeys=new Map(input.old_cache.edges.map(e=>[key(e.phase,oldNodes.get(e.source_id).prefix)+"|"+e.eta,e]));
 const incoming=new Map(raw.nodes.map(n=>[n.id,new Set()])),bits=new Map(),edgeKeys=new Set();
 add("original_binding","input_and_projection",{
 complete:raw.status==="COMPLETE",root_input:eq(input.roots,raw.root_ancestry.map(n=>n.prefix)),
 ancestry:eq(raw.root_ancestry,input.root_ancestry),context_table:eq(raw.upstream_context_table,input.upstream_context_table),
 projection_original:pinEq(projection.original,p.rawPin),projection_counts:eq(projection.counts,raw.counts),
 projection_ancestry:eq(projection.root_ancestry,raw.root_ancestry),projection_summary:eq(projection.root_summaries,raw.root_summaries),
 phases:raw.scope.start===36&&raw.scope.terminal===45,all_bits:eq(raw.scope.inlets,[0,1]),
 widths:eq(raw.scope.widths,[10,9,9,9,9,8,8,8,8,7])});
 for(let j=0;j<raw.nodes.length;j++){const n=raw.nodes[j],k=key(n.phase,n.prefix),c=n.context_ids;
 add("node",n.id,{ordinal:n.id===j,unique:!nodeKeys.has(k),phase:36<=n.phase&&n.phase<=45,
 width:n.prefix.length===raw.scope.widths[n.phase-36],
 sorted_unique_context:eq(c,sorted([...new Set(c)])),context_bounds:c.every(x=>Number.isInteger(x)&&0<=x&&x<224)});
 nodeKeys.set(k,n.id)}
 const counts={accepted:0,rejected:0,copied:0,new:0};
 for(let j=0;j<raw.edges.length;j++){const e=raw.edges[j],src=nodes.get(e.source_id),dst=nodes.get(e.target_id);
 const k=key(e.phase,src.prefix)+"|"+e.inward,old=oldKeys.get(k),copied=e.origin.kind==="EXACT_SAVED_EDGE";
 const b=bits.get(e.source_id)??[];b.push(e.inward);bits.set(e.source_id,b);
 const clauses=e.partial_edge.clauses??e.partial_edge.checks;
 add("inlet",e.id,{
 ordinal:e.id===j,unique:!edgeKeys.has(k),source_phase:e.phase===src.phase&&e.phase>=36&&e.phase<45,
 bit:e.inward===0||e.inward===1,source_context:eq(e.source_context_ids,src.context_ids),
 stored_partial_conjunction:e.partial_edge.value===Object.values(clauses).every(x=>x===true),
 stored_guard_conjunction:e.target_guard.value===(e.target_guard.head_ok&&e.target_guard.restriction_terminal_ok&&e.target_guard.excluded_prefix_ok&&e.target_guard.target_terminal_ok),
 stored_acceptance:e.accepted===(e.partial_edge.value&&e.target_guard.value),
 target:e.accepted?!!dst&&dst.phase===e.phase+1&&eq(dst.prefix,e.destination):e.target_id===null,
 origin:copied?!!old&&old.id===e.origin.edge_id&&pinEq(e.origin.result,p.oldCachePin):e.origin.kind==="NEW_ORIGINAL_EDGE"&&!old
 },{phase:e.phase,source:e.source_id,inlet:e.inward,target:e.target_id});
 edgeKeys.add(k);
 if(e.accepted){counts.accepted++;for(const c of src.context_ids)incoming.get(e.target_id).add(c)}else counts.rejected++;
 if(copied){counts.copied++;add("exact_cache_copy",e.id,{
 full_source_key:old.phase===e.phase&&old.eta===e.inward&&eq(oldNodes.get(old.source_id).prefix,src.prefix),
 raw:eq(old.raw,e.raw),destination:eq(old.destination,e.destination),
 full_partial_record:eq(old.partial_edge,e.partial_edge),full_guard_record:eq(old.target_guard,e.target_guard),
 accepted:e.accepted===(old.partial_edge.value&&old.target_guard.value),
 old_id:old.id===e.origin.edge_id
 },{old_edge:old.id,source:e.source_id})}else counts.new++;
 }
 for(const n of raw.nodes)add("context_union_and_bits",n.id,{
 both_bits:n.phase===45?!bits.has(n.id):eq(sorted(bits.get(n.id)??[]),[0,1]),
 exact_context_union:n.phase===36?eq(n.context_ids,[raw.root_ids.indexOf(n.id)]):eq(n.context_ids,sorted([...incoming.get(n.id)])),
 reachable:n.phase===36||incoming.get(n.id).size>0});
 for(let s=36;s<=45;s++){const ns=raw.nodes.filter(n=>n.phase===s);
 add("phase_projection",s,{
 exact_node_ids:eq(raw.layers.find(x=>x.phase===s).node_ids,ns.map(x=>x.id)),
 full_nodes:eq(projection.layers.find(x=>x.phase===s).rows,ns)
 })}
 for(const rs of raw.root_summaries){const n=nodes.get(raw.root_ids[rs.root]),a=input.root_ancestry[rs.root],rn=raw.nodes.filter(x=>x.context_ids.includes(rs.root));
 const terminals=rn.filter(x=>x.phase===45).map(x=>x.id);
 add("root_ancestry_and_summary",rs.root,{
 source:eq(n.prefix,rs.prefix)&&eq(rs.prefix,input.roots[rs.root]),
 original_node:rs.original_node_id===a.original_node_id,
 original_context:eq(rs.original_context_ids,a.original_context_ids),
 terminal_ids:eq(terminals,rs.terminal_ids),last_phase:rs.last_phase===Math.max(...rn.map(x=>x.phase)),
 status:rs.status===(terminals.length?"SURVIVES_THROUGH45":"DEAD_BEFORE45")
 })}
 add("count_reconciliation","complete",{
 nodes:raw.nodes.length===4472&&raw.counts.nodes===4472,
 pairs:raw.edges.length===8416&&raw.counts.completed_pairs===8416,
 accepted:counts.accepted===7012&&raw.counts.accepted===7012,
 rejected:counts.rejected===1404&&raw.counts.rejected===1404,
 copied:counts.copied===1316&&raw.counts.copied_cache_pairs===1316,
 newly_recorded:counts.new===7100&&raw.counts.new_original_pairs===7100,
 terminals:raw.nodes.filter(n=>n.phase===45).length===264&&raw.counts.terminals===264,
 roots:raw.root_ids.length===224&&raw.root_summaries.length===224,
 live:raw.root_summaries.filter(x=>x.status==="SURVIVES_THROUGH45").length===140&&raw.counts.live_roots===140,
 dead:raw.root_summaries.filter(x=>x.status==="DEAD_BEFORE45").length===84&&raw.counts.dead_roots===84});
 return {records:out,failed,counts,qualification:"Only saved identities, Boolean-record consistency and saved graph/context joins were checked. No physical or guard formula, recurrence, native theorem, old query or root classification was evaluated."};
}
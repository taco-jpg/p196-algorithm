export function verifySavedCycleRecords(result, seeds, cacheEntries, ranking) {
 const cache=new Map(cacheEntries),fail=s=>{throw Error(s);},eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
 function bad(key){
  const s=JSON.parse(key);
  if([0,1,6,8].some(j=>(s[j][0]===0&&s[j][1]===1&&s[j][2]===0&&s[j+1][1]===1)||(s[j][0]===1&&s[j][1]===0&&s[j][2]===9&&s[j+1][1]===0)))return true;
  if(s[2][0]===1&&s[2][1]===1&&s[3][1]===1&&s[1][2]<5)return true;
  return s[1][2]===0&&s[2][0]===0&&s[2][1]===1&&s[3][0]===1&&s[3][1]===1&&s[4][0]===0&&s[5][0]===1&&s[7][1]===1&&s[6][0]+s[6][2]<5;
 }
 const score=key=>{const s=JSON.parse(key);return 63n+10n*BigInt(s[1][2])+33n*BigInt(s[2][0])+5n*BigInt(s[6][2])+18n*BigInt(s[7][1])-7n*BigInt(s[8][2]);};
 let allEdges=0,rankEdges=0;const checked=[];
 for(const c of result.cases){
  const seed=seeds.find(s=>s.m===c.m&&s.b===c.b),ids=new Map(),unknown=[],active=[];
  if(!seed||c.seed_depth!==seed.depth||c.seed_count!==seed.states.length)fail("seed identity");
  const rejected=seed.states.map((s,i)=>bad(s.state)?i:-1).filter(i=>i>=0);
  if(!eq(rejected,c.rejected_seed_indices))fail("seed partition");
  for(let i=0;i<c.nodes.length;i++){
   const n=c.nodes[i],key=n.state+"|"+n.mask;
   if(ids.has(key)||bad(n.state))fail("duplicate or rejected live node");ids.set(key,i);
   if(n.parent===null){const s=seed.states[n.seed_index];if(!s||s.state!==n.state||s.mask!==n.mask||n.first_depth!==seed.depth)fail("live root");}
   else{
    const p=c.nodes[n.parent],e=cache.get(p?.state)?.[n.edge];
    if(!p||n.parent>=i||!e||e.to!==n.state||n.first_depth!==p.first_depth+1||n.seed_index!==p.seed_index)fail("parent provenance");
    const mask=p.mask|(e.coefficients[3]>=10?1:0)|(e.coefficients[5]>=10?2:0)|(e.coefficients[7]>=10?4:0);
    if(mask!==n.mask)fail("parent mask");
   }
   if(!cache.has(n.state))unknown.push(i);if(n.mask===7)active.push(i);
  }
  for(let i=0;i<seed.states.length;i++)if(!rejected.includes(i)&&!ids.has(seed.states[i].state+"|"+seed.states[i].mask))fail("lost seed");
  const order=new Map(c.reverse_topological_order.map((id,pos)=>[id,pos]));
  if(order.size!==active.length||c.reverse_topological_order.some(id=>c.nodes[id]?.mask!==7))fail("topological inventory");
  for(let i=0;i<c.nodes.length;i++){
   const n=c.nodes[i],es=cache.get(n.state),expected=[];
   if(es)es.forEach((e,j)=>{if(bad(e.to))return;const m=n.mask|(e.coefficients[3]>=10?1:0)|(e.coefficients[5]>=10?2:0)|(e.coefficients[7]>=10?4:0);const to=ids.get(e.to+"|"+m);if(to===undefined)fail("missing stored successor");expected.push({to,edge:j});});
   if(!eq(expected,c.edges[i]))fail("outgoing relation mismatch");
   for(const e of expected){allEdges++;if(n.mask===7){if(!(order.get(e.to)<order.get(i)))fail("recorded cycle");if(score(n.state)-score(c.nodes[e.to].state)<58n)fail("integer candidate drop");rankEdges++;}}
  }
  if(c.observed_mask7_cycle||!c.complete_acyclic_inspection||c.mask7_self_loops||c.mask7_zero_self_loops||c.cycle_witness!==null)fail("cycle summary");
  if(unknown.length!==c.unknown_nodes||active.length!==c.mask7_nodes||unknown.filter(i=>c.nodes[i].mask===7).length!==c.unknown_mask7)fail("count mismatch");
  checked.push({m:c.m,b:c.b,nodes:c.nodes.length,mask7:active.length,unknown:unknown.length,unknown_mask7:c.unknown_mask7});
 }
 if(rankEdges!==ranking.exact_checked_edge_occurrences||rankEdges!==494)fail("rank evidence count");
 return{status:"EXACT_SAVED_GRAPH_AND_INTEGER_RANK_CHECK_PASS",cases:checked,retained_edge_occurrences:allEdges,ranked_mask7_edges:rankEdges,
  unknown_rows_treated_as_closed:false,all_width_exclusion:false,new_outgoing_queries:0,native_acceptance:false};
}

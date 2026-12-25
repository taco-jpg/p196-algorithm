function scan(records) {
  const evaluated=records.map(r=>{
    const s=JSON.parse(r.state),p=s[1],l=s[2],k=s[3],j=s[4],i=s[5],h=s[6],g=s[7];
    const conditions={P_delay0:p[2]===0,L_low0_high1:l[0]===0&&l[1]===1,K_low1_high1:k[0]===1&&k[1]===1,J_low0:j[0]===0,I_low1:i[0]===1,G_high1:g[1]===1};
    const premises=Object.values(conditions).every(Boolean),sum=h[0]+h[2];
    return {...r,conditions,premises,H_low_plus_delay:sum,rejected:premises&&sum<5,
      pattern:JSON.stringify({Pdelay:p[2],L:l.slice(0,2),K:k.slice(0,2),Jlow:j[0],Ilow:i[0],H:h,Ghigh:g[1]})};
  });
  const patterns=new Map();for(const r of evaluated.filter(r=>!r.rejected)){if(!patterns.has(r.pattern))patterns.set(r.pattern,{ports:JSON.parse(r.pattern),count:0,masks:{},depths:{},failed_conditions:Object.keys(r.conditions).filter(k=>!r.conditions[k])});const p=patterns.get(r.pattern);p.count++;p.masks[r.mask]=(p.masks[r.mask]||0)+1;p.depths[r.depth]=(p.depths[r.depth]||0)+1;}
  return {total:evaluated.length,premises:evaluated.filter(r=>r.premises).length,rejected:evaluated.filter(r=>r.rejected).length,surviving:evaluated.filter(r=>!r.rejected).length,
    rejected_records:evaluated.filter(r=>r.rejected),
    surviving_port_patterns:[...patterns.values()].sort((a,b)=>b.count-a.count),
    individual_condition_counts:Object.fromEntries(Object.keys(evaluated[0]?.conditions||{}).map(k=>[k,evaluated.filter(r=>r.conditions[k]).length]))};
}

export function analyzeSavedStates(pruning, cachedEntries, sourceCommit) {
  const c=pruning.cases.find(x=>x.m===6&&x.b===0);
  if(!c)throw Error("missing exact m6,b0 saved case");
  const cache=new Map(cachedEntries),boundary=c.boundary_records.filter(x=>x.mask===7),cut24=[];
  for(const r of boundary) {
    const edges=cache.get(r.state);
    if(edges) for(let j=0;j<edges.length;j++) {
      const e=edges[j],s=JSON.parse(e.to);
      const high=[0,1,6,8].some(i=>s[i][0]===0&&s[i][1]===1&&s[i][2]===0&&s[i+1][1]===1);
      const low=[0,1,6,8].some(i=>s[i][0]===1&&s[i][1]===0&&s[i][2]===9&&s[i+1][1]===0);
      cut24.push({state:e.to,mask:7,depth:24,from:r.index,edge_index:j,known:cache.has(e.to),high_pair:high,low_pair:low});
    }
  }
  function unique(items) {
    const out=new Map();
    for(const r of items) {
      const key=r.depth+"|"+r.mask+"|"+r.state;
      if(!out.has(key))out.set(key,{...r,incoming:[]});
      out.get(key).incoming.push([r.from??r.index,r.edge_index??null]);
    }
    return [...out.values()];
  }
  const scopes={
    cut23_fullmask:boundary,
    old_unknown_all:c.unknown_records,
    old_unknown_fullmask:c.unknown_records.filter(r=>r.mask===7),
    cut24_unknown_all:unique(cut24.filter(r=>!r.known)),
    cut24_unknown_nontrapped:unique(cut24.filter(r=>!r.known&&!r.high_pair&&!r.low_pair))
  };
  return {schema:"p196.high_carry_strip.saved_only_scan.v1",
    status:"EXACT_SAVED_STATE_INSPECTION_SOURCE_LEMMA_UNCOMPILED",
    source_commit:sourceCommit,
    base_pruning_commit:"fd52593c0b2db8180745e5135fae73f794c19f12",
    original_recorded_edges:20000,new_outgoing_queries:0,
    cut24_edge_occurrences:cut24.length,
    cut24_unknown_edge_occurrences:cut24.filter(r=>!r.known).length,
    cases:Object.fromEntries(Object.entries(scopes).map(([key,records])=>[key,scan(records)]))};
}

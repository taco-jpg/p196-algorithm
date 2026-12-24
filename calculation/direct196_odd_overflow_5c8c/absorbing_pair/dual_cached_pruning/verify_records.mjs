function verifyDualPruning(result,seeds,cached,finiteRanks) {
  const known=new Map(cached), ranks=new Map(finiteRanks), proved=new Map();
  const fail=message=>{throw Error(message);};
  const key=(s,n)=>s+"|"+n;
  const eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
  function trapped(s) {
    const row=JSON.parse(s);
    return [0,1,6,8].some(i=>{
      const f=row[i],e=row[i+1];
      return (f[0]===0&&f[1]===1&&f[2]===0&&e[1]===1)||
             (f[0]===1&&f[1]===0&&f[2]===9&&e[1]===0);
    });
  }
  const reasonCounts={};
  for(const p of result.proofs) {
    if(!Number.isInteger(p.remaining)||p.remaining<0)fail("invalid remaining bound");
    const id=key(p.state,p.remaining);
    if(proved.has(id))fail("duplicate rejection record");
    if(p.reason==="absorbing_pair") {
      if(!trapped(p.state)||p.children.length)fail("invalid trap record");
    } else if(p.reason==="existing_finite_dead_rank") {
      if(ranks.get(p.state)!==p.rank||!(p.rank<p.remaining)||p.children.length)
        fail("unguarded finite rank");
    } else if(p.reason==="all_saved_successors_rejected") {
      const es=known.get(p.state);
      if(!es||p.remaining<=0||es.length!==p.children.length)fail("incomplete outgoing rejection");
      p.children.forEach((c,i)=>{
        if(c.cached_edge_index!==i||c.target!==es[i].to||c.remaining!==p.remaining-1||
           !proved.has(key(c.target,c.remaining)))fail("unbound rejection child");
      });
    } else fail("unknown rejection reason");
    proved.set(id,p);
    reasonCounts[p.reason]=(reasonCounts[p.reason]||0)+1;
  }
  let pathEdges=0,liveEdges=0;
  const cases=[];
  for(const c of result.cases) {
    const seed=seeds.find(s=>s.m===c.m&&s.b===c.b);
    if(!seed||seed.depth!==c.seed_depth||seed.states.length!==c.seed_states)
      fail("seed binding");
    const seenSeeds=new Set(), byNode=new Map();
    for(const r of c.rejected_seeds) {
      if(seenSeeds.has(r.index)||!eq(seed.states[r.index],Object.fromEntries(
          Object.entries(r).filter(([k])=>k!=="index")))||
         !proved.has(key(r.state,23-c.seed_depth)))fail("rejected seed binding");
      seenSeeds.add(r.index);
    }
    for(const r of c.unresolved_seeds) {
      if(seenSeeds.has(r.index)||!eq(seed.states[r.index],Object.fromEntries(
          Object.entries(r).filter(([k])=>k!=="index")))||
         proved.has(key(r.state,23-c.seed_depth)))fail("unresolved seed binding");
      seenSeeds.add(r.index);
    }
    if(seenSeeds.size!==seed.states.length)fail("incomplete seed partition");
    const unknown=[],boundary=[];
    c.records.forEach((r,i)=>{
      const id=r.state+"|"+r.mask+"|"+r.depth;
      if(byNode.has(id)||r.depth<c.seed_depth||r.depth>23||
         proved.has(key(r.state,23-r.depth)))fail("invalid live record");
      byNode.set(id,i);
      if(r.parent===null) {
        const s=seed.states[r.seed_index];
        if(!s||s.state!==r.state||s.mask!==r.mask||r.depth!==seed.depth||r.edge!==null)
          fail("live seed binding");
      } else {
        const p=c.records[r.parent],es=known.get(p?.state),e=es?.[r.edge?.cached_edge_index];
        if(!p||r.parent>=i||!e||e.to!==r.state||!eq(e.coefficients,r.edge.coefficients)||
           r.depth!==p.depth+1||r.seed_index!==p.seed_index)fail("path edge binding");
        const mask=p.mask|(e.coefficients[3]>=10?1:0)|
          (e.coefficients[5]>=10?2:0)|(e.coefficients[7]>=10?4:0);
        if(mask!==r.mask)fail("mask propagation");
        pathEdges++;
      }
      if(r.depth===23)boundary.push(i);
      else if(!known.has(r.state))unknown.push(i);
    });
    for(const r of c.unresolved_seeds)
      if(!byNode.has(r.state+"|"+r.mask+"|"+c.seed_depth))fail("lost live seed");
    for(const r of c.records) {
      if(r.depth===23||!known.has(r.state))continue;
      for(const e of known.get(r.state)) {
        const depth=r.depth+1;
        if(proved.has(key(e.to,23-depth)))continue;
        const mask=r.mask|(e.coefficients[3]>=10?1:0)|
          (e.coefficients[5]>=10?2:0)|(e.coefficients[7]>=10?4:0);
        if(!byNode.has(e.to+"|"+mask+"|"+depth))fail("lost nonrejected successor");
        liveEdges++;
      }
    }
    if(!eq(unknown,c.unknown_records.map(r=>r.index))||
       !eq(boundary,c.boundary_records.map(r=>r.index)))fail("frontier list mismatch");
    for(const r of [...c.unknown_records,...c.boundary_records])
      if(!eq(c.records[r.index],Object.fromEntries(Object.entries(r).filter(([k])=>k!=="index"))))
        fail("frontier record mismatch");
    if(c.rejected_seed_count!==c.rejected_seeds.length||
       c.unresolved_seed_count!==c.unresolved_seeds.length||
       c.unknown_endpoint_count!==unknown.length||c.depth23_boundary_count!==boundary.length||
       c.depth23_fullmask_count!==boundary.filter(i=>c.records[i].mask===7).length||
       c.fully_covered!==(c.unresolved_seeds.length===0))fail("summary count mismatch");
    cases.push({m:c.m,b:c.b,seeds:seed.states.length,rejected:c.rejected_seed_count,
      unknown:unknown.length,boundary23:boundary.length,mask7:c.depth23_fullmask_count});
  }
  return {status:"EXACT_SAVED_RECORD_INTEGRITY_PASS",proof_records:proved.size,reason_counts:reasonCounts,
    path_edges:pathEdges,nonrejected_saved_edges:liveEdges,cases,original_queries:0,
    native_proof_acceptance:false};
}
export { verifyDualPruning };

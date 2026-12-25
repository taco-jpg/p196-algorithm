export function verifyIntervalCycles(cachedEntries,seeds,guarded,cycles,reasons) {
  const assert=(b,m)=>{if(!b)throw Error(m);},cache=new Map(cachedEntries);
  const growth=[1,1,0,0,0,0,1,0,1,0];
  let originalEdges=0;
  for(const [key,edges] of cachedEntries){
    const s=JSON.parse(key);
    if(reasons(key).column.length)assert(edges.length===0,"symbolic column rejection conflicts with saved edge");
    for(const e of edges){
      const t=JSON.parse(e.to),a=e.coefficients;
      assert(s.length===10&&t.length===10&&a.length===11,"ten original rows");
      for(let r=0;r<10;r++){
        const q=a[r],lo=s[r][0],hi=s[r][1],delay=s[r][2],n=t[r];
        assert(Number.isInteger(q)&&0<=q&&q<=18,"original input bound");
        assert([0,1].includes(lo)&&[0,1].includes(hi)&&[0,1].includes(n[1]),"original Boolean ports");
        assert(Math.floor((q+n[1])/10)===hi&&n[0]===Math.floor((q+lo)/10),"original quotients");
        assert(n[2]===(growth[r]?(q+n[1])%10:0),"original delay");
        assert((growth[r]?((q+lo)%10+delay):((q+lo)%10+(q+n[1])%10))===a[r+1],"same literal emission");
      }
      assert(a[10]===0||a[10]===11,"original binary D");
      originalEdges++;
    }
  }
  const ps=new Map(guarded.proofs.map(p=>[p.state,p]));
  assert(ps.size===guarded.proofs.length,"unique rejection records");
  for(const p of guarded.proofs){
    const r=reasons(p.state),es=cache.get(p.state);
    if(p.kind==="centre_dead_pair")assert(p.rank===0&&r.centre.length>0,"physical pair rejection");
    else if(p.kind==="complete_row_column_contradiction")assert(p.rank===0&&r.column.length>0,"complete-row contradiction");
    else if(p.kind==="complete_actual_column_but_cached_empty")assert(p.rank===0&&es!==undefined&&es.length===0,"complete actual column but empty cached row");
    else{
      assert(p.kind==="all_complete_cached_successors"&&es!==undefined&&es.length>0,"known complete backward row");
      assert(p.edge_count===es.length&&p.children.length===es.length,"all successors included");
      es.forEach((e,i)=>{
        const child=ps.get(e.to),decl=p.children[i];
        assert(child!==undefined&&decl.state===e.to&&child.rank<=decl.rank&&decl.rank<p.rank,"well-founded backward certificate");
      });
      assert(p.rank===1+Math.max(...p.children.map(x=>x.rank)),"exact backward rank");
    }
  }
  const maskNext=(m,a)=>m|(a[3]>=10?1:0)|(a[5]>=10?2:0)|(a[7]>=10?4:0);
  let guardedEdges=0,cycleEdges=0;
  for(const g of guarded.cases){
    const seed=seeds.find(s=>s.m===g.m&&s.b===g.b);
    assert(seed&&g.roots.length===seed.states.length,"exact guarded seed family");
    g.roots.forEach((id,i)=>{const n=g.nodes[id];assert(n.state===seed.states[i].state&&n.mask===seed.states[i].mask&&n.depth===seed.depth,"guarded root identity");});
    for(let i=0;i<g.nodes.length;i++){
      const n=g.nodes[i],needed=23-n.depth,p=ps.get(n.state),es=cache.get(n.state),outs=g.edges[i];
      assert(needed>=0,"bounded required cut");
      if(p&&p.rank<=needed){assert(n.status==="REJECTED_WITH_COMPLETE_ROW_AND_CUT_GUARD"&&n.reject_rank===p.rank&&outs.length===0,"required-column guard");continue;}
      if(needed===0){assert(n.status==="SURVIVES_REQUIRED_PHYSICAL_CUT"&&outs.length===0,"terminal cut retained");continue;}
      if(es===undefined){assert(n.status==="UNKNOWN_OUTGOING_BEFORE_REQUIRED_CUT"&&outs.length===0,"unknown remains unknown");continue;}
      assert(n.status==="EXPANDED_COMPLETE_SAVED_ROW"&&outs.length===es.length,"complete guarded expansion");
      outs.forEach((x,j)=>{const e=es[j],to=g.nodes[x.to];assert(x.edge===j&&to.state===e.to&&to.mask===maskNext(n.mask,e.coefficients)&&to.depth===n.depth+1,"same saved guarded edge");guardedEdges++;});
    }
    assert(g.complete_seed_family_closed===g.roots.every(i=>g.nodes[i].status==="REJECTED_WITH_COMPLETE_ROW_AND_CUT_GUARD"),"closure claim limited to certified seeds");
  }
  for(const c of cycles.cases){
    const active=c.nodes.map((n,i)=>n.mask===7?i:-1).filter(i=>i>=0),order=new Map(c.reverse_topological_order.map((i,j)=>[i,j]));
    assert(!c.observed_mask7_cycle&&order.size===active.length&&active.every(i=>order.has(i)),"complete represented mask7 topological certificate");
    for(let i=0;i<c.nodes.length;i++){
      const n=c.nodes[i],r=reasons(n.state),es=cache.get(n.state),outs=c.edges[i];
      assert(r.centre.length===0&&r.column.length===0,"continuing-state filter");
      const kept=es?es.map((e,j)=>({e,j})).filter(x=>{const z=reasons(x.e.to);return z.centre.length===0&&z.column.length===0;}):[];
      assert(outs.length===kept.length,"all retained cached cycle edges");
      outs.forEach((x,j)=>{const q=kept[j],to=c.nodes[x.to];assert(x.edge===q.j&&to.state===q.e.to&&to.mask===maskNext(n.mask,q.e.coefficients),"same continuing edge");if(n.mask===7)assert(order.get(x.to)<order.get(i),"strict topological decrease");cycleEdges++;});
    }
  }
  return {status:"SAVED_ORIGINAL_EDGES_BACKWARD_GUARDS_AND_PARTIAL_ACYCLICITY_VERIFIED",
    original_edge_witnesses:originalEdges,backward_certificates:ps.size,guarded_edge_occurrences:guardedEdges,continuing_edge_occurrences:cycleEdges,
    no_new_outgoing_query:true,unknown_rows_closed:false,all_width_exclusion:false,native_acceptance:false};
}
export function verifyLoopExit(witness,seedCases,cachedEntries) {
 const cache=new Map(cachedEntries),seed=seedCases.find(x=>x.m===witness.m&&x.b===witness.b),loop=witness.cycle;
 const require=(b,m)=>{if(!b)throw Error(m);};
 const entry=seed.states[loop.seed_index];let state=entry.state,mask=entry.mask;
 function walk(edges) {
  for(const r of edges){
   require(r.from_state===state&&r.from_mask===mask,"same path source");
   const e=cache.get(state)?.[r.cached_edge_index];
   require(e&&e.to===r.to_state&&JSON.stringify(e.coefficients)===JSON.stringify(r.coefficients),"exact saved edge");
   mask|=(e.coefficients[3]>=10?1:0)|(e.coefficients[5]>=10?2:0)|(e.coefficients[7]>=10?4:0);
   state=e.to;require(mask===r.to_mask,"same accumulated mask");
  }
 }
 walk(loop.path_from_seed);const start=state,startMask=mask;
 walk(loop.cycle);require(state===start&&mask===startMask,"exact repeatable loop");
 walk(witness.exit_path);require(mask===7&&state===witness.exit_state&&!cache.has(state),"open mask7 exit");
 return {status:"EXACT_SAVED_LOOP_AND_EXIT_VERIFIED",entry_depth:seed.depth+loop.path_from_seed.length,period:loop.cycle.length,
   first_open_mask7_depth:seed.depth+loop.path_from_seed.length+witness.exit_path.length,
   arbitrary_repetition_preserves_same_state_and_mask:true,physical_centre_claim:false,ordinary_history_claim:false,new_outgoing_queries:0};
}

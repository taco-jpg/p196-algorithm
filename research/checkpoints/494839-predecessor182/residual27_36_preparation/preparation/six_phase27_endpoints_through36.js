function sixPhase27EndpointsThrough36(input) {
  "use strict";
  const started=Date.now(),limits=input.limits;
  const fail=message=>{throw new Error(message);};
  const ck=(value,message)=>{if(!value)fail(message);};
  const checkTime=()=>ck(Date.now()-started<=limits.wall_ms,"WALL_LIMIT");
  ck(input.schema==="p196-six-phase27-endpoints-through36-input-v1" &&
    input.source_phase===27 && input.terminal_phase===36 &&
    limits.wall_ms===15000 && limits.max_bit_obligations===2000 &&
    limits.max_output_bytes===2097152,"SCOPE_MISMATCH");
  ck(input.roots.length===6 && input.context_table.length===27 &&
    input.target36_fifth===13 && input.left_rows.length===8 &&
    input.left_rows.every(r=>r.length===20 &&
      r.every(x=>Number.isSafeInteger(x)&&0<=x&&x<=18)),"INPUT_SHAPE");
  const ownedContexts=new Set();
  input.roots.forEach((r,i)=>{
    ck(r.id===i && r.prior_node_id===24+i && r.prefix.length===12 &&
      r.prefix.every(x=>Number.isSafeInteger(x)&&0<=x&&x<=18),"ROOT_SHAPE");
    r.context_ids.forEach(id=>{
      const c=input.context_table[id];
      ck(c && c.id===id && c.root===i && c.prior_node_id===r.prior_node_id &&
        Number.isSafeInteger(c.seed)&&0<=c.seed&&c.seed<6 &&
        (c.code===4||c.code===5)&&!ownedContexts.has(id),"LINKED_CONTEXT");
      ownedContexts.add(id);
    });
  });
  ck(ownedContexts.size===27,"CONTEXT_COVER");
  const div = (a,b) => Math.floor(a/b);
  const getD = (a,i) => i < a.length ? a[i] : 0;
  const equal = (a,b) => a.length === b.length && a.every((x,i) => x === b[i]);
  const norm = (xs,c) => {
    const digits = [];
    for (const x of xs) { digits.push((x+c)%10); c = div(x+c,10); }
    return [digits,c];
  };
  const leftRow = t => input.left_rows[t%8];
  const clock = t => t%2 === 0 ? 1 : 0;
  const advance = t => t%4 === 0 ? 1 : 0;
  const cut = t => div(t+3,4);
  const leftLow = (t,j) => {
    const r = leftRow(t);
    const c = norm(r.concat(r),0)[1];
    return norm(r.slice(0,j%20),c)[1];
  };
  const leftHigh = (t,j) => {
    const r = leftRow(t), reverse = r.slice().reverse();
    const c = norm(reverse.concat(reverse),0)[1];
    return norm(r.slice(j%20).reverse(),c)[1];
  };
  const leftHighDigit = (t,j) => (getD(leftRow(t),j%20)+leftHigh(t,j+1))%10;
  const partialRaw = (t,src,inward) => {
    const low = norm(src,leftLow(t,cut(t)))[0];
    const high = norm(src.slice().reverse(),inward)[0].reverse();
    return src.map((_,i) => getD(low,i) +
      (clock(t) === 0 ? getD(high,i) :
        i === 0 ? leftHighDigit(t,cut(t)+19) : getD(high,i-1)));
  };
  const headDomain = t => t%80 === 25 ? [6,8] :
    t%80 === 26 ? [12,17] : t%80 === 27 ? [9,14] :
    t%80 === 45 ? [4,9] : [getD(leftRow(t),cut(t)%20)];
  // On target phases28..36 only the head and original phase36 fifth test remain.
  const oneGuardParts=(t,q)=>{
    ck(28<=t && t<=36,"GUARD_OUTSIDE_FROZEN_PHASES");
    const base=q.slice(0,Math.max(0,q.length-1));
    const domain=headDomain(t),head=getD(base,0),head_ok=domain.includes(head);
    const fifth36_ok=t!==36 || getD(base,4)===input.target36_fifth;
    return {base,head,domain,head_ok,fifth36_ok,value:head_ok&&fifth36_ok};
  };
  const partialEdgeParts = (t,src,dst,inward,raw) => {
    const high_exit = norm(src.slice().reverse(),inward)[1];
    const required_high_exit = leftHigh(t,cut(t));
    const checks = {
      phase_lt240:t<240,source_nonempty:src.length>0,
      source_bound:src.every(x=>x<=18),target_bound:dst.every(x=>x<=18),
      inward_bound:inward<=1,high_exit_equal:high_exit===required_high_exit,
      moving_head:advance(t)!==1 ||
        getD(raw,0)===getD(leftRow((t+1)%240),cut(t)%20),
      destination_equal:equal(advance(t)===1 ? raw.slice(1) : raw,dst)
    };
    return {high_exit,required_high_exit,checks,
      value:Object.values(checks).every(Boolean)};
  };
  const depth=s=>13-div(s-21,4);
  const nodeKey=(s,p)=>s+"|"+p.join(",");
  const nodes=[],edges=[],layers=[];
  let current=new Map(),obligations=0;
  for(const root of input.roots){
    const n={id:nodes.length,phase:27,prefix:root.prefix.slice(),
      contexts:new Set(root.context_ids),witness:new Map(root.context_ids.map(c=>[c,[]]))};
    ck(!current.has(nodeKey(27,n.prefix)),"DUPLICATE_ROOT");
    nodes.push(n);current.set(nodeKey(27,n.prefix),n);
  }
  layers.push({phase:27,node_ids:[...current.values()].map(n=>n.id)});
  for(let s=27;s<36;s++){
    checkTime();
    const next=new Map();
    for(const node of current.values()){
      ck(node.phase===s && node.prefix.length===depth(s),"NATURAL_DEPTH");
      const before=[...node.contexts].sort((a,b)=>a-b);
      for(const eta of [0,1]){
        checkTime();
        obligations++;
        ck(obligations<=limits.max_bit_obligations,"EDGE_LIMIT");
        const raw=partialRaw(s,node.prefix,eta),dst=raw.slice(advance(s));
        ck(dst.length===depth(s+1),"TARGET_NATURAL_DEPTH");
        const physical=partialEdgeParts(s,node.prefix,dst,eta,raw);
        const guard=oneGuardParts(s+1,dst);
        const carried=physical.value&&guard.value?before:[];
        const edgeId=edges.length;
        let target_id=null;
        if(carried.length){
          const key=nodeKey(s+1,dst);
          let target=next.get(key);
          if(!target){
            target={id:nodes.length,phase:s+1,prefix:dst.slice(),
              contexts:new Set(),witness:new Map()};
            nodes.push(target);next.set(key,target);
          }
          for(const c of carried){
            target.contexts.add(c);
            if(!target.witness.has(c))target.witness.set(c,node.witness.get(c).concat(edgeId));
          }
          target_id=target.id;
        }
        edges.push({id:edgeId,phase:s,source_id:node.id,eta,raw,destination:dst,
          partial_edge:physical,target_guard:guard,source_context_ids:before,
          carried_context_ids:carried,target_id});
      }
    }
    current=next;
    layers.push({phase:s+1,node_ids:[...current.values()].map(n=>n.id)});
  }
  checkTime();
  const serialNodes=nodes.map(n=>({id:n.id,phase:n.phase,prefix:n.prefix,
    context_ids:[...n.contexts].sort((a,b)=>a-b)}));
  const witnesses=[];
  for(const node of current.values())for(const c of [...node.contexts].sort((a,b)=>a-b))
    witnesses.push({context_id:c,root:input.context_table[c].root,
      seed:input.context_table[c].seed,code:input.context_table[c].code,
      terminal_id:node.id,terminal_prefix:node.prefix,edge_ids:node.witness.get(c)});
  const summaries=input.roots.map(root=>{
    const terminal_ids=[...current.values()].filter(n=>
      root.context_ids.some(c=>n.contexts.has(c))).map(n=>n.id);
    let last=27;
    for(const layer of layers)if(layer.node_ids.some(id=>
      root.context_ids.some(c=>nodes[id].contexts.has(c))))last=layer.phase;
    return {root:root.id,prior_node_id:root.prior_node_id,prefix:root.prefix,
      context_ids:root.context_ids,status:terminal_ids.length?"SURVIVES_THROUGH36":"DEAD_BY36",
      last_reachable_phase:last,terminal_ids};
  });
  const result={
    schema:"p196-six-phase27-endpoints-through36-result-v1",status:"COMPLETE",
    scope:{source_phase:27,terminal_phase:36,roots:6,linked_contexts:27,
      inlets:[0,1],max_bit_obligations:2000},
    counts:{physical_nodes:nodes.length,bit_obligations:obligations,
      carried_edges:edges.filter(e=>e.target_id!==null).length,
      terminal_nodes:current.size,surviving_roots:summaries.filter(r=>r.terminal_ids.length).length,
      terminal_context_witnesses:witnesses.length},
    context_table:input.context_table,layers,nodes:serialNodes,edges,
    root_summaries:summaries,witnesses,
    qualification:{
      coverage:"Both inlet alternatives are represented for every reachable physical source; all linked contexts propagate across every accepted edge.",
      witnesses:"One exact path is retained for each terminal/context pair; the complete DAG retains all accepted alternatives.",
      source_gates:"No fresh source-code gate is imposed after24. The original seed/code provenance is retained.",
      terminal:"Phase36 only; no later classification.",native:"NOT_INVOKED",
      old_shorter4238:"CONSUMED_OUTCOME_UNOBSERVED_UNTOUCHED"
    }
  };
  const text=JSON.stringify(result,null,2)+"\n";
  ck(!/[^\x00-\x7f]/.test(text),"NON_ASCII_OUTPUT");
  ck(text.length<=limits.max_output_bytes,"OUTPUT_LIMIT");
  checkTime();
  return {text,result,elapsed_ms:Date.now()-started};
}

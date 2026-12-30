function evaluateRemaining224Through45(input, limits) {
  "use strict";
  const started=Date.now();
  function require(ok,label){if(!ok)throw Error(label);}
  require(input.schema==="p196-remaining224-heads36-through45-input-v1","input schema");
  require(input.scope.start===36&&input.scope.terminal===45&&input.roots.length===224,"fixed roots/phases");
  require(limits.wall_ms===45000&&limits.max_nodes===229152&&limits.max_bit_obligations===228928&&limits.max_output_bytes===67108864,"fixed limits");
  require(input.left_rows.length===8&&input.left_rows.every(q=>q.length===20),"leftRows shape");
  require(input.old_cache.schema==="p196-fresh-residual36-through45-result-v1"&&input.old_cache.status==="COMPLETE","consumed cache");
  require(input.old_cache.nodes.length===1814&&input.old_cache.edges.length===3460,"exact cache shape");
  const getD=(xs,i,fallback=0)=>i<xs.length?xs[i]:fallback;
  const eq=(a,b)=>a.length===b.length&&a.every((v,i)=>v===b[i]);
  const natSub=(a,b)=>Math.max(0,a-b);
  const trimLast=q=>q.slice(0,natSub(q.length,1));
  const leftRow=t=>getD(input.left_rows,t%8,[]);
  const clock=t=>t%2===0?1:0;
  const advance=t=>t%4===0?1:0;
  const cut=t=>Math.floor((t+3)/4);
  function norm(xs,inward) {
    let carry=inward; const digits=[];
    for(const x of xs){digits.push((x+carry)%10);carry=Math.floor((x+carry)/10);}
    return {digits,carry};
  }
  function leftLow(t,j) {
    const r=leftRow(t),c=norm(r.concat(r),0).carry;
    return norm(r.slice(0,j%20),c).carry;
  }
  function leftHigh(t,j) {
    const r=leftRow(t),rev=r.slice().reverse();
    const c=norm(rev.concat(rev),0).carry;
    return norm(r.slice(j%20).reverse(),c).carry;
  }
  const leftHighDigit=(t,j)=>(getD(leftRow(t),j%20)+leftHigh(t,j+1))%10;
  function partialRaw(t,src,inward) {
    const low=norm(src,leftLow(t,cut(t))).digits;
    const high=norm(src.slice().reverse(),inward).digits.reverse();
    return src.map((_,i)=>getD(low,i)+(clock(t)===0?getD(high,i):
      i===0?leftHighDigit(t,cut(t)+19):getD(high,i-1)));
  }
  function partialEdge(t,src,dst,inward,raw) {
    const clauses={
      phase:t<240,nonempty:src.length>0,
      source_bounds:src.every(x=>Number.isSafeInteger(x)&&0<=x&&x<=18),
      target_bounds:dst.every(x=>Number.isSafeInteger(x)&&0<=x&&x<=18),
      inward_bound:inward<=1,
      exterior_high_exit:norm(src.slice().reverse(),inward).carry===leftHigh(t,cut(t)),
      moving_head:advance(t)!==1||getD(raw,0)===getD(leftRow((t+1)%240),cut(t)%20),
      exact_target:advance(t)===1?eq(raw.slice(1),dst):eq(raw,dst)
    };
    return {value:Object.values(clauses).every(Boolean),clauses};
  }
  function headDomain(t) {
    if(t%80===25)return [6,8];
    if(t%80===26)return [12,17];
    if(t%80===27)return [9,14];
    if(t%80===45)return [4,9];
    return [getD(leftRow(t),cut(t)%20)];
  }
  function oneGuard(s,q) {
    require(37<=s&&s<=45,"guard domain");
    const base=trimLast(q),prefix4=base.slice(0,4),head=getD(base,0),domain=headDomain(s);
    const head_ok=domain.includes(head);
    const restriction_terminal_ok=s!==45||input.terminal_domain45.some(p=>eq(prefix4,p));
    const excluded_prefix_ok=s!==45||!eq(prefix4,[4,5,10,9]);
    const target_terminal_ok=s!==45||input.terminal_domain45.some(p=>eq(prefix4,p));
    return {base,prefix4,head,domain,head_ok,restriction_terminal_ok,
      excluded_prefix_ok,target_terminal_ok,
      value:(head_ok&&(restriction_terminal_ok&&excluded_prefix_ok))&&target_terminal_ok};
  }
  require(input.terminal_domain45.length===97&&input.terminal_domain45.every(p=>p.length===4),"terminal domain shape");
  require(input.root_ancestry.length===224&&input.upstream_context_table.length===12,"new ancestry shape");
  const cache=new Map(),cacheSourceBits=new Map();
  for(const edge of input.old_cache.edges) {
    const source=input.old_cache.nodes[edge.source_id];
    require(source&&source.phase===edge.phase,"cache source");
    require(edge.eta===0||edge.eta===1,"cache inlet");
    const k=edge.phase+"|"+source.prefix.join(",")+"|"+edge.eta;
    require(!cache.has(k),"cache duplicate");cache.set(k,edge);
    const sk=edge.phase+"|"+source.prefix.join(",");
    cacheSourceBits.set(sk,(cacheSourceBits.get(sk)||0)|(1<<edge.eta));
  }
  require([...cacheSourceBits.values()].every(x=>x===3),"cache both inlets");
  const nodes=[],edges=[],nodeMap=new Map(),layers=[];
  for(let phase=36;phase<=45;phase++)layers.push({phase,node_ids:[]});
  let retainedBytes=16384+JSON.stringify(input.root_ancestry).length+JSON.stringify(input.upstream_context_table).length+JSON.stringify(input.provenance).length,completedPairs=0,newPairs=0,cachedPairs=0;
  let status="COMPLETE",stopReason=null;
  function addNode(phase,prefix,contexts) {
    const k=phase+"|"+prefix.join(",");let id=nodeMap.get(k);
    if(id===undefined) {
      require(nodes.length<limits.max_nodes,"theoretical node bound");
      id=nodes.length;const node={id,phase,prefix:prefix.slice(),context_ids:[]};
      nodes.push(node);nodeMap.set(k,id);layers[phase-36].node_ids.push(id);
      retainedBytes+=JSON.stringify(node).length+64;
    }
    const node=nodes[id];
    for(const r of contexts)if(!node.context_ids.includes(r)){node.context_ids.push(r);retainedBytes+=16;}
    node.context_ids.sort((a,b)=>a-b);return id;
  }
  const root_ids=[];
  for(let r=0;r<224;r++) {
    const q=input.roots[r];
    require(q.length===10&&q.every(x=>Number.isSafeInteger(x)&&0<=x&&x<=18),"root literal domain");
    const ancestry=input.root_ancestry[r];
    require(ancestry.root===r&&ancestry.phase===36&&eq(ancestry.prefix,q)&&
      Number.isSafeInteger(ancestry.original_node_id)&&ancestry.original_context_ids.length>0&&
      ancestry.original_context_ids.every(c=>Number.isSafeInteger(c)&&0<=c&&c<12),"new original ancestry");
    const id=addNode(36,q,[r]);require(id===r,"distinct root literals");root_ids.push(id);
  }
  work: for(let phase=36;phase<=44;phase++) {
    for(const sourceId of layers[phase-36].node_ids) {
      const source=nodes[sourceId];
      require(source.prefix.length===input.scope.widths[phase-36],"source depth");
      for(const inward of [0,1]) {
        if(Date.now()-started>=limits.wall_ms){status="WALL_LIMIT_PARTIAL";stopReason={phase,source_id:sourceId,inward};break work;}
        if(retainedBytes>=limits.max_output_bytes-4194304){status="OUTPUT_LIMIT_PARTIAL";stopReason={phase,source_id:sourceId,inward};break work;}
        require(completedPairs<limits.max_bit_obligations,"theoretical pair bound");
        const cached=cache.get(phase+"|"+source.prefix.join(",")+"|"+inward);
        let raw,destination,physical,guard,origin;
        if(cached) {
          raw=cached.raw.slice();destination=cached.destination.slice();
          physical=cached.partial_edge;guard=cached.target_guard;
          origin={kind:"EXACT_SAVED_EDGE",result:input.provenance.old_cache,edge_id:cached.id};cachedPairs++;
        } else {
          raw=partialRaw(phase,source.prefix,inward);destination=raw.slice(advance(phase));
          physical=partialEdge(phase,source.prefix,destination,inward,raw);
          guard=oneGuard(phase+1,destination);origin={kind:"NEW_ORIGINAL_EDGE"};newPairs++;
        }
        require(destination.length===input.scope.widths[phase+1-36],"destination depth");
        const accepted=physical.value&&guard.value;
        const trace={id:edges.length,phase,source_id:sourceId,inward,raw,destination,
          partial_edge:physical,target_guard:guard,accepted,
          source_context_ids:source.context_ids.slice(),origin,target_id:null};
        if(accepted)trace.target_id=addNode(phase+1,destination,source.context_ids);
        const traceLength=JSON.stringify(trace).length;
        require(traceLength<8192,"bounded complete edge record");
        edges.push(trace);completedPairs++;retainedBytes+=traceLength+32;
      }
    }
  }
  const terminalIds=layers[9].node_ids.slice();
  const root_summaries=input.roots.map((prefix,root)=>{
    const terminal_ids=terminalIds.filter(id=>nodes[id].context_ids.includes(root));
    let last_phase=36;
    for(const n of nodes)if(n.context_ids.includes(root))last_phase=Math.max(last_phase,n.phase);
    return {root,prefix,original_node_id:input.root_ancestry[root].original_node_id,
      original_context_ids:input.root_ancestry[root].original_context_ids.slice(),
      terminal_ids,last_phase,status:status!=="COMPLETE"?"UNKNOWN_PARTIAL":terminal_ids.length?"SURVIVES_THROUGH45":"DEAD_BEFORE45"};
  });
  const result={schema:"p196-remaining224-heads36-through45-result-v1",status,scope:input.scope,
    limits,provenance:input.provenance,root_ancestry:input.root_ancestry,
    upstream_context_table:input.upstream_context_table,nodes,edges,layers,root_ids,root_summaries,
    counts:{nodes:nodes.length,completed_pairs:completedPairs,new_original_pairs:newPairs,
      copied_cache_pairs:cachedPairs,accepted:edges.filter(e=>e.accepted).length,
      rejected:edges.filter(e=>!e.accepted).length,terminals:terminalIds.length,
      live_roots:root_summaries.filter(r=>r.status==="SURVIVES_THROUGH45").length,
      dead_roots:root_summaries.filter(r=>r.status==="DEAD_BEFORE45").length},
    elapsed_ms:Date.now()-started,retained_byte_upper_bound:retainedBytes,stop_reason:stopReason,
    qualifications:{physical:"Complete partialEdgeB; both actual-inlet alternatives retained at every completed source.",
      guard:"Exact lateOneGuard on phases37..45, equal to full oneGuard on this range; retains both phase45 terminal-domain tests and exclusion [4,5,10,9]. No provider filter.",
      cache:"Only exact phase/source-prefix/inlet matches copy saved physical and guard records. Old ancestry is not copied. No cached edge is reevaluated.",
      terminal:"Every phase45 prefix retained. New root/ancestry records are preserved independently of old51 cached contexts. No provider membership or actual-cap existence asserted.",
      native:"NOT_INVOKED",old_query_replays:0}};
  require(JSON.stringify(result).length<=limits.max_output_bytes,"retained output bound");
  return result;
}


function remaining7Depth6Phase53Through73(input, cache, retain, absoluteDeadline) {
  "use strict";
  const started=Date.now(),limits=input.limits;
  const fail=message=>{throw new Error(message);};
  const ck=(value,message)=>{if(!value)fail(message);};
  ck(typeof retain==="function" && Number.isSafeInteger(absoluteDeadline),"RETENTION_AND_DEADLINE_REQUIRED");
  const deadline=Math.min(absoluteDeadline,started+limits.wall_ms);
  const checkTime=()=>ck(Date.now()<=deadline,"WALL_LIMIT");
  ck(input.schema==="p196-remaining7-depth6-phase53-through73-input-v1" &&
    input.source_phase===53 && input.terminal_phase===73 &&
    limits.wall_ms===45000 && limits.max_nodes===30000 &&
    limits.max_bit_obligations===60000 && limits.max_physical_records===60000 &&
    limits.max_group_witnesses===133 && limits.max_context_witnesses===1368 &&
    limits.max_output_bytes===134217728 && limits.max_prior_records===0,"SCOPE_MISMATCH");
  ck(input.roots.length===133 && input.context_table.length===1368 && input.predecessor_roots.length===7 &&
    input.left_rows.length===8 && input.left_rows.every(r=>r.length===20 &&
      r.every(x=>Number.isSafeInteger(x)&&0<=x&&x<=18)),"INPUT_SHAPE");
  const expectedProvenance={
    "source_result": "a566831e744d573773e94e4c9522b799603c5294",
    "source_transport": "cf233b04d06e75be6d1c85d4e034e528c26a15a6",
    "source_execution": "61ffc16b17aefc12051e6acbdb6f820b3950bfbd",
    "source_input": "f090fabd808aa29397242c6299141840469b6357",
    "source_seven": "93a2c7bead9ab1750cedfd781c070fc16ca97a7c",
    "canonical_entry": "2229262c365c2b7058ca1c7b61561565f46a6c2d",
    "finite97_peer": "b8cc8b496b0f4f67a75546058624987460f54a6f",
    "depth6_support": "4d06117f456a41221d915c4bf5186c3519e4f28d",
    "depth6_defs": "cf22cacde72c8ccbaa4a9e5894f9739dfc97961f",
    "depth6_consumer": "b467a097d4e9c33eacedd224f28217baee84a664",
    "depth6_source_peer": "03ec64de8ecf896b3aa964787df6d1aeb1ee2874",
    "actual_carry_guards": "54a0d2fcde031876937696a7524349d4eb8a1d3b",
    "carry_guard_peer": "d547db13a43fd4fec1c5f4361f8b3d188cab391d",
    "late_transport": "38c226ac2c25589206660c9cc8fd6ff851f64afc",
    "cache_audit": "ef5d9968cf9fa9cdbe8a1765e63e0206e6ded135",
    "cache_audit_handoff": "160da955d08b091fd9a06568d34c4bb5d04bdd53",
    "original97_program": "26a3eeb5a7023959dede252cb0c1f63bcc50aaa4",
    "original97_driver": "3cb15369a790ac5f391b7131b2cd06489de61ec3"
  };
  ck(Object.keys(input.provenance).length===Object.keys(expectedProvenance).length &&
    Object.entries(expectedProvenance).every(([key,value])=>input.provenance[key]===value),
    "EXACT_SAVED_PROVENANCE");
  const jsonEqual=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
  const predecessorIds=[74,75,79,80,93,94,95];
  const predecessorNodes=[2087,2088,2092,2093,2189,2190,2191];
  const ownedIncidences=new Set(),parentPairs=new Set(),rootKeys=new Set();
  input.predecessor_roots.forEach((r,i)=>{
    ck(r.id===predecessorIds[i] && r.source_terminal53_node_id===predecessorNodes[i] &&
      r.prefix.length===5 && r.prefix.every(x=>Number.isSafeInteger(x)&&0<=x&&x<=18) &&
      r.context_ids.length===(i<4?9:12) && r.source_context_ids.length===r.context_ids.length,
      "PREDECESSOR_ROOT_SHAPE");
  });
  input.roots.forEach((r,i)=>{
    const group=Math.floor(i/19),x=i%19,prior=input.predecessor_roots[group];
    ck(r.id===i && r.predecessor_root_id===prior.id &&
      r.source_terminal53_node_id===prior.source_terminal53_node_id &&
      r.sixth_coefficient===x && jsonEqual(r.fifth_prefix,prior.prefix) &&
      jsonEqual(r.prefix,prior.prefix.concat([x])) && r.prefix.length===6 &&
      r.prefix.every(v=>Number.isSafeInteger(v)&&0<=v&&v<=18) &&
      r.context_ids.length===prior.context_ids.length &&
      jsonEqual(r.source_context_ids,prior.context_ids) &&
      !rootKeys.has(r.prefix.join(",")),"ROOT_SHAPE");
    r.context_ids.forEach((cid,j)=>{
      const c=input.context_table[cid],oldId=prior.context_ids[j],pair=i+"|"+oldId;
      ck(Number.isSafeInteger(cid)&&0<=cid&&cid<1368&&!ownedIncidences.has(cid) &&
        c.id===cid && c.root===i && c.predecessor_root_id===prior.id &&
        c.source_terminal53_node_id===r.source_terminal53_node_id && c.sixth_coefficient===x &&
        c.source_context_id===oldId && Number.isSafeInteger(oldId)&&0<=oldId&&oldId<1029 &&
        c.source_binding.id===oldId && c.source_binding.root===prior.id &&
        c.source_binding.source_terminal53_node_id===r.source_terminal53_node_id &&
        c.source_binding.source_context_id===prior.source_context_ids[j] &&
        !parentPairs.has(pair),"EXACT_PREDECESSOR_PARENT_INCIDENCE");
      ownedIncidences.add(cid);parentPairs.add(pair);
    });
    rootKeys.add(r.prefix.join(","));
  });
  ck(ownedIncidences.size===1368 && parentPairs.size===1368,"ROOT_GROUPS_EXACTLY_PARTITION_PARENT_INCIDENCES");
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
  // Only the established actual headDomain is used after53.
  const headGuardParts=(t,q)=>{
    ck(54<=t && t<=73,"GUARD_OUTSIDE_FROZEN_PHASES");
    const head=getD(q,0),domain=headDomain(t);
    return {head,domain,value:domain.includes(head)};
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
  const depth=s=>14-div(s-21,4);
  const physicalKey=(s,p,c)=>s+"|"+p.join(",")+"|"+c;
  const stateKey=(s,p,h)=>s+"|"+p.join(",")+"|"+(h===null?"-":h.z+","+h.u);
  ck(cache.schema==="p196-depth6-compatible-physical-cache-v1" &&
    cache.audit===input.provenance.cache_audit &&
    Array.isArray(cache.source_results)&&cache.source_results.length===0 &&
    cache.record_count===0 && cache.records.length===0,"CACHE_SCOPE");
  const oldCache=new Map();
  // A nonempty cache requires a new independently reviewed immutable packet.
  checkTime();
  const depth3Of5=(q,c)=>div(getD(q,3)+div(getD(q,4)+c,10),10);
  const inward5Of6=(q,c)=>div(getD(q,5)+c,10);
  const depth3Of6=(q,c)=>depth3Of5(q.slice(0,5),inward5Of6(q,c));
  const sourceInlet53B=(q,c)=>(getD(q,2)!==4||depth3Of5(q,c)===1) &&
    (getD(q,2)!==7||depth3Of5(q,c)===0);
  const sourceInlet6B=(q,c)=>sourceInlet53B(q.slice(0,5),inward5Of6(q,c));
  const history55B=(z,u,v)=>(z!==4||v===0)&&(z!==5||v===u)&&(z!==7||v===1);
  const history56B=(z,u,w)=>z!==5||u!==1||w===0;
  const sourceGuard=(node,eta)=>{
    if(node.phase===53){
      const z=getD(node.prefix,2),u=depth3Of6(node.prefix,eta);
      return {kind:"SOURCE53",z,u,value:sourceInlet6B(node.prefix,eta)};
    }
    if(node.phase===54){
      ck(node.history!==null,"MISSING_HISTORY54");
      return {kind:"UNRESTRICTED54",z:node.history.z,u:node.history.u,value:true};
    }
    if(node.phase===55){
      ck(node.history!==null,"MISSING_HISTORY55");
      const {z,u}=node.history,v=depth3Of6(node.prefix,eta);
      return {kind:"HISTORY55",z,u,v,value:history55B(z,u,v)};
    }
    if(node.phase===56){
      ck(node.history!==null,"MISSING_HISTORY56");
      const {z,u}=node.history,w=depth3Of6(node.prefix,eta);
      return {kind:"HISTORY56",z,u,w,value:history56B(z,u,w)};
    }
    ck(node.phase>=57&&node.history===null,"HISTORY_NOT_FORGOTTEN_AT57");
    return {kind:"AFTER_WINDOW",value:true};
  };
  const nodes=[],edges=[],physical_records=[],layers=[],physicalMemo=new Map();
  const rootLast=input.roots.map(()=>53);
  let current=new Map(),next=null,attempted=0,complete=false,failure=null,cursor=null;
  let newPhysical=0,oldPhysical=0,sharedPhysical=0,pendingPhysical=null;
  let accounted=JSON.stringify(input.roots).length+JSON.stringify(input.context_table).length+
    JSON.stringify(input.provenance).length+65536;
  const reserve=bytes=>ck(accounted+bytes<=limits.max_output_bytes-4194304,"RETAINED_OUTPUT_LIMIT");
  const charge=bytes=>{reserve(bytes);accounted+=bytes;};
  for(const root of input.roots){
    charge(1024);
    const node={id:nodes.length,phase:53,prefix:root.prefix.slice(),history:null,
      roots:new Set([root.id]),incoming:[]};
    nodes.push(node);current.set(stateKey(53,node.prefix,null),node);
  }
  layers.push({phase:53,node_ids:[...current.values()].map(n=>n.id)});
  const getPhysical=(s,src,eta)=>{
    const key=physicalKey(s,src,eta),seen=physicalMemo.get(key);
    if(seen!==undefined){sharedPhysical++;return physical_records[seen];}
    ck(physical_records.length<limits.max_physical_records,"PHYSICAL_RECORD_LIMIT");
    reserve(8192);
    const old=oldCache.get(key);
    let record;
    if(old){
      record={id:physical_records.length,key,phase:s,source_prefix:src.slice(),eta,
        raw:old.raw,destination:old.destination,partial_edge:old.partial_edge,target_guard:old.target_guard,
        origin:{kind:"SAVED_COMPATIBLE",record_id:old.id,...old.origin}};
    }else{
      const raw=partialRaw(s,src,eta),dst=raw.slice(advance(s));
      record={id:physical_records.length,key,phase:s,source_prefix:src.slice(),eta,
        raw,destination:dst,partial_edge:partialEdgeParts(s,src,dst,eta,raw),
        target_guard:headGuardParts(s+1,dst),origin:{kind:"NEW_PHYSICAL_EVALUATION"}};
    }
    pendingPhysical=record;
    const size=JSON.stringify(record).length+1;
    ck(size<=8192,"PHYSICAL_RECORD_SIZE");
    charge(size);physical_records.push(record);physicalMemo.set(key,record.id);
    if(old)oldPhysical++;else newPhysical++;
    pendingPhysical=null;
    return record;
  };
  try {
    for(let s=53;s<73;s++){
      checkTime();next=new Map();
      for(const node of current.values()){
        ck(node.phase===s && node.prefix.length===depth(s),"NATURAL_DEPTH");
        for(const eta of [0,1]){
          cursor={phase:s,source_id:node.id,eta,stage:"BEFORE_OBLIGATION"};
          checkTime();ck(attempted<limits.max_bit_obligations,"EDGE_LIMIT");
          attempted++;cursor.stage="ENTERED_OBLIGATION";
          const physical=getPhysical(s,node.prefix,eta);
          cursor.stage="PHYSICAL_RECORD_RETAINED";
          ck(physical.destination.length===depth(s+1),"TARGET_NATURAL_DEPTH");
          const gate=sourceGuard(node,eta);
          const carried=physical.partial_edge.value&&physical.target_guard.value&&gate.value;
          const history=s===53?{z:gate.z,u:gate.u}:s<56?node.history:null;
          const key=stateKey(s+1,physical.destination,history);
          let target=carried?next.get(key):null;
          const creates=carried&&!target;
          if(creates)ck(nodes.length<limits.max_nodes,"NODE_LIMIT");
          const edge={id:edges.length,phase:s,source_id:node.id,eta,
            physical_record_id:physical.id,source_guard:gate,
            carried_all_source_roots:carried,target_id:carried?(target?target.id:nodes.length):null};
          const edgeBytes=JSON.stringify(edge).length+1;
          ck(edgeBytes<=8192,"EDGE_RECORD_SIZE");
          charge(edgeBytes+(creates?1024:0));
          if(creates){
            target={id:nodes.length,phase:s+1,prefix:physical.destination.slice(),history,
              roots:new Set(),incoming:[]};
            nodes.push(target);next.set(key,target);
          }
          if(carried){
            for(const rootId of node.roots){target.roots.add(rootId);rootLast[rootId]=Math.max(rootLast[rootId],s+1);}
            target.incoming.push(edge.id);
          }
          edges.push(edge);cursor.stage="COMPLETE_OBLIGATION";
        }
      }
      current=next;next=null;
      layers.push({phase:s+1,node_ids:[...current.values()].map(n=>n.id)});
    }
    checkTime();
    ck(layers.length===21 && edges.length===attempted &&
      edges.length===2*nodes.filter(n=>n.phase<73).length,"BOTH_BITS_COMPLETE");
    ck(newPhysical+oldPhysical===physical_records.length &&
      physical_records.length+sharedPhysical===edges.length,"EXACT_PHYSICAL_REUSE_ACCOUNTING");
    complete=true;
  }catch(error){failure=String(error?.message||error);}
  const terminalNodes=nodes.filter(n=>n.phase===73),witnesses=[];
  let logicalWitnesses=0;
  try {
    for(const terminal of terminalNodes)for(const rootId of [...terminal.roots].sort((a,b)=>a-b)){
      checkTime();
      ck(witnesses.length<limits.max_group_witnesses,"GROUP_WITNESS_LIMIT");
      const root=input.roots[rootId],path=[];let node=terminal;
      while(node.phase>53){
        const edgeId=node.incoming.find(id=>edges[id].carried_all_source_roots&&
          nodes[edges[id].source_id].roots.has(rootId));
        ck(edgeId!==undefined,"WITNESS_PREDECESSOR_MISSING");
        const edge=edges[edgeId];path.push(edgeId);node=nodes[edge.source_id];
      }
      path.reverse();
      ck(path.length===20 && node.id===root.id && equal(node.prefix,root.prefix),"WITNESS_ROOT_IDENTITY");
      ck(logicalWitnesses+root.context_ids.length<=limits.max_context_witnesses,"CONTEXT_WITNESS_LIMIT");
      const witness={id:witnesses.length,root:rootId,terminal_id:terminal.id,terminal_prefix:terminal.prefix,
        edge_ids:path,parent_incidence_ids:root.context_ids.slice(),
        source_terminal53_node_id:root.source_terminal53_node_id,
        predecessor_root_id:root.predecessor_root_id,sixth_coefficient:root.sixth_coefficient};
      charge(JSON.stringify(witness).length+1);witnesses.push(witness);
      logicalWitnesses+=root.context_ids.length;
    }
  }catch(error){complete=false;failure=failure||String(error?.message||error);}
  const serialNodes=nodes.map(n=>({id:n.id,phase:n.phase,prefix:n.prefix,history:n.history,
    root_ids:[...n.roots].sort((a,b)=>a-b)}));
  const summaries=input.roots.map(root=>{
    const terminal_ids=terminalNodes.filter(n=>n.roots.has(root.id)).map(n=>n.id);
    return {root:root.id,source_terminal53_node_id:root.source_terminal53_node_id,
      predecessor_root_id:root.predecessor_root_id,sixth_coefficient:root.sixth_coefficient,
      prefix:root.prefix,parent_incidence_ids:root.context_ids,
      status:complete?(terminal_ids.length?"SURVIVES_THROUGH73":"DEAD_BY73"):"UNKNOWN_PARTIAL",
      last_reachable_phase:rootLast[root.id],terminal_ids};
  });
  const result={schema:"p196-remaining7-depth6-phase53-through73-result-v1",
    status:complete?"COMPLETE":"PARTIAL_UNRESOLVED",
    scope:{source_phase:53,terminal_phase:73,roots:133,linked_parent_incidences:1368,
      source_depth:6,terminal_depth:1,depth_schedule:Array.from({length:21},(_,i)=>depth(i+53)),
      inlets:[0,1],history_sources:[53,55,56],history_forgotten_at:57,limits},
    counts:{contextual_nodes:nodes.length,bit_obligations_attempted:attempted,
      bit_obligations_completed:edges.length,unique_physical_records:physical_records.length,
      new_physical_evaluations:newPhysical,saved_compatible_records:oldPhysical,
      repeated_physical_context_uses:sharedPhysical,
      carried_edges:edges.filter(e=>e.target_id!==null).length,terminal_nodes:terminalNodes.length,
      surviving_roots:complete?summaries.filter(r=>r.terminal_ids.length).length:null,
      dead_roots:complete?summaries.filter(r=>!r.terminal_ids.length).length:null,
      terminal_root_witnesses:witnesses.length,terminal_parent_incidence_witnesses:logicalWitnesses},
    progress:{last_complete_phase:layers[layers.length-1].phase,cursor,
      pending_layer:next?[...next.values()].map(n=>n.id):[],failure,
      pending_physical_record:pendingPhysical,accounted_retained_bytes:accounted},
    provenance:input.provenance,predecessor_roots:input.predecessor_roots,
    root_context_groups:input.roots,context_table:input.context_table,
    layers,nodes:serialNodes,physical_records,edges,root_summaries:summaries,witnesses,
    qualification:{
      coverage:"On COMPLETE only, every reachable contextual source has both inlet obligations. Every accepted edge carries every source root group.",
      parents:"Root groups exactly partition1368 new incidences, representing all72 saved predecessor97 parent incidences crossed with19 sixth coefficients. Expand root IDs through the exact root_context_groups/context_table; no old terminal69 path is fixed or omitted.",
      cache:"The audited compatible prior cache is empty. New exact phase/full-prefix/inlet physical and target-head payloads are memoized across histories. Old feasibility labels, ancestry, temporal guards and raw-only local80 data are never copied.",
      early_history:"At53 z/u are derived from the six-cell source and its own depth6 inlet. H3=(q3+(q4+(q5+c6)/10)/10)/10 at53,55,56. History uses the original z/u, is checked before the56 crop, and is forgotten only at57.",
      certificate:"The exact windowClaim6 covers all four actual depth6 inlets at53..56; Certificate6.nextSteps and full late head guards cover57..72. A concrete finite instance and native verification remain pending.",
      terminal:"Every phase73 survivor remains unresolved beyond73.",
      partial:"Any bounded stop leaves every root UNKNOWN_PARTIAL and retains completed nodes, physical records, edges and available witnesses.",
      native:"NOT_INVOKED",old_queries:"NOT_REPLAYED",old_shorter4238:"CONSUMED_OUTCOME_UNOBSERVED_UNTOUCHED"}};
  retain({stage:"PRE_SERIALIZATION",result,text:null});
  let text=null,finalization_failure=null;
  try{
    text=JSON.stringify(result)+"\n";retain({stage:"SERIALIZED_CANDIDATE",result,text});
    ck(!/[^\x00-\x7f]/.test(text),"NON_ASCII_OUTPUT");
    ck(text.length<=limits.max_output_bytes,"OUTPUT_LIMIT");
    checkTime();
  }catch(error){finalization_failure=String(error?.message||error);}
  return {result,text,elapsed_ms:Date.now()-started,
    adoptable:complete&&finalization_failure===null,finalization_failure};
}

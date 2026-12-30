function remaining97Phase53Through69(input, cache, retain, absoluteDeadline) {
  "use strict";
  const started=Date.now(),limits=input.limits;
  const fail=message=>{throw new Error(message);};
  const ck=(value,message)=>{if(!value)fail(message);};
  ck(typeof retain==="function" && Number.isSafeInteger(absoluteDeadline),"RETENTION_AND_DEADLINE_REQUIRED");
  const deadline=Math.min(absoluteDeadline,started+limits.wall_ms);
  const checkTime=()=>ck(Date.now()<=deadline,"WALL_LIMIT");
  ck(input.schema==="p196-late97-phase53-through69-input-v1" &&
    input.source_phase===53 && input.terminal_phase===69 &&
    limits.wall_ms===45000 && limits.max_nodes===30000 &&
    limits.max_bit_obligations===60000 && limits.max_physical_records===60000 &&
    limits.max_group_witnesses===97 && limits.max_context_witnesses===1029 &&
    limits.max_output_bytes===134217728 && limits.max_prior_records===7454,"SCOPE_MISMATCH");
  ck(input.roots.length===97 && input.context_table.length===1029 &&
    input.left_rows.length===8 && input.left_rows.every(r=>r.length===20 &&
      r.every(x=>Number.isSafeInteger(x)&&0<=x&&x<=18)),"INPUT_SHAPE");
  ck(input.provenance.source_result==="2873f4afeeb4c9e64e2f8bcabc68dc577f2a6680" &&
    input.provenance.source_transport==="799fb5c1a6590afbba7fe778f5eb0827cea95d65" &&
    input.provenance.retained53_source==="696e623845cd48e605097f8059f4318c9270434a" &&
    input.provenance.actual_carry_guards==="54a0d2fcde031876937696a7524349d4eb8a1d3b" &&
    input.provenance.carry_guard_peer==="d547db13a43fd4fec1c5f4361f8b3d188cab391d" &&
    input.provenance.late_transport==="38c226ac2c25589206660c9cc8fd6ff851f64afc" &&
    input.provenance.prior_result==="7398f0e7755e93bb0fb54345e3b930c51f8f0b9f" &&
    input.provenance.prior_transport==="02db4bec32167e96845bc9be11cbb45bbc46b44a",
    "EXACT_SAVED_PROVENANCE");
  const ownedIncidences=new Set(),parentPairs=new Set(),rootKeys=new Set();
  input.roots.forEach((r,i)=>{
    ck(r.id===i && Number.isSafeInteger(r.source_terminal53_node_id) &&
      1993<=r.source_terminal53_node_id && r.source_terminal53_node_id<2207 &&
      r.prefix.length===5 && r.prefix.every(x=>Number.isSafeInteger(x)&&0<=x&&x<=18) &&
      [4,5,7].includes(r.prefix[2]) && r.context_ids.length>0 &&
      r.context_ids.length===r.source_context_ids.length &&
      !rootKeys.has(r.prefix.join(",")),"ROOT_SHAPE");
    r.context_ids.forEach((cid,j)=>{
      const c=input.context_table[cid],pair=r.source_terminal53_node_id+"|"+r.source_context_ids[j];
      ck(Number.isSafeInteger(cid)&&0<=cid&&cid<1029&&!ownedIncidences.has(cid) &&
        c.id===cid && c.root===i && c.source_terminal53_node_id===r.source_terminal53_node_id &&
        c.source_context_id===r.source_context_ids[j] &&
        Number.isSafeInteger(c.source_context_id)&&0<=c.source_context_id&&c.source_context_id<338 &&
        Number.isSafeInteger(c.source_witness_index)&&0<=c.source_witness_index&&c.source_witness_index<3511 &&
        c.source_binding.id===c.source_context_id &&
        Number.isSafeInteger(c.source_binding.root)&&0<=c.source_binding.root&&c.source_binding.root<87 &&
        !parentPairs.has(pair),"EXACT_PARENT_INCIDENCE");
      ownedIncidences.add(cid);parentPairs.add(pair);
    });
    rootKeys.add(r.prefix.join(","));
  });
  ck(ownedIncidences.size===1029 && parentPairs.size===1029,"ROOT_GROUPS_EXACTLY_PARTITION_PARENT_INCIDENCES");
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
    ck(54<=t && t<=69,"GUARD_OUTSIDE_FROZEN_PHASES");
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
  const depth=s=>13-div(s-21,4);
  const physicalKey=(s,p,c)=>s+"|"+p.join(",")+"|"+c;
  const stateKey=(s,p,h)=>s+"|"+p.join(",")+"|"+(h===null?"-":h.z+","+h.u);
  ck(cache.schema==="p196-late97-old162-physical-cache-v1" &&
    cache.source_result===input.provenance.prior_result &&
    cache.record_count===7454 && cache.records.length===7454,"CACHE_SCOPE");
  const oldCache=new Map();
  cache.records.forEach((r,i)=>{
    ck(r.id===i && Number.isSafeInteger(r.phase)&&53<=r.phase&&r.phase<=68 &&
      (r.eta===0||r.eta===1) && r.source_prefix.length===depth(r.phase) &&
      r.source_prefix.every(x=>Number.isSafeInteger(x)&&0<=x&&x<=18) &&
      r.key===physicalKey(r.phase,r.source_prefix,r.eta) && !oldCache.has(r.key) &&
      Array.isArray(r.raw)&&Array.isArray(r.destination) &&
      typeof r.partial_edge?.value==="boolean" && typeof r.target_guard?.value==="boolean" &&
      r.origin.result===input.provenance.prior_result && r.origin.edge_id===i,
      "EXACT_COMPLETE_CACHE_RECORD");
    oldCache.set(r.key,r);
  });
  checkTime();
  const depth3Of5=(q,c)=>div(getD(q,3)+div(getD(q,4)+c,10),10);
  const sourceInlet53B=(q,c)=>(getD(q,2)!==4||depth3Of5(q,c)===1) &&
    (getD(q,2)!==7||depth3Of5(q,c)===0);
  const history55B=(z,u,v)=>(z!==4||v===0)&&(z!==5||v===u)&&(z!==7||v===1);
  const history56B=(z,u,w)=>z!==5||u!==1||w===0;
  const sourceGuard=(node,eta)=>{
    if(node.phase===53){
      const z=getD(node.prefix,2),u=depth3Of5(node.prefix,eta);
      return {kind:"SOURCE53",z,u,value:sourceInlet53B(node.prefix,eta)};
    }
    if(node.phase===54){
      ck(node.history!==null,"MISSING_HISTORY54");
      return {kind:"UNRESTRICTED54",z:node.history.z,u:node.history.u,value:true};
    }
    if(node.phase===55){
      ck(node.history!==null,"MISSING_HISTORY55");
      const {z,u}=node.history,v=depth3Of5(node.prefix,eta);
      return {kind:"HISTORY55",z,u,v,value:history55B(z,u,v)};
    }
    if(node.phase===56){
      ck(node.history!==null,"MISSING_HISTORY56");
      const {z,u}=node.history,w=depth3Of5(node.prefix,eta);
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
    charge(512);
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
        origin:{kind:"SAVED_OLD162",record_id:old.id,...old.origin}};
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
    for(let s=53;s<69;s++){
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
          charge(edgeBytes+(creates?512:0));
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
    ck(layers.length===17 && edges.length===attempted &&
      edges.length===2*nodes.filter(n=>n.phase<69).length,"BOTH_BITS_COMPLETE");
    ck(newPhysical+oldPhysical===physical_records.length &&
      physical_records.length+sharedPhysical===edges.length,"EXACT_PHYSICAL_REUSE_ACCOUNTING");
    complete=true;
  }catch(error){failure=String(error?.message||error);}
  const terminalNodes=nodes.filter(n=>n.phase===69),witnesses=[];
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
      ck(path.length===16 && node.id===root.id && equal(node.prefix,root.prefix),"WITNESS_ROOT_IDENTITY");
      ck(logicalWitnesses+root.context_ids.length<=limits.max_context_witnesses,"CONTEXT_WITNESS_LIMIT");
      const witness={id:witnesses.length,root:rootId,terminal_id:terminal.id,terminal_prefix:terminal.prefix,
        edge_ids:path,parent_incidence_ids:root.context_ids.slice(),
        source_terminal53_node_id:root.source_terminal53_node_id};
      charge(JSON.stringify(witness).length+1);witnesses.push(witness);
      logicalWitnesses+=root.context_ids.length;
    }
  }catch(error){complete=false;failure=failure||String(error?.message||error);}
  const serialNodes=nodes.map(n=>({id:n.id,phase:n.phase,prefix:n.prefix,history:n.history,
    root_ids:[...n.roots].sort((a,b)=>a-b)}));
  const summaries=input.roots.map(root=>{
    const terminal_ids=terminalNodes.filter(n=>n.roots.has(root.id)).map(n=>n.id);
    return {root:root.id,source_terminal53_node_id:root.source_terminal53_node_id,
      prefix:root.prefix,parent_incidence_ids:root.context_ids,
      status:complete?(terminal_ids.length?"SURVIVES_THROUGH69":"DEAD_BY69"):"UNKNOWN_PARTIAL",
      last_reachable_phase:rootLast[root.id],terminal_ids};
  });
  const result={schema:"p196-late97-phase53-through69-result-v1",
    status:complete?"COMPLETE":"PARTIAL_UNRESOLVED",
    scope:{source_phase:53,terminal_phase:69,roots:97,linked_parent_incidences:1029,
      inlets:[0,1],history_sources:[53,55,56],history_forgotten_at:57,limits},
    counts:{contextual_nodes:nodes.length,bit_obligations_attempted:attempted,
      bit_obligations_completed:edges.length,unique_physical_records:physical_records.length,
      new_physical_evaluations:newPhysical,saved_old162_records:oldPhysical,
      repeated_physical_context_uses:sharedPhysical,
      carried_edges:edges.filter(e=>e.target_id!==null).length,terminal_nodes:terminalNodes.length,
      surviving_roots:complete?summaries.filter(r=>r.terminal_ids.length).length:null,
      dead_roots:complete?summaries.filter(r=>!r.terminal_ids.length).length:null,
      terminal_root_witnesses:witnesses.length,terminal_parent_incidence_witnesses:logicalWitnesses},
    progress:{last_complete_phase:layers[layers.length-1].phase,cursor,
      pending_layer:next?[...next.values()].map(n=>n.id):[],failure,
      pending_physical_record:pendingPhysical,accounted_retained_bytes:accounted},
    provenance:input.provenance,root_context_groups:input.roots,context_table:input.context_table,
    layers,nodes:serialNodes,physical_records,edges,root_summaries:summaries,witnesses,
    qualification:{
      coverage:"On COMPLETE only, every reachable contextual source has both inlet obligations. Every accepted edge carries every source root group.",
      parents:"Root groups exactly partition the1029 saved parent incidences. Expand a node root_id or witness parent_incidence_ids through the unchanged context_table; no old parent path is fixed or omitted.",
      cache:"Only exact phase/prefix/inlet physical and target-head-guard payloads are copied. New physical payloads are memoized across histories. Old feasibility labels, context propagation and temporal guard results are never copied.",
      early_history:"At53 z/u are derived from the current source and chosen depth5 inlet. At55/56 the current depth3 port uses that source's own depth5 inlet. History is checked before the56 crop and forgotten only at57.",
      certificate:"A four-inlet finite window obligation covers53..56; ordinary LatePrefixTransport and full head guards cover57..68. A finite instance and native verification remain pending.",
      terminal:"Every phase69 survivor remains unresolved beyond69.",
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

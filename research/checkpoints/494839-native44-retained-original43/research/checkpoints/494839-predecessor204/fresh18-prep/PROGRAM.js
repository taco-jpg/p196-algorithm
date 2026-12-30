function fresh18Phase53Through69(input,prior,retain){
  "use strict";
  const started=Date.now(),limits=input.limits;
  const fail=message=>{throw new Error(message);};
  const ck=(value,message)=>{if(!value)fail(message);};
  const checkTime=()=>ck(Date.now()-started<=limits.wall_ms,"WALL_LIMIT");
  ck(typeof retain==="function","RETENTION_CALLBACK_REQUIRED");
  ck(input.schema==="p196-fresh18-phase53-through69-input-v1" &&
    input.source_phase===53 && input.terminal_phase===69 &&
    limits.wall_ms===15000 && limits.max_nodes===30000 &&
    limits.max_bit_obligations===60000 && limits.max_context_witnesses===50000 &&
    limits.max_output_bytes===134217728 && limits.max_prior_records===7454,"SCOPE_MISMATCH");
  ck(input.roots.length===18 && input.context_table.length===62 &&
    input.left_rows.length===8 && input.left_rows.every(r=>r.length===20 &&
      r.every(x=>Number.isSafeInteger(x)&&0<=x&&x<=18)),"INPUT_SHAPE");
  ck(input.provenance.source_data.git_blob==="c6571bce4b333d3ddb343b3a9dcd8a8d52ec437a" &&
    input.provenance.source_lookup.git_blob==="8a8a22dde9a96ee466dc3841eef2dd6c133f29ef" &&
    input.provenance.late_data.git_blob==="7398f0e7755e93bb0fb54345e3b930c51f8f0b9f" &&
    input.provenance.late_input.git_blob==="e0a80ea94ed94ab58d19b5e95cbdd0c763084dcf" &&
    input.provenance.late_transport.git_blob==="38c226ac2c25589206660c9cc8fd6ff851f64afc",
    "EXACT_FRESH_AND_SAVED_PROVENANCE");
  const rootKeys=new Set(),ownedContexts=new Set(),incidences=new Set();
  input.roots.forEach((r,i)=>{
    ck(r.id===i && Number.isSafeInteger(r.query_index) && 0<=r.query_index && r.query_index<44 &&
      (i===0 || input.roots[i-1].query_index<r.query_index) &&
      Number.isSafeInteger(r.source_node_id) && 1112<=r.source_node_id && r.source_node_id<1156 &&
      r.prefix.length===5 && r.prefix.every(x=>Number.isSafeInteger(x)&&0<=x&&x<=18) &&
      !rootKeys.has(r.prefix.join(",")) && r.context_ids.length>0,"ROOT_SHAPE");
    rootKeys.add(r.prefix.join(","));
    r.context_ids.forEach(id=>{
      const c=input.context_table[id];
      ck(c && c.id===id && c.root===i && c.source_lookup_query_index===r.query_index &&
        c.original_terminal53_node_id===r.source_node_id &&
        Number.isSafeInteger(c.original_fresh43_context_id) &&
        0<=c.original_fresh43_context_id && c.original_fresh43_context_id<102 &&
        c.original_binding.id===c.original_fresh43_context_id &&
        c.source_result===input.provenance.source_data.git_blob &&
        c.source_lookup===input.provenance.source_lookup.git_blob &&
        !ownedContexts.has(id) && !incidences.has(r.source_node_id+"|"+c.original_fresh43_context_id),
        "LINKED_FRESH_CONTEXT");
      ownedContexts.add(id);incidences.add(r.source_node_id+"|"+c.original_fresh43_context_id);
    });
  });
  ck(ownedContexts.size===62 && incidences.size===62 &&
    input.context_table.every((c,i)=>c.id===i&&ownedContexts.has(i)),"CONTEXT_COVER");
  ck(prior.schema==="p196-late162-frozen-bit-record-cache-v1" &&
    prior.source.git_blob===input.provenance.late_data.git_blob &&
    prior.source_input.git_blob===input.provenance.late_input.git_blob &&
    prior.record_count===7454 && prior.records.length===7454 &&
    prior.physical_evaluations===0 && prior.guard_evaluations===0,"FROZEN_RECORD_CACHE");
  const oldByKey=new Map();
  for(const r of prior.records){
    ck(r.key===r.phase+"|"+r.prefix.join(",")+"|"+r.eta &&
      Number.isSafeInteger(r.phase) && 53<=r.phase && r.phase<=68 &&
      (r.eta===0||r.eta===1) && !oldByKey.has(r.key) &&
      typeof r.partial_edge.value==="boolean" && typeof r.target_guard.value==="boolean",
      "FROZEN_RECORD_IDENTITY");
    oldByKey.set(r.key,r);
  }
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
  const nodeKey=(s,p)=>s+"|"+p.join(",");
  const nodes=[],edges=[],layers=[];
  let current=new Map(),next=null,attempted=0,enteredNew=0,completedNew=0,reused=0;
  let complete=false,failure=null,cursor=null;
  for(const root of input.roots){
    const n={id:nodes.length,phase:53,prefix:root.prefix.slice(),
      contexts:new Set(root.context_ids),witness:new Map(root.context_ids.map(c=>[c,[]]))};
    ck(!current.has(nodeKey(53,n.prefix)),"DUPLICATE_ROOT");
    nodes.push(n);current.set(nodeKey(53,n.prefix),n);
  }
  layers.push({phase:53,node_ids:[...current.values()].map(n=>n.id)});
  try {
    for(let s=53;s<69;s++){
      checkTime();next=new Map();
      for(const node of current.values()){
        ck(node.phase===s && node.prefix.length===depth(s),"NATURAL_DEPTH");
        const before=[...node.contexts].sort((a,b)=>a-b);
        for(const eta of [0,1]){
          cursor={phase:s,source_id:node.id,eta,stage:"BEFORE_OBLIGATION"};
          checkTime();
          ck(attempted<limits.max_bit_obligations,"EDGE_LIMIT");
          attempted++;cursor.stage="ENTERED_OBLIGATION";
          const recordKey=nodeKey(s,node.prefix)+"|"+eta,old=oldByKey.get(recordKey);
          let raw,dst,physical,guard,record_origin;
          if(old){
            raw=old.raw;dst=old.destination;physical=old.partial_edge;guard=old.target_guard;
            record_origin={kind:"SAVED_LATE162",result:prior.source.git_blob,
              edge_id:old.original_edge_id,source_id:old.original_source_id,key:recordKey};
            cursor.origin="SAVED_LATE162";reused++;
          }else{
            cursor.origin="NEW_FRESH18_EVALUATION";enteredNew++;
            raw=partialRaw(s,node.prefix,eta);dst=raw.slice(advance(s));
            physical=partialEdgeParts(s,node.prefix,dst,eta,raw);
            guard=headGuardParts(s+1,dst);completedNew++;
            record_origin={kind:"NEW_FRESH18_EVALUATION",key:recordKey};
          }
          ck(dst.length===depth(s+1),"TARGET_NATURAL_DEPTH");
          const carried=physical.value&&guard.value?before:[];
          const edgeId=edges.length;
          let target_id=null;
          if(carried.length){
            const key=nodeKey(s+1,dst);
            let target=next.get(key);
            if(!target){
              ck(nodes.length<limits.max_nodes,"NODE_LIMIT");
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
            partial_edge:physical,target_guard:guard,record_origin,source_context_ids:before,
            carried_context_ids:carried,target_id});
          cursor.stage="COMPLETE_OBLIGATION";
        }
      }
      current=next;next=null;
      layers.push({phase:s+1,node_ids:[...current.values()].map(n=>n.id)});
    }
    checkTime();
    ck(layers.length===17 && edges.length===attempted &&
      edges.length===2*nodes.filter(n=>n.phase<69).length &&
      enteredNew===completedNew && completedNew+reused===edges.length,"BOTH_BITS_COMPLETE_WITH_EXACT_REUSE");
    complete=true;
  } catch(error) {
    failure=String(error?.message||error);
  }
  const serialNodes=nodes.map(n=>({id:n.id,phase:n.phase,prefix:n.prefix,
    context_ids:[...n.contexts].sort((a,b)=>a-b)}));
  const terminalNodes=nodes.filter(n=>n.phase===69),witnesses=[];
  for(const node of terminalNodes)for(const c of [...node.contexts].sort((a,b)=>a-b)){
    const path=node.witness.get(c);
    if(witnesses.length>=limits.max_context_witnesses){
      complete=false;failure=failure||"WITNESS_LIMIT";break;
    }
    if(!path || path.length!==16){
      complete=false;failure=failure||"WITNESS_SHAPE";break;
    }
    witnesses.push({context_id:c,root:input.context_table[c].root,
      source_lookup_query_index:input.context_table[c].source_lookup_query_index,
      source_binding:input.context_table[c],
      terminal_id:node.id,terminal_prefix:node.prefix,edge_ids:path});
  }
  const summaries=input.roots.map(root=>{
    const terminal_ids=terminalNodes.filter(n=>
      root.context_ids.some(c=>n.contexts.has(c))).map(n=>n.id);
    let last=53;
    for(const n of nodes)if(root.context_ids.some(c=>n.contexts.has(c)))
      last=Math.max(last,n.phase);
    return {root:root.id,query_index:root.query_index,prefix:root.prefix,
      context_ids:root.context_ids,
      status:complete?(terminal_ids.length?"SURVIVES_THROUGH69":"DEAD_BY69"):"UNKNOWN_PARTIAL",
      last_reachable_phase:last,terminal_ids};
  });
  const result={
    schema:"p196-fresh18-phase53-through69-result-v1",
    status:complete?"COMPLETE":"PARTIAL_UNRESOLVED",
    scope:{source_phase:53,terminal_phase:69,roots:18,linked_contexts:62,
      inlets:[0,1],limits},
    counts:{physical_nodes:nodes.length,bit_obligations_attempted:attempted,
      bit_obligations_completed:edges.length,
      new_evaluations_entered:enteredNew,new_evaluations_completed:completedNew,
      reused_late162_bit_records:reused,
      carried_edges:edges.filter(e=>e.target_id!==null).length,
      terminal_nodes:terminalNodes.length,
      surviving_roots:complete?summaries.filter(r=>r.terminal_ids.length).length:null,
      dead_roots:complete?summaries.filter(r=>!r.terminal_ids.length).length:null,
      terminal_context_witnesses:witnesses.length},
    progress:{last_complete_phase:layers[layers.length-1].phase,cursor,
      pending_layer:next?[...next.values()].map(n=>n.id):[],failure},
    provenance:input.provenance,
    context_table:input.context_table,layers,nodes:serialNodes,edges,
    root_summaries:summaries,witnesses,
    qualification:{
  "coverage": "On COMPLETE only, both inlet alternatives and all62 original fresh incidences propagate across every accepted edge.",
  "witnesses": "One exact16-edge path per terminal/context supplements the complete DAG. Original phase53 node, fresh43 context and earlier bindings remain.",
  "saved_reuse": "SAVED_LATE162 copies full original partialEdgeB/headGuard records at identical phase/prefix/inlet without reevaluation.",
  "source_gates": "Original Fin8/code.val/2=1 context retained; no old code1 or chosen inlet inferred.",
  "guard": "Only LatePrefixTransport.headGuard54..69 on the same complete prefix; no oneGuard or terminalDomain extrapolation.",
  "terminal": "Every surviving phase69 terminal remains unresolved beyond69.",
  "partial": "All roots UNKNOWN_PARTIAL if stopped.",
  "native": "NOT_INVOKED",
  "completed_old_queries": "CONSUMED_UNTOUCHED"
}
  };
  retain({stage:"PRE_SERIALIZATION",result,text:null});
  let text=null,finalFailure=null;
  try {
    text=JSON.stringify(result,null,2)+"\n";
    retain({stage:"SERIALIZED_CANDIDATE",result,text});
    ck(!/[^\x00-\x7f]/.test(text),"NON_ASCII_OUTPUT");
    ck(text.length<=limits.max_output_bytes,"OUTPUT_LIMIT");
    checkTime();
  } catch(error) {
    finalFailure=String(error?.message||error);
  }
  return {text,result,elapsed_ms:Date.now()-started,
    adoptable:complete && finalFailure===null,finalization_failure:finalFailure};
}

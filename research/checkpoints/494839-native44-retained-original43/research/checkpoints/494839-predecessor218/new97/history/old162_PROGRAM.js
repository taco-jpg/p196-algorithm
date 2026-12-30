function lateResidual162Phase53Through69(input, retain) {
  "use strict";
  const started=Date.now(),limits=input.limits;
  const fail=message=>{throw new Error(message);};
  const ck=(value,message)=>{if(!value)fail(message);};
  const checkTime=()=>ck(Date.now()-started<=limits.wall_ms,"WALL_LIMIT");
  ck(typeof retain==="function","RETENTION_CALLBACK_REQUIRED");
  ck(input.schema==="p196-late-residual162-phase53-through69-input-v1" &&
    input.source_phase===53 && input.terminal_phase===69 &&
    limits.wall_ms===15000 && limits.max_nodes===30000 &&
    limits.max_bit_obligations===60000 && limits.max_context_witnesses===50000 &&
    limits.max_output_bytes===134217728,"SCOPE_MISMATCH");
  ck(input.roots.length===162 && input.context_table.length===716 &&
    input.left_rows.length===8 && input.left_rows.every(r=>r.length===20 &&
      r.every(x=>Number.isSafeInteger(x)&&0<=x&&x<=18)),"INPUT_SHAPE");
  ck(input.provenance.source_data.git_blob==="3901d5c0aa9293faa8abd183553a647b9821c06d" &&
    input.provenance.source_transport.git_blob==="cef98182b7f5f074d9b841d292f089e8fd7bf8ad" &&
    input.provenance.phase53_literals.git_blob==="8f34eae195590a8e74c7dd994c9b25bb439c04ce" &&
    input.provenance.late_transport.git_blob==="38c226ac2c25589206660c9cc8fd6ff851f64afc" &&
    input.provenance.actual_source.git_blob==="48ab2e2c67022c05b0b368da7c1d2278faea5515",
    "EXACT_SAVED_PHASE53_PROVENANCE");
  const ownedContexts=new Set(),rootKeys=new Set(),oldIncidences=new Set();
  input.roots.forEach((r,i)=>{
    ck(r.id===i && Number.isSafeInteger(r.source_node_id) && r.source_node_id>=0 &&
      r.prefix.length===5 && r.prefix.every(x=>Number.isSafeInteger(x)&&0<=x&&x<=18) &&
      r.context_ids.length>0 && !rootKeys.has(r.prefix.join(",")),"ROOT_SHAPE");
    for(const cid of r.context_ids){
      const c=input.context_table[cid];
      ck(Number.isSafeInteger(cid)&&0<=cid&&cid<716 && !ownedContexts.has(cid) &&
        c.id===cid && c.root===i && c.code===1 && c.phase===53 &&
        c.source_node_id===r.source_node_id &&
        JSON.stringify(c.prefix)===JSON.stringify(r.prefix) &&
        Number.isSafeInteger(c.original_context_id)&&0<=c.original_context_id&&c.original_context_id<87 &&
        c.original_root===c.original_context_id &&
        Number.isSafeInteger(c.original_query_index)&&0<=c.original_query_index&&c.original_query_index<93 &&
        Number.isSafeInteger(c.original_witness_index)&&0<=c.original_witness_index&&c.original_witness_index<716 &&
        !oldIncidences.has(c.original_witness_index) &&
        c.source_data===input.provenance.source_data.git_blob,"LINKED_ORIGINAL_INCIDENCE");
      ownedContexts.add(cid);oldIncidences.add(c.original_witness_index);
    }
    rootKeys.add(r.prefix.join(","));
  });
  ck(ownedContexts.size===716 && oldIncidences.size===716,"CONTEXT_COVER");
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
  let current=new Map(),next=null,attempted=0,complete=false,failure=null,cursor=null;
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
          const raw=partialRaw(s,node.prefix,eta),dst=raw.slice(advance(s));
          ck(dst.length===depth(s+1),"TARGET_NATURAL_DEPTH");
          const physical=partialEdgeParts(s,node.prefix,dst,eta,raw);
          const guard=headGuardParts(s+1,dst);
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
            partial_edge:physical,target_guard:guard,source_context_ids:before,
            carried_context_ids:carried,target_id});
          cursor.stage="COMPLETE_OBLIGATION";
        }
      }
      current=next;next=null;
      layers.push({phase:s+1,node_ids:[...current.values()].map(n=>n.id)});
    }
    checkTime();
    ck(layers.length===17 && edges.length===attempted &&
      edges.length===2*nodes.filter(n=>n.phase<69).length,"BOTH_BITS_COMPLETE");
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
    const origin=input.context_table[c];
    witnesses.push({context_id:c,root:origin.root,code:origin.code,
      source_node_id:origin.source_node_id,original_context_id:origin.original_context_id,
      original_root:origin.original_root,original_query_index:origin.original_query_index,
      original_witness_index:origin.original_witness_index,source_data:origin.source_data,
      terminal_id:node.id,terminal_prefix:node.prefix,edge_ids:path});
  }
  const summaries=input.roots.map(root=>{
    const terminal_ids=terminalNodes.filter(n=>
      root.context_ids.some(c=>n.contexts.has(c))).map(n=>n.id);
    let last=53;
    for(const n of nodes)if(root.context_ids.some(c=>n.contexts.has(c)))
      last=Math.max(last,n.phase);
    return {root:root.id,source_node_id:root.source_node_id,prefix:root.prefix,
      context_ids:root.context_ids,
      status:complete?(terminal_ids.length?"SURVIVES_THROUGH69":"DEAD_BY69"):"UNKNOWN_PARTIAL",
      last_reachable_phase:last,terminal_ids};
  });
  const result={
    schema:"p196-late-residual162-phase53-through69-result-v1",
    status:complete?"COMPLETE":"PARTIAL_UNRESOLVED",
    scope:{source_phase:53,terminal_phase:69,roots:162,linked_contexts:716,
      inlets:[0,1],limits},
    counts:{physical_nodes:nodes.length,bit_obligations_attempted:attempted,
      bit_obligations_completed:edges.length,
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
      coverage:"On COMPLETE only, both inlet alternatives are represented for every reachable physical source; all linked contexts propagate across every accepted edge.",
      witnesses:"One exact new16-edge path is retained for each terminal/716-incidence pair. Original phase53 node,phase45 root,93-row query index and saved witness index remain explicit. Earlier paths are retained by immutable transport, not reconstructed; the new DAG retains all accepted alternatives.",
      source_gates:"Code1 is provenance only. Both actual inlet bits are considered independently at every source53..68; no old chosen inlet or incoming witness is fixed.",
      guard:"Only LatePrefixTransport.headGuard54..69 on the SAME complete observed prefix. No terminalDomain, oneGuard or old phase53 profile is extrapolated.",
      terminal:"Phase69 after the established head guard, with one observed coefficient. Every retained terminal remains unresolved beyond69.",
      partial:"Any stopped run retains completed records and labels every root UNKNOWN_PARTIAL.",
      native:"NOT_INVOKED",old_shorter4238:"CONSUMED_OUTCOME_UNOBSERVED_UNTOUCHED"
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

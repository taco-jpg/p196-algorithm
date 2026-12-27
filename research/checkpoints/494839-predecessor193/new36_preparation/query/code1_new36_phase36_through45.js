function codeOneNew36Phase36Through45(input, retain) {
  "use strict";
  const started=Date.now(),limits=input.limits;
  const fail=message=>{throw new Error(message);};
  const ck=(value,message)=>{if(!value)fail(message);};
  const checkTime=()=>ck(Date.now()-started<=limits.wall_ms,"WALL_LIMIT");
  ck(typeof retain==="function","RETENTION_CALLBACK_REQUIRED");
  ck(input.schema==="p196-code1-new36-phase36-through45-input-v1" &&
    input.source_phase===36 && input.terminal_phase===45 &&
    limits.wall_ms===15000 && limits.max_nodes===36828 &&
    limits.max_bit_obligations===36792 && limits.max_context_witnesses===18432 &&
    limits.max_output_bytes===134217728,"SCOPE_MISMATCH");
  ck(input.roots.length===36 && input.context_table.length===36 &&
    input.left_rows.length===8 && input.left_rows.every(r=>r.length===20 &&
      r.every(x=>Number.isSafeInteger(x)&&0<=x&&x<=18)) &&
    input.terminal45_domain.length===97 &&
    input.terminal45_domain.every(r=>r.length===4 &&
      r.every(x=>Number.isSafeInteger(x)&&0<=x&&x<=18)),"INPUT_SHAPE");
  const ownedContexts=new Set(),rootKeys=new Set();
  ck(input.provenance.source_data.git_blob==="448649e7bbb15ceaa5ee8064d9476a0aedd0b2ab" &&
    input.provenance.actual_source.git_blob==="77ae09a71afabfeb747e8cf8ccc71c1a84935588" &&
    input.provenance.head27_source.git_blob==="c6f7bb2bf999ac55e4f2a6289c47d9bf5f1b3831",
    "EXACT_NEW36_PROVENANCE");
  input.roots.forEach((r,i)=>{
    const c=input.context_table[i];
    ck(r.id===i && r.endpoint_index===i &&
      r.prefix.length===10 && r.prefix.every(x=>Number.isSafeInteger(x)&&0<=x&&x<=18) &&
      r.context_ids.length===1 && r.context_ids[0]===i &&
      !rootKeys.has(r.prefix.join(",")),"ROOT_SHAPE");
    ck(c && c.id===i && c.root===i && c.endpoint_index===i &&
      c.code===1 && c.phase===36 &&
      JSON.stringify(c.prefix)===JSON.stringify(r.prefix) &&
      c.source_data===input.provenance.source_data.git_blob &&
      !ownedContexts.has(i),"LINKED_NEW_ENDPOINT");
    rootKeys.add(r.prefix.join(","));ownedContexts.add(i);
  });
  ck(ownedContexts.size===36,"CONTEXT_COVER");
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
  // This is the complete existing oneGuard on the fixed target range37..45.
  const oneGuardParts=(t,q)=>{
    ck(37<=t && t<=45,"GUARD_OUTSIDE_FROZEN_PHASES");
    const base=q.slice(0,Math.max(0,q.length-1));
    const domain=headDomain(t),head=getD(base,0),head_ok=domain.includes(head);
    const phase27_ok=t!==27 || equal(base.slice(0,7),[14,13,6,4,6,5,2]);
    const fifth36_ok=t!==36 || getD(base,4)===13;
    const take4=base.slice(0,4);
    const domain45_ok=t!==45 || input.terminal45_domain.some(r=>equal(r,take4));
    const excluded45_ok=t!==45 || !equal(take4,[4,5,10,9]);
    const restriction45_ok=t!==45 || (domain45_ok&&excluded45_ok);
    const restriction=((head_ok&&phase27_ok)&&fifth36_ok)&&restriction45_ok;
    const profile_width=t<=48?4:t<=52?3:2;
    const profile_ok=!(45<=t&&t<=53) ||
      input.terminal45_domain.some(r=>equal(r,base.slice(0,profile_width)));
    const pair53_ok=t!==53;
    return {base,head,domain,head_ok,phase27_ok,fifth36_ok,take4,
      domain45_ok,excluded45_ok,restriction45_ok,restriction,profile_width,
      profile_ok,pair53_ok,value:(restriction&&profile_ok)&&pair53_ok};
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
    const n={id:nodes.length,phase:36,prefix:root.prefix.slice(),
      contexts:new Set(root.context_ids),witness:new Map(root.context_ids.map(c=>[c,[]]))};
    ck(!current.has(nodeKey(36,n.prefix)),"DUPLICATE_ROOT");
    nodes.push(n);current.set(nodeKey(36,n.prefix),n);
  }
  layers.push({phase:36,node_ids:[...current.values()].map(n=>n.id)});
  try {
    for(let s=36;s<45;s++){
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
          const guard=oneGuardParts(s+1,dst);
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
    ck(layers.length===10 && edges.length===attempted &&
      edges.length===2*nodes.filter(n=>n.phase<45).length,"BOTH_BITS_COMPLETE");
    complete=true;
  } catch(error) {
    failure=String(error?.message||error);
  }
  const serialNodes=nodes.map(n=>({id:n.id,phase:n.phase,prefix:n.prefix,
    context_ids:[...n.contexts].sort((a,b)=>a-b)}));
  const terminalNodes=nodes.filter(n=>n.phase===45),witnesses=[];
  for(const node of terminalNodes)for(const c of [...node.contexts].sort((a,b)=>a-b)){
    const path=node.witness.get(c);
    if(witnesses.length>=limits.max_context_witnesses){
      complete=false;failure=failure||"WITNESS_LIMIT";break;
    }
    if(!path || path.length!==9){
      complete=false;failure=failure||"WITNESS_SHAPE";break;
    }
    witnesses.push({context_id:c,root:input.context_table[c].root,
      code:input.context_table[c].code,
      endpoint_index:input.context_table[c].endpoint_index,
      source_data:input.context_table[c].source_data,
      terminal_id:node.id,terminal_prefix:node.prefix,edge_ids:path});
  }
  const summaries=input.roots.map(root=>{
    const terminal_ids=terminalNodes.filter(n=>
      root.context_ids.some(c=>n.contexts.has(c))).map(n=>n.id);
    let last=36;
    for(const n of nodes)if(root.context_ids.some(c=>n.contexts.has(c)))
      last=Math.max(last,n.phase);
    return {root:root.id,endpoint_index:root.endpoint_index,prefix:root.prefix,
      context_ids:root.context_ids,
      status:complete?(terminal_ids.length?"SURVIVES_THROUGH45":"DEAD_BY45"):"UNKNOWN_PARTIAL",
      last_reachable_phase:last,terminal_ids};
  });
  const result={
    schema:"p196-code1-new36-phase36-through45-result-v1",
    status:complete?"COMPLETE":"PARTIAL_UNRESOLVED",
    scope:{source_phase:36,terminal_phase:45,roots:36,linked_contexts:36,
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
      witnesses:"One exact new9-edge path is retained for each terminal/endpoint pair. Each endpoint index names the exact new code1 phase36 layer. Earlier paths are not reconstructed; the complete new DAG retains all accepted alternatives.",
      source_gates:"No fresh source-code gate is imposed after24. Code1 and its actual head27 source are provenance labels only; both actual inlet bits are considered independently at every new source.",
      guard:"Full oneGuard37..45, including both domain45 tests and its excluded prefix.",
      terminal:"Phase45 only; every retained terminal is unresolved beyond45.",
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

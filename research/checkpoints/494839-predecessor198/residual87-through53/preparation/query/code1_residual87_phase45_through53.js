function codeOneResidual87Phase45Through53(input, retain) {
  "use strict";
  const started=Date.now(),limits=input.limits;
  const fail=message=>{throw new Error(message);};
  const ck=(value,message)=>{if(!value)fail(message);};
  const checkTime=()=>ck(Date.now()-started<=limits.wall_ms,"WALL_LIMIT");
  ck(typeof retain==="function","RETENTION_CALLBACK_REQUIRED");
  ck(input.schema==="p196-code1-residual87-phase45-through53-input-v1" &&
    input.source_phase===45 && input.terminal_phase===53 &&
    limits.wall_ms===15000 && limits.max_nodes===44457 &&
    limits.max_bit_obligations===44370 && limits.max_context_witnesses===22272 &&
    limits.max_output_bytes===134217728,"SCOPE_MISMATCH");
  ck(input.roots.length===87 && input.context_table.length===87 &&
    input.left_rows.length===8 && input.left_rows.every(r=>r.length===20 &&
      r.every(x=>Number.isSafeInteger(x)&&0<=x&&x<=18)) &&
    Object.keys(input.terminal_domains).join(",")==="45,46,47,48,49,50,51,52,53" &&
    [97,58,22,31,8,8,7,7,2].every((n,i)=>
      input.terminal_domains[45+i].length===n &&
      input.terminal_domains[45+i].every(r=>
        r.length===(45+i<=48?4:45+i<=52?3:2) &&
        r.every(x=>Number.isSafeInteger(x)&&0<=x&&x<=18))) &&
    input.pair53_domain.length===10 && input.pair53_domain.every(r=>
      r.length===2 && r.every(x=>Number.isSafeInteger(x)&&0<=x&&x<=18)),
    "INPUT_SHAPE");
  const ownedContexts=new Set(),rootKeys=new Set();
  ck(input.provenance.source_data.git_blob==="c65b8ec893b2e787c1e57de5613f88edc64cd482" &&
    input.provenance.actual_source.git_blob==="216bc55dca37b589670e2215be4e0a49f0cee19c" &&
    input.provenance.full_family_source.git_blob==="4be0392856951d6013267c796267c28228ad0e47" &&
    input.provenance.terminal_domain_source.git_blob==="cced9c2780e2b44f87c0d7d677ed5cacf8726c32" &&
    input.provenance.pair53_source.git_blob==="4ccc4d96aa19b7f2a6830675cf6ce48643ddd8c2",
    "EXACT_RESIDUAL87_PROVENANCE");
  input.roots.forEach((r,i)=>{
    const c=input.context_table[i];
    ck(r.id===i && Number.isSafeInteger(r.query_index) &&
      0<=r.query_index && r.query_index<93 &&
      (i===0 || input.roots[i-1].query_index<r.query_index) &&
      r.prefix.length===7 && r.prefix.every(x=>Number.isSafeInteger(x)&&0<=x&&x<=18) &&
      r.context_ids.length===1 && r.context_ids[0]===i &&
      !rootKeys.has(r.prefix.join(",")),"ROOT_SHAPE");
    ck(c && c.id===i && c.root===i && c.query_index===r.query_index &&
      c.code===1 && c.phase===45 &&
      JSON.stringify(c.prefix)===JSON.stringify(r.prefix) &&
      c.source_data===input.provenance.source_data.git_blob &&
      !ownedContexts.has(i),"LINKED_SAVED_RESIDUAL");
    rootKeys.add(r.prefix.join(","));ownedContexts.add(i);
  });
  ck(ownedContexts.size===87,"CONTEXT_COVER");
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
  // Full existing oneGuard at destinations46..53, including the terminal pair.
  const oneGuardParts=(t,q)=>{
    ck(46<=t && t<=53,"GUARD_OUTSIDE_FROZEN_PHASES");
    const base=q.slice(0,Math.max(0,q.length-1));
    const domain=headDomain(t),head=getD(base,0),head_ok=domain.includes(head);
    const phase27_ok=t!==27 || equal(base.slice(0,7),[14,13,6,4,6,5,2]);
    const fifth36_ok=t!==36 || getD(base,4)===13;
    const take4=base.slice(0,4);
    const domain45_ok=t!==45 || input.terminal_domains[45].some(r=>equal(r,take4));
    const excluded45_ok=t!==45 || !equal(take4,[4,5,10,9]);
    const restriction45_ok=t!==45 || (domain45_ok&&excluded45_ok);
    const restriction=((head_ok&&phase27_ok)&&fifth36_ok)&&restriction45_ok;
    const profile_width=t<=48?4:t<=52?3:2;
    const profile_ok=!(45<=t&&t<=53) ||
      input.terminal_domains[t].some(r=>equal(r,base.slice(0,profile_width)));
    const pair53=[getD(base,1),getD(base,2)];
    const pair53_ok=t!==53 || input.pair53_domain.some(r=>equal(r,pair53));
    return {base,head,domain,head_ok,phase27_ok,fifth36_ok,take4,
      domain45_ok,excluded45_ok,restriction45_ok,restriction,profile_width,
      profile_ok,pair53,pair53_ok,value:(restriction&&profile_ok)&&pair53_ok};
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
    const n={id:nodes.length,phase:45,prefix:root.prefix.slice(),
      contexts:new Set(root.context_ids),witness:new Map(root.context_ids.map(c=>[c,[]]))};
    ck(!current.has(nodeKey(45,n.prefix)),"DUPLICATE_ROOT");
    nodes.push(n);current.set(nodeKey(45,n.prefix),n);
  }
  layers.push({phase:45,node_ids:[...current.values()].map(n=>n.id)});
  try {
    for(let s=45;s<53;s++){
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
    ck(layers.length===9 && edges.length===attempted &&
      edges.length===2*nodes.filter(n=>n.phase<53).length,"BOTH_BITS_COMPLETE");
    complete=true;
  } catch(error) {
    failure=String(error?.message||error);
  }
  const serialNodes=nodes.map(n=>({id:n.id,phase:n.phase,prefix:n.prefix,
    context_ids:[...n.contexts].sort((a,b)=>a-b)}));
  const terminalNodes=nodes.filter(n=>n.phase===53),witnesses=[];
  for(const node of terminalNodes)for(const c of [...node.contexts].sort((a,b)=>a-b)){
    const path=node.witness.get(c);
    if(witnesses.length>=limits.max_context_witnesses){
      complete=false;failure=failure||"WITNESS_LIMIT";break;
    }
    if(!path || path.length!==8){
      complete=false;failure=failure||"WITNESS_SHAPE";break;
    }
    witnesses.push({context_id:c,root:input.context_table[c].root,
      code:input.context_table[c].code,
      query_index:input.context_table[c].query_index,
      source_data:input.context_table[c].source_data,
      terminal_id:node.id,terminal_prefix:node.prefix,edge_ids:path});
  }
  const summaries=input.roots.map(root=>{
    const terminal_ids=terminalNodes.filter(n=>
      root.context_ids.some(c=>n.contexts.has(c))).map(n=>n.id);
    let last=45;
    for(const n of nodes)if(root.context_ids.some(c=>n.contexts.has(c)))
      last=Math.max(last,n.phase);
    return {root:root.id,query_index:root.query_index,prefix:root.prefix,
      context_ids:root.context_ids,
      status:complete?(terminal_ids.length?"SURVIVES_THROUGH53":"DEAD_BY53"):"UNKNOWN_PARTIAL",
      last_reachable_phase:last,terminal_ids};
  });
  const result={
    schema:"p196-code1-residual87-phase45-through53-result-v1",
    status:complete?"COMPLETE":"PARTIAL_UNRESOLVED",
    scope:{source_phase:45,terminal_phase:53,roots:87,linked_contexts:87,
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
      witnesses:"One exact new8-edge path is retained for each terminal/root pair. The original phase45 query index is retained. Earlier paths and the consumed93-row lookup are not reconstructed; the new DAG retains all accepted alternatives.",
      source_gates:"Code1 is provenance only. Both actual inlet bits are considered independently at every source45..52; no old chosen inlet or incoming witness is fixed.",
      guard:"Full Earlier.oneGuard46..53: trimmed-prefix restrictionGuard, every exact terminalDomain/profileWidth, and actual pairDomain53 on the SAME trimmed row.",
      terminal:"Phase53 after its full guard. Every retained terminal remains unresolved beyond53.",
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

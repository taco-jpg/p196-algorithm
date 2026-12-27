function freshResidual36Through45(input, retain) {
  "use strict";
  const started=Date.now(),limits=input.limits;
  const fail=message=>{throw new Error(message);};
  const ck=(value,message)=>{if(!value)fail(message);};
  const checkTime=()=>ck(Date.now()-started<=limits.wall_ms,"WALL_LIMIT");
  ck(typeof retain==="function","RETENTION_CALLBACK_REQUIRED");
  ck(input.schema==="p196-fresh-residual36-through45-input-v1" &&
    input.source_phase===36 && input.terminal_phase===45 &&
    limits.wall_ms===15000 && limits.max_nodes===52173 &&
    limits.max_bit_obligations===52122 && limits.max_context_witnesses===26112 &&
    limits.max_output_bytes===67108864,"SCOPE_MISMATCH");
  const exactRoots=[[13,17,3,1,13,17,10,14,0,9],[13,17,3,1,13,17,10,14,0,17],[13,17,3,1,13,17,10,14,0,18],[13,17,3,1,13,17,10,14,1,0],[13,17,3,1,13,17,10,14,1,1],[13,17,3,1,13,17,10,14,1,2],[13,17,3,1,13,17,10,14,2,3],[13,17,3,1,13,17,10,14,2,4],[13,17,3,1,13,17,10,14,2,5],[13,17,3,1,13,17,10,14,2,6],[13,17,3,1,13,17,10,14,2,7],[13,17,3,1,13,17,10,14,2,8],[13,17,3,1,13,17,10,14,2,9],[13,17,3,1,13,17,10,14,2,10],[13,17,3,1,13,17,10,14,2,11],[13,17,3,1,13,17,10,14,2,12],[13,17,3,1,13,17,10,14,2,13],[13,17,3,1,13,17,10,14,2,14],[13,17,3,1,13,17,10,14,2,15],[13,17,3,1,13,17,10,14,2,16],[13,17,3,1,13,17,10,14,2,17],[13,17,3,1,13,17,10,14,2,18],[13,17,3,1,13,17,10,14,3,0],[13,17,3,1,13,17,10,14,3,1],[13,17,3,1,13,17,10,14,3,2],[13,17,3,1,13,17,10,14,3,3],[13,17,3,1,13,17,10,14,3,4],[13,17,3,1,13,17,10,14,9,16],[13,17,3,1,13,17,10,14,9,17],[13,17,3,1,13,17,10,15,0,2],[13,17,3,1,13,17,10,15,0,3],[13,17,3,1,13,17,10,15,0,4],[13,17,3,1,13,17,10,15,0,5],[13,17,3,1,13,17,10,17,7,2],[13,17,3,1,13,17,10,17,7,3],[13,17,3,1,13,17,10,17,8,6],[13,17,3,1,13,17,10,17,8,7],[13,17,3,1,13,17,10,17,8,8],[13,17,3,1,13,17,10,17,8,9],[13,17,3,1,13,17,10,17,8,10],[13,17,3,1,13,17,10,17,8,11],[13,17,3,1,13,17,10,17,8,12],[13,17,3,1,13,17,10,17,8,13],[13,17,3,1,13,17,10,17,9,4],[13,17,3,1,13,17,10,17,9,5],[13,17,3,1,13,17,10,17,9,6],[13,17,3,1,13,17,10,17,9,7],[13,17,3,1,13,17,10,17,10,8],[13,17,3,1,13,17,10,17,10,9],[13,17,3,1,13,17,10,17,10,10],[13,17,3,1,13,17,10,17,10,11]];
  ck(input.roots.length===51 && input.context_table.length===51 &&
    input.original_context_table.length===2 &&
    input.left_rows.length===8 && input.left_rows.every(r=>r.length===20 &&
      r.every(x=>Number.isSafeInteger(x)&&0<=x&&x<=18)) &&
    input.terminal_domain45.length===97 && input.terminal_domain45.every(r=>
      r.length===4 && r.every(x=>Number.isSafeInteger(x)&&0<=x&&x<=18)) &&
    JSON.stringify(input.roots.map(r=>r.prefix))===JSON.stringify(exactRoots),
    "INPUT_SHAPE");
  const ownedContexts=new Set(),rootKeys=new Set(),queryIds=new Set(),nodeIds=new Set();
  ck(input.provenance.source_data.git_blob==="575116c2000b356da641de7e17301fb1ae36bf11" &&
    input.provenance.selection_result.git_blob==="8e7f628816c0981aeaa750a4d265cbd236cbe82a" &&
    input.provenance.partition_source.git_blob==="aebc09ee47e86152494e4b4817eaeb5665454c74" &&
    input.provenance.actual_partition_source.git_blob==="1b7769a02d823b460bddd8563048b8a5dc1ff692" &&
    input.provenance.guard_specialization.git_blob==="fdbb1fc3b97d1c232b70c46a4e44ea5b058effb9" &&
    input.provenance.terminal_domain_source.git_blob==="cced9c2780e2b44f87c0d7d677ed5cacf8726c32",
    "EXACT_FRESH_ENDPOINT_PROVENANCE");
  const exactOriginIds=[[1,137,[0]],[2,135,[0]],[3,136,[0]],[4,138,[0]],[5,139,[0]],[6,140,[0]],[7,141,[0]],[8,142,[0]],[9,143,[0,1]],[10,144,[0,1]],[11,145,[0,1]],[12,146,[0,1]],[13,147,[0,1]],[14,148,[0,1]],[15,149,[0,1]],[16,150,[0,1]],[17,151,[0,1]],[18,152,[0,1]],[19,131,[0,1]],[20,132,[0,1]],[21,133,[0,1]],[22,134,[0,1]],[23,153,[0,1]],[24,154,[1]],[25,155,[1]],[26,156,[1]],[27,157,[1]],[29,121,[0]],[30,122,[0]],[33,127,[0]],[34,128,[0]],[35,129,[0]],[36,130,[0]],[37,158,[1]],[38,159,[1]],[39,168,[1]],[40,169,[1]],[41,170,[1]],[42,171,[1]],[43,172,[1]],[44,173,[1]],[45,174,[1]],[46,175,[1]],[47,160,[1]],[48,161,[1]],[49,162,[1]],[50,163,[1]],[51,164,[1]],[52,165,[1]],[53,166,[1]],[54,167,[1]]];
  input.roots.forEach((r,i)=>{
    const c=input.context_table[i];
    ck(r.id===i && r.endpoint_index===i &&
      r.prefix.length===10 && r.prefix.every(x=>Number.isSafeInteger(x)&&0<=x&&x<=18) &&
      r.context_ids.length===1 && r.context_ids[0]===i &&
      !rootKeys.has(r.prefix.join(",")) &&
      JSON.stringify([r.original_query_index,r.original_node_id,r.original_context_ids])===
        JSON.stringify(exactOriginIds[i]) &&
      !queryIds.has(r.original_query_index) && !nodeIds.has(r.original_node_id),
      "ROOT_SHAPE");
    ck(c && c.id===i && c.root===i && c.endpoint_index===i &&
      c.code===null && c.code_constraint==="code.val/2=1" && c.phase===36 &&
      JSON.stringify(c.prefix)===JSON.stringify(r.prefix) &&
      c.original_query_index===r.original_query_index &&
      c.original_node_id===r.original_node_id &&
      JSON.stringify(c.original_context_ids)===JSON.stringify(r.original_context_ids) &&
      c.source_data===input.provenance.source_data.git_blob &&
      c.selection_result===input.provenance.selection_result.git_blob &&
      !ownedContexts.has(i),"LINKED_SAVED_ENDPOINT");
    rootKeys.add(r.prefix.join(","));ownedContexts.add(i);
    queryIds.add(r.original_query_index);nodeIds.add(r.original_node_id);
  });
  ck(ownedContexts.size===51 &&
    input.roots.reduce((n,r)=>n+r.original_context_ids.length,0)===66,"CONTEXT_COVER");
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
  // Exact full oneGuard on targets37..45 by the retained oneGuard_late_eq.
  const oneGuardParts=(t,q)=>{
    ck(37<=t && t<=45,"GUARD_OUTSIDE_FROZEN_PHASES");
    const base=q.slice(0,Math.max(0,q.length-1)),prefix4=base.slice(0,4);
    const domain=headDomain(t),head=getD(base,0),head_ok=domain.includes(head);
    const restriction_terminal_ok=t!==45 ||
      input.terminal_domain45.some(r=>equal(prefix4,r));
    const excluded_prefix_ok=t!==45 || !equal(prefix4,[4,5,10,9]);
    const target_terminal_ok=t!==45 ||
      input.terminal_domain45.some(r=>equal(prefix4,r));
    return {base,prefix4,head,domain,head_ok,restriction_terminal_ok,
      excluded_prefix_ok,target_terminal_ok,
      value:((head_ok && (restriction_terminal_ok && excluded_prefix_ok)) &&
        target_terminal_ok)};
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
      code_constraint:input.context_table[c].code_constraint,
      endpoint_index:input.context_table[c].endpoint_index,
      source_data:input.context_table[c].source_data,
      selection_result:input.context_table[c].selection_result,
      original_query_index:input.context_table[c].original_query_index,
      original_node_id:input.context_table[c].original_node_id,
      original_context_ids:input.context_table[c].original_context_ids,
      terminal_id:node.id,terminal_prefix:node.prefix,edge_ids:path});
  }
  const summaries=input.roots.map(root=>{
    const terminal_ids=terminalNodes.filter(n=>
      root.context_ids.some(c=>n.contexts.has(c))).map(n=>n.id);
    let last=36;
    for(const n of nodes)if(root.context_ids.some(c=>n.contexts.has(c)))
      last=Math.max(last,n.phase);
    return {root:root.id,endpoint_index:root.endpoint_index,prefix:root.prefix,
      context_ids:root.context_ids,original_query_index:root.original_query_index,
      original_node_id:root.original_node_id,original_context_ids:root.original_context_ids,
      status:complete?(terminal_ids.length?"SURVIVES_THROUGH45":"DEAD_BY45"):"UNKNOWN_PARTIAL",
      last_reachable_phase:last,terminal_ids};
  });
  const result={
    schema:"p196-fresh-residual36-through45-result-v1",
    status:complete?"COMPLETE":"PARTIAL_UNRESOLVED",
    scope:{source_phase:36,terminal_phase:45,roots:51,linked_contexts:51,
      upstream_context_incidences:66,inlets:[0,1],limits},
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
    context_table:input.context_table,original_context_table:input.original_context_table,
    layers,nodes:serialNodes,edges,
    root_summaries:summaries,witnesses,
    qualification:{
      coverage:"On COMPLETE only, both inlet alternatives are represented for every reachable physical source; all linked contexts propagate across every accepted edge.",
      witnesses:"One exact new9-edge path is retained for each terminal/phase36-entry pair. All51 source contexts retain their original55 query ids,575116 node ids and every original phase27 context id. Earlier paths are not reconstructed; the complete new DAG retains all accepted alternatives.",
      source_gates:"No new source-code gate is imposed after24. The same actual packed code remains quantified with code.val/2=1 in the conditional consumer; no fixed code or incoming witness is substituted. Both inlet bits are considered independently at every new source.",
      guard:"Full oneGuard37..45 via the exact retained lateOneGuard specialization: actual headDomain at every target, both terminalDomain45 membership occurrences and the excluded prefix[4,5,10,9].",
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

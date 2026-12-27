function terminal73Depth3Continuation(input) {
"use strict";
const started=Date.now();
const ck=(p,m)=>{if(!p)throw Error(m);};
const same=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
ck(input.schema==="p196-terminal73-depth3-through83-input-v1","schema");
ck(input.source_phase===73&&input.terminal_phase===83&&input.start_depth===3,"scope");
ck(input.limits.wall_ms===15000&&input.limits.max_nodes===3000&&input.limits.max_edges===6000,"limits");
ck(input.roots.length===38&&input.roots.every((r,i)=>
 r.id===i&&r.pair_index===Math.floor(i/19)&&r.third===i%19&&
 same(r.prefix,[11,i<19?12:17,i%19])),"complete_fixed_roots");
ck(input.left_rows.length===8&&input.left_rows.every(r=>r.length===20&&r.every(x=>Number.isInteger(x)&&0<=x&&x<=18)),"exterior_rows");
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

const roots=input.roots.map(r=>({...r,prefix:r.prefix.slice()}));
const nodes=roots.map(r=>({id:r.id,phase:73,checker_phase:73,prefix:r.prefix.slice(),roots:[r.id],incoming:[]}));
const edges=[],layers=[{phase:73,checker_phase:73,depth:3,nodes:nodes.map(n=>n.id)}];
let active=nodes.map(n=>n.id),phase=73,status="RUNNING",failure=null;
const expectedDepth=t=>3-Math.floor((t-73)/4);
const budget=()=>{
 ck(Date.now()-started<=input.limits.wall_ms,"COMPUTATION_WALL_LIMIT");
 ck(nodes.length<=input.limits.max_nodes&&edges.length<=input.limits.max_edges,"RECORD_LIMIT");
};
try {
 for(phase=73;phase<83;phase++){
  const t=phase%80,next=new Map();
  for(const nid of active)for(const eta of [0,1]){
   budget();
   ck(edges.length<input.limits.max_edges,"EDGE_LIMIT");
   const n=nodes[nid];
   ck(n.phase===phase&&n.prefix.length===expectedDepth(phase),"SOURCE_DEPTH");
   const raw=partialRaw(t,n.prefix,eta),dst=raw.slice(advance(t));
   const parts=partialEdgeParts(t,n.prefix,dst,eta,raw);
   const guard={phase:(phase+1)%80,head:getD(dst,0),domain:headDomain((phase+1)%80)};
   ck(dst.length===expectedDepth(phase+1)&&dst.length>0,"POSITIVE_DESTINATION_DEPTH");
   const guard_ok=guard.domain.includes(guard.head);
   const carried=parts.value&&guard_ok;
   let to=null;
   if(carried){
    const key=dst.join(",");
    if(!next.has(key)){
     ck(nodes.length<input.limits.max_nodes,"NODE_LIMIT");
     to=nodes.length;
     nodes.push({id:to,phase:phase+1,checker_phase:(phase+1)%80,prefix:dst,roots:[],incoming:[]});
     next.set(key,to);
    }else to=next.get(key);
    nodes[to].roots=[...new Set(nodes[to].roots.concat(n.roots))].sort((a,b)=>a-b);
    nodes[to].incoming.push(edges.length);
   }
   edges.push({id:edges.length,phase,checker_phase:t,source:nid,eta,raw,destination:dst,
    partial_edge:parts,target_guard:guard,target_guard_value:guard_ok,carried,target:to});
  }
  active=[...next.values()];
  layers.push({phase:phase+1,checker_phase:(phase+1)%80,depth:expectedDepth(phase+1),nodes:active});
 }
 budget();status="COMPLETE";
}catch(error){status="PARTIAL_UNADOPTED";failure={name:error?.name||"Error",message:String(error?.message||error),phase,completed_edges:edges.length};}
const result={schema:"p196-terminal73-depth3-through83-result-v1",status,
 scope:{source_phase:73,terminal_phase:83,start_depth:3,root_count:38,bases:[0,80,160],width_minimum:3,
 depth_schedule:"3 through76;2 through80;1 through83",checker_phase:"phase%80",
 actual_row_index:"(b+phase)%240",guards:"full partialEdgeB plus positive-depth headDomain only",
 source_provenance:"exact pair index and third coefficient; no old chosen inlet or path",old_physical_replay:0},
 input_provenance:input.provenance,roots,nodes,edges,layers,
 progress:{last_complete_phase:layers.at(-1).phase,current_phase:phase,completed_bit_obligations:edges.length},
 failure,root_summaries:null,witnesses:null,endpoint83:null,
 qualification:"New finite numerical evidence. Same-actual Lean transport and finite proof compilation remain pending."};
if(status==="COMPLETE"){
 try {
  const live=new Set(active.flatMap(id=>nodes[id].roots)),witnesses=[];
  result.root_summaries=roots.map(r=>({root_id:r.id,prefix:r.prefix,status:live.has(r.id)?"SURVIVING":"DEAD",
   terminal_nodes:active.filter(id=>nodes[id].roots.includes(r.id))}));
  for(const r of result.root_summaries)for(const terminal of r.terminal_nodes){
   budget();
   const reverse_nodes=[terminal],reverse_edges=[];let at=terminal;
   while(nodes[at].phase>73){
    const eid=nodes[at].incoming.find(id=>nodes[edges[id].source].roots.includes(r.root_id));
    ck(eid!==undefined,"WITNESS_ANCESTRY");
    reverse_edges.push(eid);at=edges[eid].source;reverse_nodes.push(at);
   }
   ck(at===r.root_id&&reverse_edges.length===10,"WITNESS_ROOT_AND_LENGTH");
   witnesses.push({root_id:r.root_id,terminal_node:terminal,nodes:reverse_nodes.reverse(),edges:reverse_edges.reverse()});
  }
  result.witnesses=witnesses;
  result.endpoint83=active.map(id=>({node_id:id,prefix:nodes[id].prefix,roots:nodes[id].roots}));
  result.counts={roots:38,nodes:nodes.length,bits:edges.length,accepted:edges.filter(e=>e.carried).length,
   rejected:edges.filter(e=>!e.carried).length,dead_roots:result.root_summaries.filter(r=>r.status==="DEAD").length,
   surviving_roots:result.root_summaries.filter(r=>r.status==="SURVIVING").length,
   terminal_nodes:active.length,witnesses:witnesses.length,fresh_physical_records:edges.length,cached_physical_records:0};
  budget();
 }catch(error){
  result.status="PARTIAL_UNADOPTED";result.failure={name:error?.name||"Error",message:String(error?.message||error),
   phase,completed_edges:edges.length,stage:"SAVED_DAG_WITNESS_PROJECTION"};
  result.root_summaries=null;result.witnesses=null;result.endpoint83=null;result.counts=null;
 }
}
result.elapsed_ms=Date.now()-started;
return result;
}

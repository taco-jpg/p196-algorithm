function terminal73TwoCellContinuation(input,retain){
"use strict";
const started=Date.now();const ck=(p,m)=>{if(!p)throw Error(m);};
ck(input.source_phase===73&&input.terminal_phase===79&&input.start_depth===2,"fixed_scope");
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

const roots=Array.from({length:19},(_,x)=>({id:x,prefix:[11,x]}));
const nodes=roots.map(r=>({id:r.id,phase:73,prefix:r.prefix.slice(),roots:[r.id],incoming:[]}));
const edges=[],layers=[{phase:73,nodes:nodes.map(n=>n.id)}];let active=nodes.map(n=>n.id);
for(let t=73;t<79;t++){
 const next=new Map();
 for(const nid of active)for(const eta of [0,1]){
  ck(Date.now()-started<2000&&nodes.length<3000&&edges.length<6000,"bounded");
  const n=nodes[nid],raw=partialRaw(t,n.prefix,eta),dst=raw.slice(advance(t));
  const parts=partialEdgeParts(t,n.prefix,dst,eta,raw),guard={head:getD(dst,0),domain:headDomain(t+1)};
  ck(dst.length>0,"no_empty_prefix_head_guard");
  const carried=parts.value&&guard.domain.includes(guard.head);let to=null;
  if(carried){const key=dst.join(",");if(!next.has(key)){to=nodes.length;nodes.push({id:to,phase:t+1,prefix:dst,roots:[],incoming:[]});next.set(key,to);}else to=next.get(key);
   nodes[to].roots=[...new Set(nodes[to].roots.concat(n.roots))].sort((a,b)=>a-b);nodes[to].incoming.push(edges.length);}
  edges.push({id:edges.length,phase:t,source:nid,eta,raw,destination:dst,partial_edge:parts,target_guard:guard,carried,target:to});
 }
 active=[...next.values()];layers.push({phase:t+1,nodes:active});
}
const live=[...new Set(active.flatMap(id=>nodes[id].roots))].sort((a,b)=>a-b);
const result={schema:"p196-terminal73-two-cell-through79-result-v1",status:"COMPLETE",scope:{source_phase:73,terminal_phase:79,start_depth:2,roots:19,target_guards:"positive-depth actual headDomain only",bases:[0,80,160],width_minimum:2},provenance:input.provenance,roots,nodes,edges,layers,surviving_second_coefficients:live,dead_second_coefficients:roots.map(r=>r.id).filter(x=>!live.includes(x)),endpoint79:active.map(id=>nodes[id].prefix),elapsed_ms:Date.now()-started,qualification:"New finite evidence only. Lean finite checks and the same-actual-caps lift are pending. No original133 replay, phase79 edge or empty77 guard."};
retain(JSON.stringify(result)+"\n");return{status:result.status,nodes:nodes.length,edges:edges.length,surviving:live,dead:result.dead_second_coefficients,endpoint79:result.endpoint79,elapsed_ms:result.elapsed_ms};
}

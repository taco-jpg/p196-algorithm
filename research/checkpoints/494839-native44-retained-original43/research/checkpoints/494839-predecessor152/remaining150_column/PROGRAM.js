function remainingPersistentColumn(flat,leftRows,parameters,priorDead,lastPhase) {
 const assert=(p,m)=>{if(!p)throw Error(m);};
 assert(lastPhase===53,"fixed through53 scope");
 assert(parameters.length===150,"remaining150 input");
 const stages=new Map(flat.filter(s=>s.phase>=22&&s.phase<=lastPhase).map(s=>[s.phase,s]));
 const out=new Map(),memo=new Map();
 for(let t=22;t<=lastPhase;t++){
  const s=stages.get(t);assert(s,"missing saved stage");
  memo.set(t,{phase:t,visited:Array(s.states.length).fill(0),live:Array(s.states.length).fill(0),witness_eta_one:Array(s.states.length).fill(0),prior_dead:Array(s.states.length).fill(0)});
  if(t>22){const prev=stages.get(t-1),m=new Map();for(const [i,c,j] of s.edges){assert(Number.isInteger(i)&&Number.isInteger(j)&&i>=0&&j>=0&&i<prev.states.length&&j<s.states.length&&(c===0||c===1),"saved edge indices");const k=2*i+c;assert(!m.has(k),"saved edge deterministic");assert(s.states[j].length===prev.states[i].length-((t-1)%4===0?1:0),"natural depth");m.set(k,j);}out.set(t-1,m);}
 }
 const norm=(q,c)=>{for(const x of q)c=Math.floor((x+c)/10);return c;};
 const low=(t,p)=>{const r=leftRows[t%8],c=norm(r.slice(0,Math.floor((t+3)/4)%20),norm(r.concat(r),0));return norm(p,c);};
 const counts={input_candidates:parameters.length,surviving_width13:0,excluded_width13:0,excluded_internal_width13:0,excluded_width12_boundary:0,prior_dead_states_reused:0,prior_dead_lookups:0,new_states:0,visited_states:0,live_states:0,dead_states:0,transition_attempts:0,missing_prefix_edges:0,ordinary_cache_hits:0,terminal_states:0};
 assert(priorDead.first_empty_phase!==null&&priorDead.first_empty_phase<=lastPhase&&priorDead.counts.remaining===0,"prior dead closure");
 for(const l of priorDead.levels){
  const s=stages.get(l.phase),m=memo.get(l.phase);assert(s&&m,"prior phase scope");
  for(const n of l.nodes){
   assert(Number.isInteger(n.extra)&&n.extra>=0&&n.extra<=18,"prior coefficient range");
   assert(s.states[n.old_index].concat([n.extra]).join(",")===n.row.join(","),"prior exact row projection");
   const bit=1<<n.extra;assert(!(m.visited[n.old_index]&bit),"unique prior state");
   m.visited[n.old_index]|=bit;m.prior_dead[n.old_index]|=bit;counts.prior_dead_states_reused++;
  }
 }
 assert(counts.prior_dead_states_reused===priorDead.counts.states,"all prior dead states reused");
 const alive=(t,i,q)=>{
  assert(Number.isInteger(q)&&q>=0&&q<=18,"coefficient range");
  const m=memo.get(t),bit=1<<q;
  if(m.visited[i]&bit){if(m.prior_dead[i]&bit)counts.prior_dead_lookups++;else counts.ordinary_cache_hits++;return !!(m.live[i]&bit);}
  m.visited[i]|=bit;counts.new_states++;
  if(t===lastPhase){m.live[i]|=bit;counts.terminal_states++;return true;}
  const p=stages.get(t).states[i],L=low(t,p);assert(L===0||L===1,"low carry bit");
  for(let eta=0;eta<2;eta++){
   counts.transition_attempts++;const c=Math.floor((q+eta)/10),j=out.get(t).get(2*i+c);
   if(j===undefined){counts.missing_prefix_edges++;continue;}
   const qnext=(q+L)%10+(t%2===1?(q+eta)%10:(p.at(-1)+c)%10);
   if(alive(t+1,j,qnext)){m.live[i]|=bit;if(eta===1)m.witness_eta_one[i]|=bit;return true;}
  }
  return false;
 };
 const initial=stages.get(22),index=new Map();
 initial.states.forEach((p,i)=>{const k=p.join(",");assert(!index.has(k),"unique initial row");index.set(k,i);});
 const roots=[],seen=new Set();
 for(const p of parameters){
  const key=[p.V,p.K,p.x,p.y].join(","),i=index.get(p.row.join(","));
  assert(!seen.has(key)&&i!==undefined,"unique supported parameter");seen.add(key);
  let mask=0;for(let q=0;q<19;q++)if(alive(22,i,q))mask|=1<<q;
  const internal=![2,8,14].includes(p.y);
  roots.push({parameter:[p.V,p.K,p.x,p.y],old_index:i,live_extra_mask:mask,unconditional_width13_from_tail:internal});
 }
 const excluded=roots.filter(r=>r.live_extra_mask===0);
 counts.excluded_width13=excluded.length;counts.surviving_width13=roots.length-excluded.length;
 counts.excluded_internal_width13=excluded.filter(r=>r.unconditional_width13_from_tail).length;
 counts.excluded_width12_boundary=counts.excluded_width13-counts.excluded_internal_width13;
 const pop=m=>{let n=0;for(;m;m&=m-1)n++;return n;};
 for(const m of memo.values())for(let i=0;i<m.visited.length;i++){counts.visited_states+=pop(m.visited[i]);counts.live_states+=pop(m.live[i]);}
 counts.dead_states=counts.visited_states-counts.live_states;
 return{schema:"P196.remaining150-persistent-column-dp.v1",status:"COMPUTATIONAL_ONLY_NOT_LEAN_VERIFIED",source_phase:22,last_phase:lastPhase,roots,excluded_width13:excluded.map(r=>r.parameter),excluded_with_internal_width13:excluded.filter(r=>r.unconditional_width13_from_tail).map(r=>r.parameter),excluded_requiring_width12_resolution:excluded.filter(r=>!r.unconditional_width13_from_tail).map(r=>r.parameter),levels:Array.from(memo.values()),counts,qualification:"Necessary partial-prefix feasibility through phase53 under the exact saved guard scope. Initial actual width>=13 is required; y outside{2,8,14} derives it internally, while y inside that set leaves width12 unresolved. Positive masks are partial paths, not whole caps. Prior8898 dead states are reused from the existing closed-through45 lift, not reevaluated. Negative claims still require exact Lean partial-edge/guard completeness certificates.",old_selected_lift_replays:0,old_census_replays:0,old_selector_replays:0,Lean_invocations:0};
}

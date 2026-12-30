function joinIncomingPersistentColumn(flat,leftRows,dp,incoming,joint) {
 const assert=(p,m)=>{if(!p)throw Error(m);},key=p=>[p.V,p.K,p.x,p.y].join(",");
 const stages=new Map(flat.filter(s=>s.phase>=22&&s.phase<=53).map(s=>[s.phase,s])),out=new Map();
 for(let t=22;t<53;t++){const m=new Map();for(const [i,c,j]of stages.get(t+1).edges){assert(!m.has(2*i+c),"deterministic old edge");m.set(2*i+c,j);}out.set(t,m);}
 const base=new Map(dp.levels.map(s=>[s.phase,s]));
 const memo=new Map(dp.levels.map(s=>[s.phase,{phase:s.phase,visited:s.visited.slice(),live:s.live.slice(),witness_eta_one:s.witness_eta_one.slice()}]));
 const roots=new Map(dp.roots.map(r=>[r.parameter.join(","),r]));
 const norm=(p,c)=>{for(const x of p)c=Math.floor((x+c)/10);return c;};
 const low=(t,p)=>{const r=leftRows[t%8];return norm(p,norm(r.slice(0,Math.floor((t+3)/4)%20),norm(r.concat(r),0)));};
 const counters={prior_memo_states:dp.counts.visited_states,reused_future_lookups:0,new_future_states:0,new_future_transitions:0,new_future_missing_edges:0,new_terminal_states:0,forced_dead_reuse:0,forced_states:0,forced_cache_hits:0,forced_carry_choices:0,forced_carry_mismatch:0,forced_missing_edges:0,preimage_extra_choices:0,preimages_reusing_old_root_exclusion:0,bridge_cache_hits:0};
 const future=(t,i,q)=>{
  const m=memo.get(t),bit=1<<q;
  if(m.visited[i]&bit){counters.reused_future_lookups++;return !!(m.live[i]&bit);}
  counters.new_future_states++;m.visited[i]|=bit;
  if(t===53){m.live[i]|=bit;counters.new_terminal_states++;return true;}
  const p=stages.get(t).states[i],L=low(t,p);assert(L===0||L===1,"future low bit");
  for(let eta=0;eta<2;eta++){
   counters.new_future_transitions++;const c=Math.floor((q+eta)/10),j=out.get(t).get(2*i+c);
   if(j===undefined){counters.new_future_missing_edges++;continue;}
   const qn=(q+L)%10+(t%2===1?(q+eta)%10:(p.at(-1)+c)%10);
   assert(qn>=0&&qn<=18,"future coefficient");
   if(future(t+1,j,qn)){m.live[i]|=bit;if(eta)m.witness_eta_one[i]|=bit;return true;}
  }
  return false;
 };
 const forcedMemo=new Map();
 const forced=(t,i,q,carries)=>{
  if(t===25)return future(t,i,q)?{etas:[],endpoint:{phase:t,old_index:i,extra:q}}:null;
  const m=memo.get(t),bit=1<<q;
  if((m.visited[i]&bit)&&!(m.live[i]&bit)){counters.forced_dead_reuse++;return null;}
  const suffix=carries.slice(t-22),k=t+"/"+i+"/"+q+"/"+suffix.join("");
  if(forcedMemo.has(k)){counters.forced_cache_hits++;return forcedMemo.get(k);}
  counters.forced_states++;
  const p=stages.get(t).states[i],L=low(t,p),required=carries[t-22];assert(required===0||required===1,"forced carry bit");
  for(let eta=0;eta<2;eta++){
   counters.forced_carry_choices++;const c=Math.floor((q+eta)/10);
   if(c!==required){counters.forced_carry_mismatch++;continue;}
   const j=out.get(t).get(2*i+c);if(j===undefined){counters.forced_missing_edges++;continue;}
   const qn=(q+L)%10+(t%2===1?(q+eta)%10:(p.at(-1)+c)%10);
   const v=forced(t+1,j,qn,carries);
   if(v){const w={etas:[eta,...v.etas],endpoint:v.endpoint};forcedMemo.set(k,w);return w;}
  }
  forcedMemo.set(k,null);return null;
 };
 const allowed=new Map();
 const allowed22=pi=>{
  if(allowed.has(pi))return allowed.get(pi);
  const p=incoming.preimages[pi],r=roots.get(key(p));assert(r&&r.old_index===p.row22_index,"same phase22 index");
  assert(p.row21.length===12&&(p.c21===0||p.c21===1),"incoming twelve-prefix and carry");
  assert(low(21,p.row21)===p.low21,"saved exact phase21 low exit");
  let mask=0;const witnesses={};
  if(r.live_extra_mask===0)counters.preimages_reusing_old_root_exclusion++;
  else for(let q21=0;q21<19;q21++)for(let eta21=0;eta21<2;eta21++){
   counters.preimage_extra_choices++;if(Math.floor((q21+eta21)/10)!==p.c21)continue;
   const q22=(q21+p.low21)%10+(q21+eta21)%10;
   if(r.live_extra_mask&(1<<q22)){mask|=1<<q22;if(witnesses[q22]===undefined)witnesses[q22]={q21,eta21,q22};}
  }
  const v={preimage:pi,old_index:p.row22_index,parameter:[p.V,p.K,p.x,p.y],c21:p.c21,low21:p.low21,allowed_extra_mask:mask,witnesses};allowed.set(pi,v);return v;
 };
 const bridgeCache=new Map(),decisionMap=new Map(),decisions=[];
 const check=(pi,wi)=>{
  const k=pi+"/"+wi;if(decisionMap.has(k))return decisionMap.get(k);
  const p=incoming.preimages[pi],w=p.witnesses[wi],a=allowed22(pi),cs=[w.c22,w.c23,w.c24];
  assert(w.four_ok&&w.future_four_ok,"retained future premises");
  assert(out.get(22).get(2*p.row22_index+w.c22)===w.row23_index,"same original edge22");
  assert(out.get(23).get(2*w.row23_index+w.c23)===w.row24_index,"same original edge23");
  const bk=p.row22_index+"/"+a.allowed_extra_mask+"/"+cs.join("");let bw;
  if(bridgeCache.has(bk)){counters.bridge_cache_hits++;bw=bridgeCache.get(bk);}
  else {bw=null;for(let q=0;q<19;q++)if(a.allowed_extra_mask&(1<<q)){const v=forced(22,p.row22_index,q,cs);if(v){bw={q22:q,...v};break;}}bridgeCache.set(bk,bw);}
  const value={preimage:pi,future:wi,parameter:a.parameter,old_index:p.row22_index,allowed_extra_mask:a.allowed_extra_mask,carries:cs,feasible:bw!==null,witness:bw?{...a.witnesses[bw.q22],eta22_23_24:bw.etas,endpoint:bw.endpoint}:null};
  decisions.push(value);decisionMap.set(k,value);return value;
 };
 const records=[],dropped=[];
 for(const r of joint.records){
  const retained=r.retained_future.filter(wi=>{const ok=check(r.preimage,wi).feasible;if(!ok)dropped.push({phase16_record:r.phase16_record,preimage:r.preimage,future:wi});return ok;});
  if(retained.length)records.push({...r,before_persistent_column:r.retained_future,retained_future:retained});
 }
 const liveKeys=new Set(records.map(r=>key(incoming.preimages[r.preimage]))),surviving=joint.surviving_parameters.filter(p=>liveKeys.has(key(p))),excluded=joint.surviving_parameters.filter(p=>!liveKeys.has(key(p))),oldExcluded=new Set(dp.excluded_width13.map(q=>q.join(",")));
 const newExcluded=excluded.filter(p=>!oldExcluded.has(key(p)));
 const pop=m=>{let n=0;for(;m;m&=m-1)n++;return n;};
 const extension=[];let added=0,addedLive=0;
 for(const [t,m]of memo){
  const b=base.get(t),v={phase:t,visited_added:[],live_added:[],witness_eta_one_added:[]};
  for(let i=0;i<m.visited.length;i++){
   assert((m.visited[i]&b.visited[i])===b.visited[i],"prior visited retained");
   assert((m.live[i]&b.visited[i])===b.live[i],"prior classifications unchanged");
   const newMask=m.visited[i]&~b.visited[i],liveMask=m.live[i]&newMask;
   v.visited_added.push(newMask);v.live_added.push(liveMask);v.witness_eta_one_added.push(m.witness_eta_one[i]&newMask);added+=pop(newMask);addedLive+=pop(liveMask);
  }extension.push(v);
 }
 assert(added===counters.new_future_states,"exact new state accounting");
 return{schema:"P196.incoming21-and-forced22to24-persistent-column-join.v1",status:"COMPUTATIONAL_ONLY_NOT_LEAN_VERIFIED",counts:{prior_roots:joint.surviving_parameters.length,roots_after_uncoupled:dp.counts.surviving_width13,roots:surviving.length,new_exclusions_after_uncoupled:newExcluded.length,prior_records:joint.records.length,records:records.length,dropped_future_choices:dropped.length,unique_preimages:allowed.size,unique_future_decisions:decisions.length,unique_bridges:bridgeCache.size,forced_states:forcedMemo.size,added_future_states:added,added_live_states:addedLive,added_dead_states:added-addedLive,...counters},surviving_parameters:surviving,excluded_parameters:excluded,new_excluded_parameters:newExcluded,records,dropped_future_choices:dropped,preimage_extensions:Array.from(allowed.values()),future_decisions:decisions,forced_memo:Array.from(forcedMemo.entries()),memo_extension:extension,qualification:"Necessary width>=13 feasibility under the same saved original15/incoming-context/through53 scope. The actual phase21 extra coefficient and its inward bit must produce the SAME phase22 extra; the SAME saved c22,c23,c24 are then imposed before using the persistent future. Every prior d5e9 memo classification is reused unchanged, and only previously unqueried future states are evaluated. This does not supply a whole cap, a full original15 cover, or any Lean-verified exclusion.",previous_queries_replayed:0,Lean_invocations:0};
}

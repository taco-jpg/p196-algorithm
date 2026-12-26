function persistentSecondColumn(flat,leftRows,firstBase,firstDelta,incoming,joint,maxStates=2000000) {
 const assert=(p,m)=>{if(!p)throw Error(m);},key=p=>[p.V,p.K,p.x,p.y].join(",");
 const stages=new Map(flat.filter(s=>s.phase>=22&&s.phase<=53).map(s=>[s.phase,s])),out=new Map();
 for(let t=22;t<53;t++){const m=new Map();for(const [i,c,j]of stages.get(t+1).edges){assert(!m.has(2*i+c),"deterministic old edge");m.set(2*i+c,j);}out.set(t,m);}
 const one=new Map(firstBase.levels.map(l=>[l.phase,{visited:l.visited.slice(),live:l.live.slice()}]));
 let oneCount=firstBase.counts.visited_states;
 for(const l of firstDelta.memo_extension){const m=one.get(l.phase);for(let i=0;i<m.visited.length;i++){assert((m.visited[i]&l.visited_added[i])===0,"disjoint inherited memo");m.visited[i]|=l.visited_added[i];m.live[i]|=l.live_added[i];}}
 oneCount+=firstDelta.counts.added_future_states;
 const norm=(p,c)=>{for(const x of p)c=Math.floor((x+c)/10);return c;};
 const lowCache=new Map(),low=(t,i)=>{const k=t+"/"+i;if(lowCache.has(k))return lowCache.get(k);const p=stages.get(t).states[i],r=leftRows[t%8],v=norm(p,norm(r.slice(0,Math.floor((t+3)/4)%20),norm(r.concat(r),0)));assert(v===0||v===1,"low bit");lowCache.set(k,v);return v;};
 const counters={one_column_classifications_reused:oneCount,known_one_column_dead_hits:0,new_future_states:0,new_future_transitions:0,new_future_missing_edges:0,new_terminal_states:0,future_cache_hits:0,forced_states:0,forced_cache_hits:0,forced_carry_choices:0,forced_carry_mismatches:0,forced_missing_edges:0,incoming_second_column_choices:0,distinct_allowed_pairs:0,decision_cache_hits:0};
 const memo=new Map(Array.from(stages.keys(),t=>[t,new Map()])),forcedMemo=new Map([22,23,24].map(t=>[t,new Map()]));
 const deadOne=(t,i,x)=>{const m=one.get(t),bit=1<<x;if((m.visited[i]&bit)&&!(m.live[i]&bit)){counters.known_one_column_dead_hits++;return true;}return false;};
 const update=(t,i,x,y,eta)=>{
  const p=stages.get(t).states[i],L=low(t,i),h1=Math.floor((y+eta)/10),h0=Math.floor((x+h1)/10),L1=Math.floor((x+L)/10);
  const xp=(x+L)%10+(t%2===1?(x+h1)%10:(p[p.length-1]+h0)%10);
  const yp=(y+L1)%10+(t%2===1?(y+eta)%10:(x+h1)%10);
  assert(h0<=1&&h1<=1&&xp<=18&&yp<=18,"two-column bounds");
  return {h0,h1,x:xp,y:yp};
 };
 function budget(){if(counters.new_future_states+counters.forced_states>=maxStates)throw Error("TWO_COLUMN_BUDGET");}
 const future=(t,i,x,y)=>{
  if(deadOne(t,i,x))return false;
  const m=memo.get(t),k=i*19+x,bit=1<<y,prior=m.get(k);
  if(prior&&(prior.v&bit)){counters.future_cache_hits++;return !!(prior.l&bit);}
  budget();counters.new_future_states++;
  let live=false,choice=0;
  if(t===53){live=true;counters.new_terminal_states++;}
  else for(let eta=0;eta<2;eta++){
   counters.new_future_transitions++;const u=update(t,i,x,y,eta),j=out.get(t).get(2*i+u.h0);
   if(j===undefined){counters.new_future_missing_edges++;continue;}
   if(future(t+1,j,u.x,u.y)){live=true;choice=eta;break;}
  }
  const r=m.get(k)||{v:0,l:0,w:0};r.v|=bit;if(live){r.l|=bit;if(choice===1)r.w|=bit;}m.set(k,r);return live;
 };
 const forced=(t,i,x,y,code)=>{
  if(t===25)return future(t,i,x,y);
  if(deadOne(t,i,x))return false;
  const m=forcedMemo.get(t),k=((i*19+x)*19+y)*8+code;
  if(m.has(k)){counters.forced_cache_hits++;return m.get(k)>0;}
  budget();counters.forced_states++;
  for(let eta=0;eta<2;eta++){
   counters.forced_carry_choices++;const u=update(t,i,x,y,eta);
   if(u.h0!==(code&1)){counters.forced_carry_mismatches++;continue;}
   const j=out.get(t).get(2*i+u.h0);if(j===undefined){counters.forced_missing_edges++;continue;}
   if(forced(t+1,j,u.x,u.y,code>>1)){m.set(k,eta+1);return true;}
  }
  m.set(k,0);return false;
 };
 const witness=(i,x,y,code)=>{
  const etas=[];for(let t=22;t<25;t++){const k=((i*19+x)*19+y)*8+code,entry=forcedMemo.get(t).get(k);assert(entry>0,"forced positive witness");const eta=entry-1,u=update(t,i,x,y,eta);etas.push(eta);i=out.get(t).get(2*i+u.h0);x=u.x;y=u.y;code>>=1;}
  return {eta22_23_24:etas,endpoint:{phase:25,old_index:i,first_extra:x,second_extra:y}};
 };
 const allowed=new Map();
 const allowedPairs=pi=>{
  if(allowed.has(pi))return allowed.get(pi);
  const p=incoming.preimages[pi],pairs=new Map();
  for(let x21=0;x21<19;x21++)for(let y21=0;y21<19;y21++)for(let eta21=0;eta21<2;eta21++){
   counters.incoming_second_column_choices++;
   const h1=Math.floor((y21+eta21)/10),h0=Math.floor((x21+h1)/10);if(h0!==p.c21)continue;
   const L1=Math.floor((x21+p.low21)/10),x22=(x21+p.low21)%10+(x21+h1)%10,y22=(y21+L1)%10+(y21+eta21)%10;
   if(deadOne(22,p.row22_index,x22))continue;
   const k=x22*19+y22;if(!pairs.has(k))pairs.set(k,{x22,y22,x21,y21,eta21,h21_at13:h1});
  }
  const r={preimage:pi,old_index:p.row22_index,parameter:[p.V,p.K,p.x,p.y],c21:p.c21,low21:p.low21,pairs:Array.from(pairs.values())};
  counters.distinct_allowed_pairs+=r.pairs.length;allowed.set(pi,r);return r;
 };
 const decisions=[],decisionMap=new Map();
 const check=(pi,wi)=>{
  const k=pi+"/"+wi;if(decisionMap.has(k)){counters.decision_cache_hits++;return decisionMap.get(k);}
  const p=incoming.preimages[pi],w=p.witnesses[wi],a=allowedPairs(pi),code=w.c22+2*w.c23+4*w.c24;
  assert(w.four_ok&&w.future_four_ok,"existing incoming premises");
  assert(out.get(22).get(2*p.row22_index+w.c22)===w.row23_index&&out.get(23).get(2*w.row23_index+w.c23)===w.row24_index,"same existing edges");
  let found=null;
  for(const pair of a.pairs)if(forced(22,p.row22_index,pair.x22,pair.y22,code)){found={...pair,...witness(p.row22_index,pair.x22,pair.y22,code)};break;}
  const d={preimage:pi,future:wi,parameter:a.parameter,old_index:p.row22_index,carries:[w.c22,w.c23,w.c24],feasible:found!==null,witness:found};
  decisions.push(d);decisionMap.set(k,d);return d;
 };
 let complete=true,stopped=null;
 try{for(const r of joint.records)for(const wi of r.retained_future)check(r.preimage,wi);}
 catch(e){if(e.message!=="TWO_COLUMN_BUDGET")throw e;complete=false;stopped={limit:maxStates,completed_decisions:decisions.length};}
 const records=[],dropped=[];
 for(const r of joint.records){const retained=r.retained_future.filter(wi=>{const d=decisionMap.get(r.preimage+"/"+wi);if(d&&d.feasible===false){dropped.push({phase16_record:r.phase16_record,preimage:r.preimage,future:wi});return false;}return true;});if(retained.length)records.push({...r,before_second_persistent_column:r.retained_future,retained_future:retained});}
 const liveKeys=new Set(records.map(r=>key(incoming.preimages[r.preimage]))),surviving=joint.surviving_parameters.filter(p=>liveKeys.has(key(p))),excluded=joint.surviving_parameters.filter(p=>!liveKeys.has(key(p)));
 const pop=m=>{let n=0;for(;m;m&=m-1)n++;return n;};
 let done=0,live=0;
 const levels=Array.from(memo,([phase,m])=>({phase,entries:Array.from(m,([k,r])=>{done+=pop(r.v);live+=pop(r.l);return [Math.floor(k/19),k%19,r.v,r.l,r.w];}).sort((a,b)=>a[0]-b[0]||a[1]-b[1])}));
 if(complete)assert(done===counters.new_future_states,"exact completed memo accounting");
 return{schema:"P196.same-incoming-and-forced-carries-second-persistent-column.v1",status:complete?"COMPUTATIONAL_ONLY_NOT_LEAN_VERIFIED":"INCOMPLETE_SAVED_MEMO_NO_UNFINISHED_NEGATIVE_CLAIMS",complete,stopped,counts:{prior_roots:joint.surviving_parameters.length,roots:surviving.length,new_exclusions:excluded.length,prior_records:joint.records.length,records:records.length,dropped_future_choices:dropped.length,unique_preimages:allowed.size,unique_decisions:decisions.length,completed_future_states:done,completed_future_live:live,completed_future_dead:done-live,...counters},surviving_parameters:surviving,new_excluded_parameters:excluded,records,dropped_future_choices:dropped,incoming_pairs:Array.from(allowed.values()),future_decisions:decisions,levels,forced_levels:Array.from(forcedMemo,([phase,m])=>({phase,entries:Array.from(m)})),qualification:"Necessary width>=14 continuation of exactly the remaining144 saved original15 contexts. Both extra columns use the SAME row and linked low/high carries. Phase21 generates both extras simultaneously; the SAME retained c22,c23,c24 are forced; phase53 is a free terminal relaxation. Saved one-column negatives are reused unchanged. Positive paths are not caps. Actual width14 coverage and every negative Lean certificate remain unproved.",old_census_replays:0,old_one_column_query_replays:0,Lean_invocations:0};
}

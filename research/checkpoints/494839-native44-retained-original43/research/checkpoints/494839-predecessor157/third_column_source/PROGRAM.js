function persistentThirdColumn(flat,leftRows,firstBase,firstDelta,twoBase,twoDelta,incoming,limits={}) {
 const assert=(p,m)=>{if(!p)throw Error("INPUT_OR_INVARIANT: "+m);};
 const key=p=>[p.V,p.K,p.x,p.y].join(",");
 const MASK=(1<<19)-1, pop=m=>{let n=0;for(;m;m&=m-1)n++;return n;};
 const integer=(x,lo,hi)=>Number.isSafeInteger(x)&&lo<=x&&x<=hi;
 const isMask=x=>integer(x,0,MASK);
 const cap={max_entered_states:2000000,max_memo_buckets:500000,
   max_transition_attempts:4000000,max_elapsed_ms:30000,...limits};
 assert(Object.keys(cap).length===4,"only the four declared resource limits");
 for(const [k,v]of Object.entries(cap))assert(integer(v,1,2000000000),"positive bounded limit "+k);
 assert(cap.max_entered_states<=2000000&&cap.max_memo_buckets<=500000&&
   cap.max_transition_attempts<=4000000&&cap.max_elapsed_ms<=30000,"no resource widening");
 assert(twoBase.complete===true,"completed inherited second-column query");
 assert(twoBase.surviving_parameters.length===140&&twoBase.records.length===596,"exact remaining140/596 scope");
 assert(leftRows.length===8&&leftRows.every(r=>r.length===20&&r.every(x=>integer(x,0,18))),"scalar-table shape; caller authenticates exact bytes");
 const stages=new Map(flat.filter(s=>s.phase>=22&&s.phase<=53).map(s=>[s.phase,s])),out=new Map();
 assert(stages.size===32,"all original stages22..53");
 for(let t=22;t<=53;t++){
   const s=stages.get(t);assert(s&&s.states.length>0,"original nonempty row stage");
   const depth=12-(Math.floor((t-1)/4)-5);
   assert(s.states.every(p=>p.length===depth&&p.every(x=>integer(x,0,18))),"natural retained depth and coefficient bounds");
   if(t===22)continue;
   const prev=stages.get(t-1),m=new Map();
   for(const e of s.edges){
     assert(e.length===3,"three-field original edge");const [i,c,j]=e;
     assert(integer(i,0,prev.states.length-1)&&integer(c,0,1)&&integer(j,0,s.states.length-1),"original edge index");
     assert(!m.has(2*i+c),"deterministic saved successor");m.set(2*i+c,j);
   }
   out.set(t-1,m);
 }
 const one=new Map();
 for(const l of firstBase.levels){
   const n=stages.get(l.phase)?.states.length;
   assert(n!==undefined&&!one.has(l.phase)&&l.visited.length===n&&l.live.length===n,"one-column stage shape");
   for(let i=0;i<n;i++)assert(isMask(l.visited[i])&&isMask(l.live[i])&&(l.live[i]&l.visited[i])===l.live[i],"one-column masks");
   one.set(l.phase,{v:l.visited.slice(),l:l.live.slice()});
 }
 assert(one.size===32&&firstDelta.memo_extension.length===32,"complete one-column levels");
 const oneDeltaPhases=new Set();
 for(const l of firstDelta.memo_extension){
   const m=one.get(l.phase);
   assert(m&&!oneDeltaPhases.has(l.phase)&&l.visited_added.length===m.v.length&&l.live_added.length===m.v.length,"one-column delta shape");oneDeltaPhases.add(l.phase);
   for(let i=0;i<m.v.length;i++){
     const v=l.visited_added[i],p=l.live_added[i];
     assert(isMask(v)&&isMask(p)&&(p&v)===p&&(m.v[i]&v)===0,"disjoint one-column delta");
     m.v[i]|=v;m.l[i]|=p;
   }
 }
 let oneCount=0;for(const m of one.values())for(const v of m.v)oneCount+=pop(v);
 assert(oneCount===124289&&oneCount===firstBase.counts.visited_states+firstDelta.counts.added_future_states,"124289 inherited one-column decisions");
 const two=new Map(Array.from(stages.keys(),t=>[t,new Map()]));
 function loadTwo(levels,extension){
   const phases=new Set();
   for(const l of levels){
     const m=two.get(l.phase),n=stages.get(l.phase)?.states.length;
     assert(m&&!phases.has(l.phase),"two-column phase");phases.add(l.phase);
     const seen=new Set();
     for(const row of l.entries){
       assert(row.length===5,"two-column five-field mask row");const [i,x,v,p,w]=row,k=i*19+x;
       assert(integer(i,0,n-1)&&integer(x,0,18)&&!seen.has(k),"two-column source key");seen.add(k);
       assert(isMask(v)&&isMask(p)&&isMask(w)&&(p&v)===p&&(w&p)===w,"two-column mask subsets");
       const old=m.get(k)||{v:0,l:0,w:0};
       assert(extension?(old.v&v)===0:!m.has(k),"disjoint inherited two-column classifications");
       m.set(k,{v:old.v|v,l:old.l|p,w:old.w|w});
     }
   }
   assert(phases.size===32,"complete two-column phase list");
 }
 loadTwo(twoBase.levels,false);loadTwo(twoDelta.memo_extension,true);
 let twoCount=0;for(const m of two.values())for(const r of m.values())twoCount+=pop(r.v);
 assert(twoCount===38020&&twoCount===twoBase.counts.completed_future_states+twoDelta.counts.new_states,"38020 inherited two-column decisions");
 const oldForced=new Map();
 for(const l of twoBase.forced_levels){
   assert(integer(l.phase,22,24)&&!oldForced.has(l.phase),"inherited forced phase");const m=new Map();
   for(const [k,v]of l.entries){
     assert(integer(k,0,stages.get(l.phase).states.length*19*19*8-1)&&integer(v,0,2)&&!m.has(k),"inherited forced decision");
     assert(k%8<(1<<(25-l.phase)),"remaining forced carry code");m.set(k,v);
   }
   oldForced.set(l.phase,m);
 }
 assert(oldForced.size===3,"all inherited forced stages");
 const originalDecisions=new Map(twoBase.future_decisions.map(d=>[d.preimage+"/"+d.future,d]));
 const inheritedPairSets=new Map(twoBase.incoming_pairs.map(a=>[a.preimage,new Set(a.pairs.map(p=>p.x22*19+p.y22))]));
 const rootKeys=new Set(twoBase.surviving_parameters.map(key));assert(rootKeys.size===140,"distinct remaining root labels");
 for(const r of twoBase.records){
   const p=incoming.preimages[r.preimage];
   assert(p&&rootKeys.has(key(p))&&p.row21.length===12&&integer(p.c21,0,1)&&integer(p.low21,0,1),"same retained incoming row");
   assert(integer(p.row22_index,0,stages.get(22).states.length-1)&&r.retained_future.length>0,"retained incoming source index");
   for(const wi of r.retained_future){
     const w=p.witnesses[wi],d=originalDecisions.get(r.preimage+"/"+wi);
     assert(w&&d?.feasible===true&&w.four_ok&&w.future_four_ok,"only completed prior positive context choices");
     assert(integer(w.c22,0,1)&&integer(w.c23,0,1)&&integer(w.c24,0,1),"same three incoming future bits");
     assert(out.get(22).get(2*p.row22_index+w.c22)===w.row23_index&&out.get(23).get(2*w.row23_index+w.c23)===w.row24_index,"same saved22/23 edges");
   }
 }
 const counters={one_column_classifications_reused:oneCount,two_column_classifications_reused:twoCount,
   known_one_column_dead_hits:0,known_two_column_dead_hits:0,known_forced_two_dead_hits:0,
   entered_future_states:0,entered_forced_states:0,reserved_memo_buckets:0,
   new_future_transitions:0,new_forced_transitions:0,new_future_missing_edges:0,
   new_forced_missing_edges:0,new_forced_carry_mismatches:0,new_terminal_states:0,
   future_cache_hits:0,forced_cache_hits:0,incoming_third_column_assignments:0,
   distinct_incoming_context_triples:0,distinct_preimage_triples:0,decision_cache_hits:0};
 const started=Date.now(),STOP=Symbol("THIRD_COLUMN_RESOURCE_BOUNDARY");let stopReason=null;
 function halt(reason){stopReason=reason;throw STOP;}
 function clockBudget(){if(Date.now()-started>=cap.max_elapsed_ms)halt("elapsed_ms");}
 function enterState(kind){clockBudget();if(counters.entered_future_states+counters.entered_forced_states>=cap.max_entered_states)halt("entered_states");counters[kind]++;}
 function reserveBucket(){if(counters.reserved_memo_buckets>=cap.max_memo_buckets)halt("memo_buckets");counters.reserved_memo_buckets++;}
 function transition(kind){clockBudget();if(counters.new_future_transitions+counters.new_forced_transitions>=cap.max_transition_attempts)halt("transition_attempts");counters[kind]++;}
 const norm=(p,c)=>{for(const x of p)c=Math.floor((x+c)/10);return c;},lowCache=new Map();
 function low(t,i){
   const k=t+"/"+i;if(lowCache.has(k))return lowCache.get(k);
   const p=stages.get(t).states[i],r=leftRows[t%8];
   const v=norm(p,norm(r.slice(0,Math.floor((t+3)/4)%20),norm(r.concat(r),0)));
   assert(integer(v,0,1),"actual-prefix low bit");lowCache.set(k,v);return v;
 }
 function lowerDead(t,i,x,y){
   const a=one.get(t),bx=1<<x;
   if((a.v[i]&bx)&&!(a.l[i]&bx)){counters.known_one_column_dead_hits++;return true;}
   const b=two.get(t).get(i*19+x),by=1<<y;
   if(b&&(b.v&by)&&!(b.l&by)){counters.known_two_column_dead_hits++;return true;}
   return false; // Missing entries and inherited positives do not decide the third column.
 }
 function update(t,i,x,y,z,eta){
   const p=stages.get(t).states[i],L=low(t,i);
   const h2=Math.floor((z+eta)/10),h1=Math.floor((y+h2)/10),h0=Math.floor((x+h1)/10);
   const L1=Math.floor((x+L)/10),L2=Math.floor((y+L1)/10),odd=t%2===1;
   const xp=(x+L)%10+(odd?(x+h1)%10:(p[p.length-1]+h0)%10);
   const yp=(y+L1)%10+(odd?(y+h2)%10:(x+h1)%10);
   const zp=(z+L2)%10+(odd?(z+eta)%10:(y+h2)%10);
   assert(integer(h0,0,1)&&integer(h1,0,1)&&integer(h2,0,1)&&integer(xp,0,18)&&integer(yp,0,18)&&integer(zp,0,18),"three linked-column bounds");
   return {h0,h1,h2,x:xp,y:yp,z:zp};
 }
 const memo=new Map(Array.from(stages.keys(),t=>[t,new Map()]));
 const forcedMemo=new Map([22,23,24].map(t=>[t,new Map()]));
 function future(t,i,x,y,z){
   if(lowerDead(t,i,x,y))return false;
   const m=memo.get(t),k=(i*19+x)*19+y,bit=1<<z;let r=m.get(k);
   if(r&&(r.v&bit)){counters.future_cache_hits++;return !!(r.l&bit);}
   enterState("entered_future_states");
   if(!r){reserveBucket();r={v:0,l:0,w:0};m.set(k,r);}
   let live=false,choice=0;
   if(t===53){live=true;counters.new_terminal_states++;}
   else for(let eta=0;eta<2;eta++){
     transition("new_future_transitions");const u=update(t,i,x,y,z,eta),j=out.get(t).get(2*i+u.h0);
     if(j===undefined){counters.new_future_missing_edges++;continue;}
     if(future(t+1,j,u.x,u.y,u.z)){live=true;choice=eta;break;}
   }
   // An interrupted branch reaches neither assignment: unfinished negatives are never cached.
   r.v|=bit;if(live){r.l|=bit;if(choice===1)r.w|=bit;}return live;
 }
 function forced(t,i,x,y,z,code){
   if(t===25)return future(t,i,x,y,z);
   if(lowerDead(t,i,x,y))return false;
   const oldKey=((i*19+x)*19+y)*8+code;
   if(oldForced.get(t).get(oldKey)===0){counters.known_forced_two_dead_hits++;return false;}
   const m=forcedMemo.get(t),k=(((i*19+x)*19+y)*19+z)*8+code;
   assert(Number.isSafeInteger(k),"exact forced-key integer");
   if(m.has(k)){const v=m.get(k);assert(v!==null,"no same-phase recursive pending entry");counters.forced_cache_hits++;return v>0;}
   enterState("entered_forced_states");reserveBucket();m.set(k,null);
   for(let eta=0;eta<2;eta++){
     transition("new_forced_transitions");const u=update(t,i,x,y,z,eta);
     if(u.h0!==(code&1)){counters.new_forced_carry_mismatches++;continue;}
     const j=out.get(t).get(2*i+u.h0);
     if(j===undefined){counters.new_forced_missing_edges++;continue;}
     if(forced(t+1,j,u.x,u.y,u.z,code>>1)){m.set(k,eta+1);return true;}
   }
   m.set(k,0);return false;
 }
 function witness(i,x,y,z,code){
   const etas=[];
   for(let t=22;t<25;t++){
     const k=(((i*19+x)*19+y)*19+z)*8+code,v=forcedMemo.get(t).get(k);
     assert(v>0,"completed positive forced witness");const eta=v-1,u=update(t,i,x,y,z,eta);
     etas.push(eta);i=out.get(t).get(2*i+u.h0);x=u.x;y=u.y;z=u.z;code>>=1;
   }
   return {eta22_23_24:etas,endpoint:{phase:25,old_index:i,first_extra:x,second_extra:y,third_extra:z}};
 }
 // For clock-zero phase21, the three new outputs depend on the retained row
 // only through its actual low12 and high12 bits. All source triples, not just
 // the single witnesses retained by the old two-column image, are included.
 const incomingContexts=new Map(),allowed=new Map();
 function incomingContext(c,L){
   const id=2*c+L;
   if(incomingContexts.has(id)){const old=incomingContexts.get(id);assert(old.complete,"complete shared incoming context");return old;}
   const ctx={id,c21:c,low21:L,complete:false,assignments:0,last_assignment:null,tripleMap:new Map()};incomingContexts.set(id,ctx);
   for(let a=0;a<19;a++)for(let b=0;b<19;b++)for(let d=0;d<19;d++)for(let eta=0;eta<2;eta++){
     clockBudget();counters.incoming_third_column_assignments++;ctx.assignments++;ctx.last_assignment=[a,b,d,eta];
     const h2=Math.floor((d+eta)/10),h1=Math.floor((b+h2)/10),h0=Math.floor((a+h1)/10);
     if(h0!==c)continue;
     const L1=Math.floor((a+L)/10),L2=Math.floor((b+L1)/10);
     const x=(a+L)%10+(a+h1)%10,y=(b+L1)%10+(b+h2)%10,z=(d+L2)%10+(d+eta)%10;
     const k=(x*19+y)*19+z;
     if(!ctx.tripleMap.has(k))ctx.tripleMap.set(k,{x22:x,y22:y,z22:z,
       extra21_12:a,extra21_13:b,extra21_14:d,eta21_15:eta,high21_13:h1,high21_14:h2});
   }
   ctx.complete=true;ctx.triples=Array.from(ctx.tripleMap.values());
   counters.distinct_incoming_context_triples+=ctx.triples.length;return ctx;
 }
 function allowedTriples(pi){
   if(allowed.has(pi)){const old=allowed.get(pi);assert(old.complete,"complete per-preimage projection");return old;}
   const p=incoming.preimages[pi],ctx=incomingContext(p.c21,p.low21),oldPairs=inheritedPairSets.get(pi);
   assert(oldPairs,"complete prior incoming pair image for this preimage");
   const a={preimage:pi,old_index:p.row22_index,parameter:[p.V,p.K,p.x,p.y],
     row21:p.row21.slice(),c21:p.c21,low21:p.low21,context:ctx.id,complete:false,scanned:0,candidate_indices:[]};
   allowed.set(pi,a);
   for(let n=0;n<ctx.triples.length;n++){
     clockBudget();const v=ctx.triples[n];a.scanned=n+1;
     if(lowerDead(22,p.row22_index,v.x22,v.y22))continue;
     assert(oldPairs.has(v.x22*19+v.y22),"third incoming projection belongs to exact old complete pair image");
     a.candidate_indices.push(n);
   }
   a.complete=true;counters.distinct_preimage_triples+=a.candidate_indices.length;return a;
 }
 const decisions=[],decisionMap=new Map();
 function check(pi,wi){
   const k=pi+"/"+wi;if(decisionMap.has(k)){counters.decision_cache_hits++;return decisionMap.get(k);}
   const p=incoming.preimages[pi],w=p.witnesses[wi],a=allowedTriples(pi),ctx=incomingContexts.get(a.context);
   const code=w.c22+2*w.c23+4*w.c24;let found=null;
   for(const n of a.candidate_indices){
     clockBudget();
     const q=ctx.triples[n];
     if(forced(22,p.row22_index,q.x22,q.y22,q.z22,code)){
       found={...q,incoming_context:a.context,incoming_context_index:n,...witness(p.row22_index,q.x22,q.y22,q.z22,code)};break;
     }
   }
   const d={preimage:pi,future:wi,parameter:a.parameter,old_index:p.row22_index,
     c21:p.c21,carries:[w.c22,w.c23,w.c24],feasible:found!==null,witness:found};
   decisions.push(d);decisionMap.set(k,d);return d;
 }
 let complete=true,stopped=null;
 try{for(const r of twoBase.records)for(const wi of r.retained_future)check(r.preimage,wi);}
 catch(e){if(e!==STOP)throw e;complete=false;stopped={reason:stopReason,limits:cap,completed_decisions:decisions.length};}
 const records=[],dropped=[];
 for(const r of twoBase.records){
   const retained=r.retained_future.filter(wi=>{
     const d=decisionMap.get(r.preimage+"/"+wi);
     if(d&&d.feasible===false){dropped.push({phase16_record:r.phase16_record,preimage:r.preimage,future:wi});return false;}
     return true; // A missing or interrupted decision retains the original alternative.
   });
   if(retained.length)records.push({...r,before_third_persistent_column:r.retained_future.slice(),retained_future:retained});
 }
 const liveKeys=new Set(records.map(r=>key(incoming.preimages[r.preimage])));
 const surviving=twoBase.surviving_parameters.filter(p=>liveKeys.has(key(p)));
 const excluded=twoBase.surviving_parameters.filter(p=>!liveKeys.has(key(p)));
 let done=0,live=0,forcedDone=0,forcedLive=0;
 const levels=Array.from(memo,([phase,m])=>({phase,entries:Array.from(m,([k,r])=>{
   if(!r.v)return null;done+=pop(r.v);live+=pop(r.l);
   return [Math.floor(k/361),Math.floor(k/19)%19,k%19,r.v,r.l,r.w];
 }).filter(Boolean).sort((a,b)=>a[0]-b[0]||a[1]-b[1]||a[2]-b[2])}));
 const forcedLevels=Array.from(forcedMemo,([phase,m])=>({phase,entries:Array.from(m).filter(([,v])=>{
   if(v===null)return false;forcedDone++;if(v>0)forcedLive++;return true;
 }).sort((a,b)=>a[0]-b[0]),unfinished_keys:Array.from(m).filter(([,v])=>v===null).map(([k])=>k).sort((a,b)=>a-b)}));
 if(complete){assert(done===counters.entered_future_states,"exact complete future accounting");assert(forcedDone===counters.entered_forced_states,"exact complete forced accounting");}
 assert(incomingContexts.size<=4&&counters.incoming_third_column_assignments<=54872,"four exact incoming carry contexts only");
 return {schema:"P196.same-incoming-and-forced-carries-third-persistent-column.v1",
   status:complete?"COMPUTATIONAL_ONLY_NOT_LEAN_VERIFIED":"INCOMPLETE_SAVED_MEMO_NO_UNFINISHED_NEGATIVE_CLAIMS",
   complete,stopped,limits:cap,elapsed_ms:Date.now()-started,
   counts:{prior_roots:140,roots:surviving.length,new_exclusions:excluded.length,
     prior_records:twoBase.records.length,records:records.length,dropped_future_choices:dropped.length,
     unique_preimages:allowed.size,unique_decisions:decisions.length,incoming_contexts:incomingContexts.size,
     completed_future_states:done,completed_future_live:live,completed_future_dead:done-live,
     completed_forced_states:forcedDone,completed_forced_live:forcedLive,completed_forced_dead:forcedDone-forcedLive,
     unfinished_entered_states:counters.entered_future_states+counters.entered_forced_states-done-forcedDone,...counters},
   surviving_parameters:surviving,new_excluded_parameters:excluded,records,dropped_future_choices:dropped,
   incoming_contexts:Array.from(incomingContexts.values(),c=>({id:c.id,c21:c.c21,low21:c.low21,
     complete:c.complete,assignments:c.assignments,last_assignment:c.last_assignment,
     triples:c.triples||Array.from(c.tripleMap.values())})),
   incoming_preimages:Array.from(allowed.values()),future_decisions:decisions,levels,forced_levels:forcedLevels,
   qualification:"Necessary width>=15 continuation of the exact remaining140 saved original15 contexts. Every new source triple belongs to the SAME phase21 row with its original low12/high12 pair; its three outputs share nested carries. The SAME retained c22,c23,c24 are forced before unrestricted later carries. All124289 one-column and38020 two-column classifications are read-only; only completed negatives prune, and unknown projections are never recomputed. Phase53 is freely live. Positive paths are not whole caps. Negative conclusions remain computational until exact actual-row and finite completeness proofs pass. No width15 conclusion is inferred from the unchanged original15 premises.",
   old_one_column_query_replays:0,old_two_column_query_replays:0,old_transition_model_invocations:0,
   old_census_replays:0,Lean_invocations:0};
}

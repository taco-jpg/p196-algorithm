function sparseUnforcedThirdColumn(flat,leftRows,firstBase,firstDelta,twoBase,twoDelta,thirdBase,lookup,limits={}) {
 const assert=(p,m)=>{if(!p)throw Error("INPUT_OR_INVARIANT: "+m);};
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
 const REQUIRED={one_base:"d5e9fa65544e5cf19fa7b282b784d9355fa9faff",
   one_delta:"a700b0bee8f6376202ec0bb2f8c1720c879b87ad",two_base:"35d8a3788fbd6594bf5ad5bd02ec34e0193b73f8",
   two_delta:"8606d092da1cdd20e510c5024faf03a69cb0787a",flat:"d28845cb5f2c91f06c0fdbfc08d9fdc8d7f2c5ee",
   third:"178c001ffe5daaee40e45d1480488d3a064fe692"};
 for(const [name,git]of Object.entries(REQUIRED))assert(lookup.inputs?.[name]?.pin?.git_blob===git,"exact lookup input identity "+name);
 assert(lookup.status==="COMPLETE_LOOKUP_ONLY_NOT_A_NEW_FEASIBILITY_QUERY"&&lookup.total_initial_triples===27436,"exact lookup scope");
 assert(thirdBase.complete===true&&thirdBase.stopped===null,"completed inherited third-column query");
 const baseThree=new Map(Array.from(stages.keys(),t=>[t,new Map()]));
 const phasesThree=new Set();let inheritedThree=0,inheritedThreeLive=0,inheritedThreeBuckets=0;
 for(const level of thirdBase.levels){
   const m=baseThree.get(level.phase),n=stages.get(level.phase)?.states.length;
   assert(m&&!phasesThree.has(level.phase),"unique inherited third phase");phasesThree.add(level.phase);
   for(const row of level.entries){
     assert(row.length===6,"inherited third six-field row");const [i,x,y,v,l,w]=row,k=(i*19+x)*19+y;
     assert(integer(i,0,n-1)&&integer(x,0,18)&&integer(y,0,18)&&!m.has(k),"inherited third key");
     assert(isMask(v)&&v>0&&isMask(l)&&isMask(w)&&(l&v)===l&&(w&l)===w,"inherited third masks");
     const o=one.get(level.phase),q=two.get(level.phase).get(i*19+x);
     const projectedDead=((o.v[i]&(1<<x))&&!(o.l[i]&(1<<x)))||(q&&(q.v&(1<<y))&&!(q.l&(1<<y)));
     assert(!l||!projectedDead,"no inherited positive contradicts a shorter negative");
     m.set(k,{v,l,w});inheritedThree+=pop(v);inheritedThreeLive+=pop(l);inheritedThreeBuckets++;
   }
 }
 assert(phasesThree.size===32&&inheritedThree===66547&&inheritedThreeLive===7144,"exact66547 inherited third classifications");
 assert(thirdBase.counts.completed_future_states===inheritedThree&&thirdBase.counts.completed_future_live===inheritedThreeLive,"inherited third accounting");
 // Forced decisions remain a separate, authenticated history. No forced
 // decision is read by future(), and no incoming code is a root premise.
 function validateForcedHistory(levels,extras,expected){
   const phases=new Set();let count=0;
   for(const level of levels){
     assert(integer(level.phase,22,24)&&!phases.has(level.phase),"retained forced history phase");phases.add(level.phase);
     assert(!level.unfinished_keys||level.unfinished_keys.length===0,"retained forced history complete");
     const seen=new Set(),bound=stages.get(level.phase).states.length*19**extras*8;
     for(const row of level.entries){
       assert(row.length===2,"retained forced history pair");const [k,v]=row;
       assert(integer(k,0,bound-1)&&integer(v,0,2)&&!seen.has(k)&&k%8<(1<<(25-level.phase)),"retained forced history identity");
       seen.add(k);count++;
     }
   }
   assert(phases.size===3&&count===expected,"retained forced history count");return count;
 }
 const ignoredForcedTwo=validateForcedHistory(twoBase.forced_levels,2,73115);
 const ignoredForcedThree=validateForcedHistory(thirdBase.forced_levels,3,66624);
 const expected=[{p:[6,0,0,1],i:134,dead:5415,unknown:1444,x:[3,9,12,18]},
   {p:[6,0,0,10],i:143,dead:5776,unknown:1083,x:[3,12,18]},
   {p:[6,0,5,4],i:156,dead:5776,unknown:1083,x:[0,5,14]},
   {p:[14,1,0,0],i:931,dead:6137,unknown:722,x:[9,18]}];
 assert(lookup.roots.length===4,"four exact sparse roots");
 const roots=[];let scheduled=0,preservedNegative=0;
 for(let ri=0;ri<4;ri++){
   const r=lookup.roots[ri],e=expected[ri];
   assert(JSON.stringify(r.parameter)===JSON.stringify(e.p)&&r.old_index===e.i,"ordered root identity");
   assert(JSON.stringify(r.seed)===JSON.stringify(stages.get(22).states[e.i]),"same retained phase22 row");
   assert(r.masks.length===361&&r.all_saved_memos_masks.length===361,"complete root mask rows");
   const seen=new Set(),masks=[];let dead=0,unknown=0;
   for(let mi=0;mi<r.masks.length;mi++){
     const row=r.masks[mi];assert(row.length===7,"lookup mask row");const [x,y,d1,d2,d3,live,u]=row;
     assert(integer(x,0,18)&&integer(y,0,18)&&!seen.has(19*x+y),"unique lookup pair");seen.add(19*x+y);
     assert([d1,d2,d3,live,u].every(isMask)&&d2===0&&d3===0&&live===0,"exact original classification sources");
     const ov=one.get(22),oneDead=!!(ov.v[e.i]&(1<<x))&&!(ov.l[e.i]&(1<<x));
     assert(d1===(oneDead?MASK:0)&&u===(e.x.includes(x)?MASK:0)&&(d1|u)===MASK&&(d1&u)===0,"all known negatives and exact unknown grid");
     assert(JSON.stringify(r.all_saved_memos_masks[mi])===JSON.stringify([x,y,d1,0,u]),"eight-code lookup did not add an unforced claim");
     const tw=two.get(22).get(e.i*19+x),th=baseThree.get(22).get((e.i*19+x)*19+y);
     assert(!u||(!(tw&&(tw.v&(1<<y))&&!(tw.l&(1<<y)))&&!(th&&th.v&u)),"only unclassified unforced triples scheduled");
     dead+=pop(d1);unknown+=pop(u);masks.push({x,y,prior_dead:d1,requested:u,completed:0,live:0});
   }
   assert(dead===e.dead&&unknown===e.unknown,"per-root sparse counts");scheduled+=unknown;preservedNegative+=dead;
   roots.push({parameter:e.p.slice(),old_index:e.i,seed:r.seed.slice(),masks,first_positive:null});
 }
 assert(scheduled===4332&&preservedNegative===23104,"exact4332/23104 boundary");
 const counters={one_column_classifications_reused:oneCount,two_column_classifications_reused:twoCount,
   third_column_classifications_reused:inheritedThree,known_one_column_dead_hits:0,known_two_column_dead_hits:0,
   inherited_third_hits:0,inherited_third_dead_hits:0,inherited_third_live_hits:0,
   entered_future_states:0,reserved_memo_buckets:0,new_future_transitions:0,new_future_missing_edges:0,
   new_terminal_states:0,future_cache_hits:0,root_triples_completed:0};
 const started=Date.now(),STOP=Symbol("SPARSE_UNFORCED_THIRD_RESOURCE_BOUNDARY");let stopReason=null;
 function halt(reason){stopReason=reason;throw STOP;}
 function clockBudget(){if(Date.now()-started>=cap.max_elapsed_ms)halt("elapsed_ms");}
 function enterState(){clockBudget();if(counters.entered_future_states>=cap.max_entered_states)halt("entered_states");counters.entered_future_states++;}
 function reserveBucket(){if(counters.reserved_memo_buckets>=cap.max_memo_buckets)halt("memo_buckets");counters.reserved_memo_buckets++;}
 function transition(){clockBudget();if(counters.new_future_transitions>=cap.max_transition_attempts)halt("transition_attempts");counters.new_future_transitions++;}
 const oneReferences=new Set(),twoReferences=new Set(),thirdReferences=new Set();
 const norm=(p,c)=>{for(const x of p)c=Math.floor((x+c)/10);return c;},lowCache=new Map();
 function low(t,i){
   const k=t+"/"+i;if(lowCache.has(k))return lowCache.get(k);
   const p=stages.get(t).states[i],r=leftRows[t%8];
   const v=norm(p,norm(r.slice(0,Math.floor((t+3)/4)%20),norm(r.concat(r),0)));
   assert(integer(v,0,1),"actual-prefix low bit");lowCache.set(k,v);return v;
 }
 function lowerDead(t,i,x,y){
   const a=one.get(t),bx=1<<x;
   if((a.v[i]&bx)&&!(a.l[i]&bx)){counters.known_one_column_dead_hits++;oneReferences.add([t,i,x].join(","));return true;}
   const b=two.get(t).get(i*19+x),by=1<<y;
   if(b&&(b.v&by)&&!(b.l&by)){counters.known_two_column_dead_hits++;twoReferences.add([t,i,x,y].join(","));return true;}
   return false;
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
 const memo=new Map(Array.from(stages.keys(),t=>[t,new Map()])),pending=new Set();
 function future(t,i,x,y,z){
   if(lowerDead(t,i,x,y))return false;
   const k=(i*19+x)*19+y,bit=1<<z,old=baseThree.get(t).get(k);
   if(old&&(old.v&bit)){
     counters.inherited_third_hits++;
     if(old.l&bit){counters.inherited_third_live_hits++;return true;}
     counters.inherited_third_dead_hits++;thirdReferences.add([t,i,x,y,z].join(","));return false;
   }
   const m=memo.get(t);let r=m.get(k);
   if(r&&(r.v&bit)){counters.future_cache_hits++;return !!(r.l&bit);}
   const activeKey=[t,i,x,y,z].join(",");assert(!pending.has(activeKey),"strictly increasing phase recursion");
   enterState();pending.add(activeKey);
   if(!r){reserveBucket();r={v:0,l:0,w:0};m.set(k,r);}
   let live=false,choice=0;
   if(t===53){live=true;counters.new_terminal_states++;}
   else for(let eta=0;eta<2;eta++){
     transition();const u=update(t,i,x,y,z,eta),j=out.get(t).get(2*i+u.h0);
     if(j===undefined){counters.new_future_missing_edges++;continue;}
     if(future(t+1,j,u.x,u.y,u.z)){live=true;choice=eta;break;}
   }
   // No partial negative reaches this assignment. A positive terminates at
   // an actual saved path to53 or a completed inherited positive memo entry.
   assert(!old||(old.v&bit)===0,"no inherited third state is overwritten");
   r.v|=bit;if(live){r.l|=bit;if(choice===1)r.w|=bit;}pending.delete(activeKey);return live;
 }
 let complete=true,stopped=null;
 try{
   for(const root of roots)for(const row of root.masks)for(let z=0;z<19;z++){
     const bit=1<<z;if(!(row.requested&bit))continue;
     clockBudget();const live=future(22,root.old_index,row.x,row.y,z);
     row.completed|=bit;if(live){row.live|=bit;if(root.first_positive===null)root.first_positive=[row.x,row.y,z];}
     counters.root_triples_completed++;
   }
 }catch(e){if(e!==STOP)throw e;complete=false;stopped={reason:stopReason,limits:cap,completed_root_triples:counters.root_triples_completed};}
 const lex=(a,b)=>{for(let i=0;i<Math.min(a.length,b.length);i++)if(a[i]!==b[i])return a[i]-b[i];return a.length-b.length;};
 let done=0,newLive=0;
 const extension=Array.from(memo,([phase,m])=>({phase,entries:Array.from(m,([k,r])=>{
   if(!r.v)return null;const old=baseThree.get(phase).get(k);
   assert(!old||(old.v&r.v)===0,"disjoint new versus inherited third masks");
   done+=pop(r.v);newLive+=pop(r.l);
   return [Math.floor(k/361),Math.floor(k/19)%19,k%19,r.v,r.l,r.w];
 }).filter(Boolean).sort(lex)}));
 const resultRoots=roots.map(root=>{
   let deadBefore=0,deadAdded=0,live=0,unknown=0;
   const masks=root.masks.map(row=>{
     const dead=row.completed&~row.live,pendingMask=row.requested&~row.completed;
     assert((row.completed&row.requested)===row.completed&&(row.live&row.completed)===row.live,"root result subsets");
     assert((row.prior_dead|dead|row.live|pendingMask)===MASK,"full initial family remains classified or unknown");
     deadBefore+=pop(row.prior_dead);deadAdded+=pop(dead);live+=pop(row.live);unknown+=pop(pendingMask);
     return [row.x,row.y,row.prior_dead,dead,row.live,pendingMask];
   });
   assert(deadBefore+deadAdded+live+unknown===6859,"all6859 original initial triples retained");
   return {parameter:root.parameter,old_index:root.old_index,seed:root.seed,masks,
     known_dead_before:deadBefore,new_dead:deadAdded,known_dead:deadBefore+deadAdded,
     known_live:live,unknown,total:6859,first_positive:root.first_positive,
     all_unforced_extensions_closed:deadBefore+deadAdded===6859,
     status:live?"POSITIVE_PARTIAL_PATH_OBSTRUCTS_UNCONDITIONAL_CLOSURE":unknown?"INCOMPLETE_UNKNOWN_RETAINED":"COMPUTATIONAL_UNFORCED_FAMILY_CLOSED"};
 });
 assert(resultRoots.reduce((n,r)=>n+r.known_dead_before,0)===23104,"all23104 old projected negatives unchanged");
 assert(resultRoots.reduce((n,r)=>n+r.new_dead+r.known_live,0)===counters.root_triples_completed,"root decision accounting");
 assert(done+pending.size===counters.entered_future_states,"all entered states completed or explicitly pending");
 if(complete)assert(counters.root_triples_completed===4332&&pending.size===0,"complete sparse domain only");
   const decode=s=>Array.from(s,k=>k.split(",").map(Number)).sort(lex);
 return {schema:"P196.sparse-unforced-third-column-increment.v1",
   status:complete?"COMPUTATIONAL_ONLY_NOT_LEAN_VERIFIED":"INCOMPLETE_COMPLETED_MEMO_SAVED_NO_PENDING_NEGATIVES",
   complete,stopped,limits:cap,elapsed_ms:Date.now()-started,
   inherited_inputs:REQUIRED,lookup_git_blob:"e8c40f9739f077bf99dde5abe68d9eeae1099783",
   retained_forced_history:{two_column:ignoredForcedTwo,third_column:ignoredForcedThree,
     used_in_unforced_recurrence:false,preserved_by_exact_original_input_references:true},
   counts:{initial_roots:4,initial_triples:27436,known_negative_triples_preserved:23104,
     sparse_initial_triples:scheduled,completed_new_future_states:done,new_future_live:newLive,
     new_future_dead:done-newLive,unfinished_states:pending.size,inherited_third_buckets:inheritedThreeBuckets,
     all_unforced_families_closed:resultRoots.filter(r=>r.all_unforced_extensions_closed).length,
     positive_partial_roots:resultRoots.filter(r=>r.known_live>0).length,...counters},
   roots:resultRoots,memo_extension:extension,unfinished_keys:decode(pending),
   root_mask_columns:["first_extra","second_extra","old_projected_dead","new_dead","live","unknown"],
   dependency_references:{one_column_negative:decode(oneReferences),two_column_negative:decode(twoReferences),
     inherited_three_column_negative:decode(thirdReferences)},
   incoming_conditioned_result_unchanged:true,
   qualification:"Four exact phase22 roots with width>=15 and arbitrary three extras in0..18. This unforced root contract has no phase21-preimage restriction and no c22/c23/c24 code. Only the4332 saved unknown triples are queried;23104 old negative projections remain unchanged. The completed66547 unforced third decisions are imported read-only; forced histories are retained but never used to decide an unforced state. Unknown shorter projections do not cause a shorter search, and shorter positives do not imply a positive third path. Phase53 becomes freely live only after a saved path reaches it. Positive partial paths are not whole caps and do not refute the incoming-conditioned exclusion. Negative computational results require later exact finite completeness and actual-row proofs. No width15 conclusion is inferred from the old width12 premises.",
   continuation_rule:"If incomplete, a separately reviewed continuation must import every completed memo_extension entry and must not restart this increment or67be.",
   old_one_column_query_replays:0,old_two_column_query_replays:0,old_third_column_query_replays:0,
   incoming_image_enumerations:0,forced_code_searches:0,old_transition_model_invocations:0,
   old_census_replays:0,Lean_invocations:0};
}

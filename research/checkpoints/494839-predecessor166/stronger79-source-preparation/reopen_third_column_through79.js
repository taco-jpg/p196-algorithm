function reopenThirdColumnThrough79(flat,leftRows,firstBase,firstDelta,twoBase,twoDelta,thirdBase,thirdDelta,lateBase,projection,resumes,terminal79,terminalJoin,limits={}) {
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
 const stages=new Map(flat.filter(s=>s.phase>=22&&s.phase<=65).map(s=>[s.phase,s])),out=new Map();
 assert(stages.size===44,"all original stages22..65");
 for(let t=22;t<=65;t++){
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
 assert(thirdBase.complete===true&&thirdBase.surviving_parameters.length===136&&thirdBase.records.length===575,"completed third136/575");
 assert(thirdDelta.complete===true&&thirdDelta.counts.completed_new_future_states===8843,"completed sparse8843");
 assert(lateBase.complete===true&&lateBase.counts.completed_states===8227&&lateBase.roots.length===219,"completed late8227/219");
 const oldThird=new Map(Array.from({length:32},(_,n)=>[22+n,new Map()]));
 function loadThird(levels,extension){
   const phases=new Set();
   for(const l of levels){
     const m=oldThird.get(l.phase),n=stages.get(l.phase)?.states.length;
     assert(m&&!phases.has(l.phase),"third inherited phase");phases.add(l.phase);
     const seen=new Set();
     for(const row of l.entries){
       assert(row.length===6,"third mask row");const[i,x,y,v,p,w]=row,k=(i*19+x)*19+y;
       assert(integer(i,0,n-1)&&integer(x,0,18)&&integer(y,0,18)&&!seen.has(k),"third inherited key");seen.add(k);
       assert(isMask(v)&&isMask(p)&&isMask(w)&&(p&v)===p&&(w&p)===w,"third masks");
       const r=m.get(k)||{v:0,l:0,w:0};
       assert(extension?(r.v&v)===0:!m.has(k),"disjoint inherited third masks");
       m.set(k,{v:r.v|v,l:r.l|p,w:r.w|w});
     }
   }
   assert(phases.size===32,"all inherited third phases");
 }
 loadThird(thirdBase.levels,false);loadThird(thirdDelta.memo_extension,true);
 let thirdCount=0,thirdDead=0;
 for(const m of oldThird.values())for(const r of m.values()){thirdCount+=pop(r.v);thirdDead+=pop(r.v&~r.l);}
 assert(thirdCount===75390&&thirdDead===67893,"66547+8843 inherited third classifications");
 const oldThirdForced=new Map();
 for(const l of thirdBase.forced_levels){
   assert(integer(l.phase,22,24)&&!oldThirdForced.has(l.phase)&&l.unfinished_keys.length===0,"completed inherited third forced phase");
   const m=new Map();
   for(const[k,v]of l.entries){
     assert(integer(k,0,stages.get(l.phase).states.length*6859*8-1)&&integer(v,0,2)&&!m.has(k),"old third forced entry");
     assert(k%8<(1<<(25-l.phase)),"remaining third forced code");m.set(k,v);
   }
   oldThirdForced.set(l.phase,m);
 }
 assert(oldThirdForced.size===3,"all old third forced phases");
 const late=new Map();let lateCount=0,lateLive=0;
 for(const l of lateBase.levels){
   assert(integer(l.phase,53,65)&&!late.has(l.phase),"late phase");const m=new Map(),n=stages.get(l.phase).states.length;
   for(const row of l.entries){
     assert(row.length===7,"late saved entry");const[i,x,y,z,v,eta]=row,k=(i*19+x)*19+y,bit=1<<z;
     assert(integer(i,0,n-1)&&[x,y,z].every(q=>integer(q,0,18))&&integer(v,0,1),"late key/bounds");
     assert(v?(l.phase===65?eta===-1:integer(eta,0,1)):eta===-1,"late exact choice status");
     const r=m.get(k)||{v:0,l:0,w:0};assert(!(r.v&bit),"unique late key");
     r.v|=bit;if(v){r.l|=bit;if(eta===1)r.w|=bit;}m.set(k,r);lateCount++;lateLive+=v;
   }
   late.set(l.phase,m);
 }
 assert(late.size===13&&lateCount===8227&&lateLive===13,"exact inherited late records");
 const contexts=new Map(),preimages=new Map();let contextTriples=0,candidateIndices=0;
 for(const c of thirdBase.incoming_contexts){
   assert(c.complete&&integer(c.id,0,3)&&c.id===2*c.c21+c.low21&&!contexts.has(c.id),"completed same incoming context");
   assert(c.triples.every(q=>[q.x22,q.y22,q.z22,q.extra21_12,q.extra21_13,q.extra21_14].every(v=>integer(v,0,18))),"saved incoming coefficient bounds");
   contexts.set(c.id,c);contextTriples+=c.triples.length;
 }
 for(const a of thirdBase.incoming_preimages){
   const c=contexts.get(a.context);assert(a.complete&&c&&!preimages.has(a.preimage),"complete unique incoming preimage");
   assert(a.c21===c.c21&&a.low21===c.low21&&a.row21.length===12&&integer(a.old_index,0,stages.get(22).states.length-1),"same original incoming binding");
   let prev=-1;for(const n of a.candidate_indices){assert(integer(n,0,c.triples.length-1)&&n>prev,"saved candidate indices, no enumeration");prev=n;}
   preimages.set(a.preimage,a);candidateIndices+=a.candidate_indices.length;
 }
 assert(contexts.size===4&&contextTriples===25382&&preimages.size===146&&candidateIndices===533546,"exact saved incoming scope");
 const originals=new Map();
 for(const d of thirdBase.future_decisions){
   const k=d.preimage+"/"+d.future,a=preimages.get(d.preimage);
   assert(!originals.has(k)&&a&&JSON.stringify(d.parameter)===JSON.stringify(a.parameter)&&d.old_index===a.old_index&&d.c21===a.c21,"old decision incoming binding");
   assert(d.carries.length===3&&d.carries.every(c=>integer(c,0,1))&&typeof d.feasible==="boolean","old same forced carries");originals.set(k,d);
 }
 assert(originals.size===549&&thirdBase.future_decisions.filter(d=>d.feasible).length===527,"527 positive/22 negative old decisions");
 const rootKeys=new Set(thirdBase.surviving_parameters.map(key));
 for(const r of thirdBase.records){
   const a=preimages.get(r.preimage);assert(a&&rootKeys.has(a.parameter.join(","))&&r.retained_future.length>0,"remaining original136 record");
   for(const w of r.retained_future)assert(originals.get(r.preimage+"/"+w)?.feasible===true,"only old retained positive decisions");
 }
 assert(projection.summary.decisions===549&&projection.summary.roots_with_chosen_continuation65===1,"frozen saved-witness projection");
 const projected=new Map(projection.decisions.map(d=>[d.preimage+"/"+d.future,d]));
 assert(projected.size===549,"unique projected decisions");
 assert(Array.isArray(resumes)&&resumes.length===2,"exact two authenticated free65 histories, in chronological order");
 const resumedFuture=new Map(Array.from(stages.keys(),t=>[t,new Map()]));
 const resumedForced=new Map([22,23,24].map(t=>[t,new Map()]));
 const resumedDecisions=new Map();let resumedFutureCount=0,resumedForcedCount=0;
 for(const history of resumes){
   assert(history.schema==="P196.sparse-third-column-reopening-through65.v1"||history.schema==="P196.sparse-third-column-resume-through65.v1","same65 snapshot schema");
   assert(history.status==="INCOMPLETE_SAVED_MEMO_NO_UNFINISHED_NEGATIVE_CLAIMS"&&!history.complete,"only partial saved histories");
   const phases=new Set();let historyFuture=0,historyForced=0;
   for(const l of history.memo_extension){
     const m=resumedFuture.get(l.phase),n=stages.get(l.phase)?.states.length;
     assert(m&&!phases.has(l.phase),"unique same-horizon future phase");phases.add(l.phase);
     const seen=new Set();
     for(const row of l.entries){
       assert(row.length===6,"resume future mask row");const[i,x,y,v,p,w]=row,k=(i*19+x)*19+y;
       assert(integer(i,0,n-1)&&integer(x,0,18)&&integer(y,0,18)&&!seen.has(k),"resume future coordinates");seen.add(k);
       assert(isMask(v)&&isMask(p)&&isMask(w)&&(p&v)===p&&(w&p)===w,"resume future masks");
       const old=m.get(k)||{v:0,l:0,w:0};
       assert((old.v&v)===0,"history future deltas are disjoint");
       assert(!((late.get(l.phase)?.get(k)?.v||0)&v),"resume deltas exclude retained late states");
       m.set(k,{v:old.v|v,l:old.l|p,w:old.w|w});historyFuture+=pop(v);
     }
   }
   assert(phases.size===44&&historyFuture===history.counts.completed_future_states,"complete44-phase exported decision accounting");
   const forcedPhases=new Set();
   for(const l of history.forced_extension){
     const m=resumedForced.get(l.phase);assert(m&&!forcedPhases.has(l.phase),"unique resumed forced phase");forcedPhases.add(l.phase);
     for(const[k,v]of l.entries){
       assert(integer(k,0,stages.get(l.phase).states.length*6859*8-1)&&integer(v,0,2)&&!m.has(k),"completed disjoint forced decision");
       assert(k%8<(1<<(25-l.phase)),"resumed forced carry code");m.set(k,v);historyForced++;
     }
   }
   assert(forcedPhases.size===3&&historyForced===history.counts.completed_forced_states,"complete resumed forced accounting");
   resumedFutureCount+=historyFuture;resumedForcedCount+=historyForced;
   const priorKeys=Array.from(resumedDecisions.keys()),currentKeys=new Set();
   for(const d of history.future_decisions){
     const k=d.preimage+"/"+d.future,o=originals.get(k);
     assert(o&&!currentKeys.has(k)&&typeof d.feasible==="boolean","unique completed horizon decision");currentKeys.add(k);
     assert(d.old_index===o.old_index&&d.c21===o.c21&&JSON.stringify(d.parameter)===JSON.stringify(o.parameter)&&JSON.stringify(d.carries)===JSON.stringify(o.carries),"unchanged original incoming decision context");
     const previous=resumedDecisions.get(k);
     if(previous)assert(JSON.stringify(previous)===JSON.stringify(d),"completed decision is unchanged across snapshots");
     else resumedDecisions.set(k,d);
   }
   assert(priorKeys.every(k=>currentKeys.has(k))&&currentKeys.size===history.counts.unique_decisions,"all earlier completed decisions retained");
 }
 const resumeLast=resumes[resumes.length-1],resumeCursor=resumeLast.stopped?.active_decision;
 assert(resumeCursor&&integer(resumeCursor.preimage,0,1000000)&&integer(resumeCursor.future,0,1000000),"exact active resume decision");
 const cursorKey=resumeCursor.preimage+"/"+resumeCursor.future,cursorSource=preimages.get(resumeCursor.preimage);
 assert(originals.get(cursorKey)?.feasible===true&&!resumedDecisions.has(cursorKey)&&cursorSource,"interrupted decision is not completed");
 assert(integer(resumeCursor.candidate_position,0,cursorSource.candidate_indices.length-1)&&resumeCursor.completed_candidates===resumeCursor.candidate_position,"exact completed candidate prefix");
 const cp=resumeCursor.candidate_position,ci=resumeCursor.last_candidate_index;
 assert(ci===cursorSource.candidate_indices[cp]||(cp===0?ci===null:ci===cursorSource.candidate_indices[cp-1]),"cursor retained across an inside-branch or pre-candidate interruption");
 assert(resumedDecisions.size===resumeLast.counts.unique_decisions&&resumedDecisions.size<549,"strict remaining work");
 // Reading this authenticated complete table does not replay its census.
 assert(resumedFutureCount===1458777&&resumedForcedCount===827443&&resumedDecisions.size===441,
   "exact completed free65 history scope");
 assert(terminal79.schema==="p196-terminal65-four-prefix-through79-result-v1"&&
   terminal79.complete===true&&terminal79.forward_complete===true&&terminal79.stopped===null&&terminal79.active===null,
   "complete authenticated terminal79 census");
 assert(terminal79.counts.initial_universe===6859&&terminal79.counts.live_roots===45&&
   terminal79.counts.dead_roots===6814&&terminal79.counts.unknown_roots===0,
   "complete6859 terminal classification,45 positive");
 assert(terminal79.roots.length===6859&&terminal79.layers.length===15&&terminal79.witnesses.length===45,
   "terminal table and witness shapes");
 assert(stages.get(65).states.length===1&&JSON.stringify(stages.get(65).states[0])==="[5]",
   "same full four-prefix at phase65");
 const terminalRecords=new Map(),terminalPaths=new Map();let terminalPositiveCount=0;
 for(let i=0;i<6859;i++){
   const r=terminal79.roots[i],q=[5,Math.floor(i/361),Math.floor(i/19)%19,i%19];
   assert(JSON.stringify(r.prefix)===JSON.stringify(q)&&typeof r.feasible==="boolean",
     "exact exhaustive terminal input indexing");
   assert(r.status===(r.feasible?"PREFIX_PATH_EXISTS":"NO_GUARDED_PREFIX_PATH"),"terminal label qualification");
   assert(JSON.stringify(terminal79.layers[0].rows[i])===JSON.stringify(q)&&terminal79.layers[0].live[i]===r.feasible,
     "same terminal root and layer label");
   terminalRecords.set(q.join(","),{root_index:i,prefix:r.prefix,feasible:r.feasible});terminalPositiveCount+=r.feasible?1:0;
 }
 assert(terminalPositiveCount===45,"exact retained terminal positive count");
 for(const w of terminal79.witnesses){
   assert(integer(w.root_index,0,6858)&&terminal79.roots[w.root_index].feasible===true&&
     !terminalPaths.has(w.root_index)&&w.path.length===15,"one complete recorded witness per positive terminal");
   let index=w.root_index;
   for(let t=65;t<=79;t++){
     const l=terminal79.layers[t-65],p=w.path[t-65];
     assert(l.phase===t&&p.phase===t&&p.row===index&&l.live[index]===true&&
       JSON.stringify(p.prefix)===JSON.stringify(l.rows[index]),"same saved terminal witness row");
     if(t===79){assert(p.inward===null,"no outgoing79 condition");break;}
     const c=l.chosen[index],e=l.obligations[2*index+c];
     assert(integer(c,0,1)&&p.inward===c&&e.source_index===index&&e.inward===c&&
       e.partial_edge===true&&e.target_head_guard===true&&integer(e.target_index,0,terminal79.layers[t-64].rows.length-1),
       "recorded audited terminal witness edge");
     index=e.target_index;
   }
   terminalPaths.set(w.root_index,w.path);
 }
 function terminal65Info(i,x,y,z){
   assert(integer(i,0,stages.get(65).states.length-1)&&[x,y,z].every(v=>integer(v,0,18)),"bounded actual terminal coordinates");
   const q=stages.get(65).states[i].concat([x,y,z]),r=terminalRecords.get(q.join(","));
   assert(r&&q.length===4,"complete terminal oracle, never missing-as-false");return r;
 }
 assert(terminalJoin.schema==="P196.saved65-terminal79-label-join.v1"&&terminalJoin.chosen_decisions===161&&
   terminalJoin.chosen_paths_extending79===12&&terminalJoin.choices.length===161,"exact saved positive65 projection");
 const joinedChoices=new Map();let joinedPositive=0,free65Negative=0,free65Positive=0;
 for(const q of terminalJoin.choices){
   const k=q.preimage+"/"+q.future,d=resumedDecisions.get(k),r=terminalRecords.get(q.terminal65.join(","));
   assert(d?.feasible===true&&!joinedChoices.has(k)&&JSON.stringify(q.parameter)===JSON.stringify(d.parameter)&&r,
     "same completed free65 decision in saved terminal join");
   assert(q.chosen_path_extends79===r.feasible,"exact stronger terminal lookup");
   joinedChoices.set(k,q);joinedPositive+=q.chosen_path_extends79?1:0;
 }
 for(const[k,d]of resumedDecisions){
   if(d.feasible){free65Positive++;assert(joinedChoices.has(k),"every old positive is projected");}
   else free65Negative++;
 }
 assert(free65Negative===280&&free65Positive===161&&joinedPositive===12,
   "280 inherited negatives,12 retained positives,257 unresolved decisions");

 const counters={one_column_classifications_reused:oneCount,two_column_classifications_reused:twoCount,
   third_column_classifications_reused:thirdCount,third_negative_classifications_reused:thirdDead,late_classifications_inspected:lateCount,
   known_one_column_dead_hits:0,known_two_column_dead_hits:0,known_third_column_dead_hits:0,
   known_forced_two_dead_hits:0,known_forced_third_dead_hits:0,late_positive_ordering_hints:0,late_negative_hits:0,
   inherited_free65_snapshot_count:resumes.length,inherited_free65_future_classifications:resumedFutureCount,
   inherited_free65_forced_classifications:resumedForcedCount,inherited_free65_decisions:resumedDecisions.size,
   resumed_future_positive_ordering_hints:0,resumed_future_negative_hits:0,
   resumed_forced_positive_ordering_hints:0,resumed_forced_negative_hits:0,
   terminal79_universe:6859,terminal79_positive_roots:45,terminal79_negative_roots:6814,
   initial_stronger_negative_decisions:280,initial_stronger_positive_decisions:12,initial_unresolved_decisions:257,
   entered_future_states:0,entered_forced_states:0,reserved_memo_buckets:0,
   new_future_transitions:0,new_forced_transitions:0,new_future_missing_edges:0,new_forced_missing_edges:0,
   new_forced_carry_mismatches:0,new_terminal_states:0,future_cache_hits:0,forced_cache_hits:0,
   retained_free65_negative_decisions:0,retained_verified79_positive_decisions:0,
   completed_reopened_decisions:0,candidate_indices_examined:0};
 const started=Date.now(),STOP=Symbol("THIRD79_RESOURCE_BOUNDARY");let stopReason=null,active=null;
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
   if(t>53)return false;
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
 function thirdDeadAt(t,i,x,y,z){
   const r=oldThird.get(t)?.get((i*19+x)*19+y),bit=1<<z;
   if(r&&(r.v&bit)&&!(r.l&bit)){counters.known_third_column_dead_hits++;return true;}return false;
 }
 function future(t,i,x,y,z){
   if(lowerDead(t,i,x,y)||thirdDeadAt(t,i,x,y,z))return false;
   const k=(i*19+x)*19+y,bit=1<<z,old=oldThird.get(t)?.get(k);
   const inherited=late.get(t)?.get(k),continued=resumedFuture.get(t).get(k);
   if(inherited&&(inherited.v&bit)&&!(inherited.l&bit)){counters.late_negative_hits++;return false;}
   if(continued&&(continued.v&bit)&&!(continued.l&bit)){counters.resumed_future_negative_hits++;return false;}
   const m=memo.get(t);let r=m.get(k);
   if(r&&(r.v&bit)){counters.future_cache_hits++;return !!(r.l&bit);}
   enterState("entered_future_states");
   if(!r){reserveBucket();r={v:0,l:0,w:0,p:0};m.set(k,r);}
   assert(!(r.p&bit),"strict forward phase prevents pending revisit");r.p|=bit;
   let live=false,choice=0;
   if(t===65){live=terminal65Info(i,x,y,z).feasible;counters.new_terminal_states++;}
   else{
     let hint=old;
     if(inherited&&(inherited.l&bit)){hint=inherited;counters.late_positive_ordering_hints++;}
     if(continued&&(continued.l&bit)){hint=continued;counters.resumed_future_positive_ordering_hints++;}
     const preferred=hint&&(hint.l&bit)&&(hint.w&bit)?1:0;
     for(const eta of [preferred,1-preferred]){
       transition("new_future_transitions");const u=update(t,i,x,y,z,eta),j=out.get(t).get(2*i+u.h0);
       if(j===undefined){counters.new_future_missing_edges++;continue;}
       if(future(t+1,j,u.x,u.y,u.z)){live=true;choice=eta;break;}
     }
   }
   r.p&=~bit;r.v|=bit;if(live){r.l|=bit;if(choice===1)r.w|=bit;}return live;
 }
 function forced(t,i,x,y,z,code){
   if(t===25)return future(t,i,x,y,z);
   if(lowerDead(t,i,x,y)||thirdDeadAt(t,i,x,y,z))return false;
   const oldPair=((i*19+x)*19+y)*8+code;
   if(oldForced.get(t).get(oldPair)===0){counters.known_forced_two_dead_hits++;return false;}
   const k=(((i*19+x)*19+y)*19+z)*8+code;
   if(oldThirdForced.get(t).get(k)===0){counters.known_forced_third_dead_hits++;return false;}
   const retained=resumedForced.get(t).get(k);
   if(retained===0){counters.resumed_forced_negative_hits++;return false;}
   const m=forcedMemo.get(t);
   if(m.has(k)){const v=m.get(k);assert(v!==null,"no same-phase forced pending revisit");counters.forced_cache_hits++;return v>0;}
   enterState("entered_forced_states");reserveBucket();m.set(k,null);
   const old=oldThirdForced.get(t).get(k);
   if(retained>0)counters.resumed_forced_positive_ordering_hints++;
   const preferred=retained>0?retained-1:old===2?1:0;
   for(const eta of [preferred,1-preferred]){
     transition("new_forced_transitions");const u=update(t,i,x,y,z,eta);
     if(u.h0!==(code&1)){counters.new_forced_carry_mismatches++;continue;}
     const j=out.get(t).get(2*i+u.h0);
     if(j===undefined){counters.new_forced_missing_edges++;continue;}
     if(forced(t+1,j,u.x,u.y,u.z,code>>1)){m.set(k,eta+1);return true;}
   }
   m.set(k,0);return false;
 }
 function witness(i,x,y,z,code){
   const path=[];
   for(let t=22;t<=65;t++){
     if(t===65){assert(terminal65Info(i,x,y,z).feasible,"positive witness satisfies stronger terminal");path.push({phase:t,state:[i,x,y,z],eta:null});break;}
     let eta;
     if(t<25){
       const k=(((i*19+x)*19+y)*19+z)*8+code,v=forcedMemo.get(t).get(k);
       assert(v>0,"new completed stronger forced witness");eta=v-1;
     }else{
       const k=(i*19+x)*19+y,bit=1<<z,r=memo.get(t).get(k);
       assert(r&&(r.v&bit)&&(r.l&bit),"new completed stronger future witness");eta=(r.w&bit)?1:0;
     }
     path.push({phase:t,state:[i,x,y,z],eta});
     const u=update(t,i,x,y,z,eta),j=out.get(t).get(2*i+u.h0);
     assert(j!==undefined,"positive witness saved edge");
     i=j;x=u.x;y=u.y;z=u.z;if(t<25)code>>=1;
   }
   return path;
 }
 function verifySaved79Positive(d,j){
   const a=preimages.get(d.preimage),w=d.witness,path=w?.path22_to65;
   assert(d.feasible===true&&j.chosen_path_extends79===true&&path?.length===44,
     "retained stronger positive has a complete audited22..65 witness");
   assert(w.incoming_context===a.context&&a.candidate_indices.includes(w.incoming_context_index),
     "same original incoming candidate");
   const q=contexts.get(a.context).triples[w.incoming_context_index];
   for(const field of Object.keys(q))assert(w[field]===q[field],"complete retained incoming assignment");
   assert(JSON.stringify(path[0].state)===JSON.stringify([a.old_index,w.x22,w.y22,w.z22]),"same initial extended prefix");
   let code=d.carries[0]+2*d.carries[1]+4*d.carries[2];
   for(let t=22;t<=65;t++){
     const p=path[t-22];assert(p.phase===t&&p.state.length===4,"retained path phase/depth");
     const[i,x,y,z]=p.state,bit=1<<z,k=(i*19+x)*19+y;
     assert(integer(i,0,stages.get(t).states.length-1)&&[x,y,z].every(v=>integer(v,0,18)),"retained path coordinates");
     if(t===65){assert(p.eta===null,"no replayed terminal edge");break;}
     assert(integer(p.eta,0,1),"recorded retained carry");
     if(t<25){
       const v=resumedForced.get(t).get((k*19+z)*8+code);
       assert(v===p.eta+1,"same saved completed forced choice");code>>=1;
     }else{
       const old=late.get(t)?.get(k),continued=resumedFuture.get(t).get(k);
       const r=old&&(old.v&bit)?old:continued;
       assert(r&&(r.v&bit)&&(r.l&bit)&&p.eta===((r.w&bit)?1:0),"same saved completed future choice");
     }
   }
   const[i,x,y,z]=path[43].state,r=terminal65Info(i,x,y,z);
   assert(r.feasible&&JSON.stringify(r.prefix)===JSON.stringify(j.terminal65)&&terminalPaths.has(r.root_index),
     "identical terminal row joins the audited79 witness");
   return {...d,witness:{...w,terminal65_prefix:r.prefix,terminal79_root_index:r.root_index,
     path65_to79:terminalPaths.get(r.root_index)},reused_free65_positive_verified_to79:true};
 }
 const decisions=[],decisionMap=new Map();
 function retain(d){const k=d.preimage+"/"+d.future;assert(!decisionMap.has(k),"unique returned decision");decisions.push(d);decisionMap.set(k,d);}
 for(const d of thirdBase.future_decisions){
   const p=projected.get(d.preimage+"/"+d.future);assert(p,"every original decision has exact earlier projection provenance");
   if(!d.feasible)assert(p.status==="RETAINED_OLD_NEGATIVE","original negative projection");
 }
 for(const[k,d]of resumedDecisions){
   if(!d.feasible){retain(d);counters.retained_free65_negative_decisions++;}
   else{
     const j=joinedChoices.get(k);assert(j,"every completed positive has a saved terminal projection");
     if(j.chosen_path_extends79){retain(verifySaved79Positive(d,j));counters.retained_verified79_positive_decisions++;}
     // A failed chosen path is unresolved; no negative is inferred here.
   }
 }
 assert(counters.retained_free65_negative_decisions===280&&counters.retained_verified79_positive_decisions===12&&
   decisions.length===292,"exact stronger initial decision scope");
 function check(d){
   const k=d.preimage+"/"+d.future;if(decisionMap.has(k))return;
   const a=preimages.get(d.preimage),ctx=contexts.get(a.context),code=d.carries[0]+2*d.carries[1]+4*d.carries[2];
   const startPosition=k===cursorKey?resumeCursor.candidate_position:0;
   active={preimage:d.preimage,future:d.future,candidate_position:startPosition,completed_candidates:startPosition,
     last_candidate_index:k===cursorKey?resumeCursor.last_candidate_index:null};
   let found=null;
   for(let pos=startPosition;pos<a.candidate_indices.length;pos++){
     active.candidate_position=pos;clockBudget();
     const n=a.candidate_indices[pos],q=ctx.triples[n];active.last_candidate_index=n;counters.candidate_indices_examined++;
     if(forced(22,a.old_index,q.x22,q.y22,q.z22,code)){
       const path22_to65=witness(a.old_index,q.x22,q.y22,q.z22,code),end=path22_to65[43].state;
       const terminal=terminal65Info(...end);
       assert(terminal.feasible&&terminalPaths.has(terminal.root_index),"new positive joins exact79 witness");
       found={...q,incoming_context:a.context,incoming_context_index:n,path22_to65,
         terminal65_prefix:terminal.prefix,terminal79_root_index:terminal.root_index,
         path65_to79:terminalPaths.get(terminal.root_index)};break;
     }
     active.completed_candidates=pos+1;active.candidate_position=pos+1;
   }
   retain({preimage:d.preimage,future:d.future,parameter:d.parameter,old_index:a.old_index,c21:a.c21,
     carries:d.carries,feasible:found!==null,witness:found,reopened_after_failed_chosen_witness:true});
   counters.completed_reopened_decisions++;active=null;
 }
 let complete=true,stopped=null;
 try{for(const d of thirdBase.future_decisions)if(d.feasible)check(d);}
 catch(e){if(e!==STOP)throw e;complete=false;stopped={reason:stopReason,limits:cap,active_decision:active};}
 const records=[],dropped=[];
 for(const r of resumeLast.records){
   const retained=r.retained_future.filter(w=>{
     const d=decisionMap.get(r.preimage+"/"+w);
     if(d&&d.feasible===false){dropped.push({phase16_record:r.phase16_record,preimage:r.preimage,future:w});return false;}
     return true;
   });
   if(retained.length)records.push({...r,before_stronger79_reopening:r.retained_future.slice(),retained_future:retained});
 }
 const liveKeys=new Set(records.map(r=>preimages.get(r.preimage).parameter.join(",")));
 const surviving=resumeLast.surviving_parameters.filter(p=>liveKeys.has(key(p)));
 const excluded=resumeLast.surviving_parameters.filter(p=>!liveKeys.has(key(p)));
 const cumulativeExcluded=thirdBase.surviving_parameters.filter(p=>!liveKeys.has(key(p)));
 let done=0,live=0,pending=0,forcedDone=0,forcedLive=0;
 const levels=Array.from(memo,([phase,m])=>({phase,entries:Array.from(m,([k,r])=>{
   if(!r.v)return null;done+=pop(r.v);live+=pop(r.l);
   return[Math.floor(k/361),Math.floor(k/19)%19,k%19,r.v,r.l,r.w];
 }).filter(Boolean).sort((a,b)=>a[0]-b[0]||a[1]-b[1]||a[2]-b[2]),
 unfinished_keys:Array.from(m,([k,r])=>{if(!r.p)return null;pending+=pop(r.p);return[Math.floor(k/361),Math.floor(k/19)%19,k%19,r.p];}).filter(Boolean)}));
 const forcedLevels=Array.from(forcedMemo,([phase,m])=>({phase,entries:Array.from(m).filter(([,v])=>{
   if(v===null)return false;forcedDone++;if(v>0)forcedLive++;return true;
 }).sort((a,b)=>a[0]-b[0]),unfinished_keys:Array.from(m).filter(([,v])=>v===null).map(([k])=>k).sort((a,b)=>a-b)}));
 if(complete){assert(done===counters.entered_future_states&&forcedDone===counters.entered_forced_states&&decisions.length===549&&pending===0,"complete accounting");}
 return{schema:"P196.sparse-third-column-reopening-through79.v1",
   status:complete?"COMPUTATIONAL_ONLY_NOT_LEAN_VERIFIED":"INCOMPLETE_SAVED_MEMO_NO_UNFINISHED_NEGATIVE_CLAIMS",
   complete,stopped,limits:cap,elapsed_ms:Date.now()-started,
   counts:{original_scope_roots:136,prior_roots:resumeLast.surviving_parameters.length,roots:surviving.length,
     new_exclusions:excluded.length,cumulative_exclusions:cumulativeExcluded.length,prior_records:resumeLast.records.length,records:records.length,
     dropped_future_choices:dropped.length,unique_decisions:decisions.length,old_negative_decisions:22,
     unresolved_old_positive_decisions:originals.size-decisions.length,
     completed_future_states:done,completed_future_live:live,completed_future_dead:done-live,
     completed_forced_states:forcedDone,completed_forced_live:forcedLive,completed_forced_dead:forcedDone-forcedLive,
     unfinished_entered_states:counters.entered_future_states+counters.entered_forced_states-done-forcedDone,
     pending_future_bits:pending,...counters},
   surviving_parameters:surviving,new_excluded_parameters:excluded,cumulative_excluded_parameters:cumulativeExcluded,records,dropped_future_choices:dropped,
   future_decisions:decisions.sort((a,b)=>a.preimage-b.preimage||a.future-b.future),memo_extension:levels,forced_extension:forcedLevels,
   saved_incoming_reuse:{contexts:4,context_triples:25382,preimages:146,candidate_indices:533546,assignments_recomputed:0},
   terminal_reuse:{phase:65,checked_horizon:79,complete_universe:6859,positive_prefixes:45,
     retained_free65_negative_decisions:280,retained_verified79_positive_decisions:12,
     invalidated_free65_chosen_positives:149,previously_unresolved_free65_decisions:108,
     original_pending_cursor:resumeCursor,terminal_query_replays:0},
   qualification:"Necessary width>=15 continuation of the original136 original15 contexts. The unchanged three-column recurrence runs only22..65; its terminal predicate is exact membership in the45 complete phase65 four-prefixes admitting a guarded partial-prefix path through79. All completed free65 negatives remain reusable, including complete pending-candidate predecessors. Free65 positive states only order both alternatives; they never shortcut the stronger endpoint. Exactly12 complete saved decision witnesses join the audited79 table and are retained;149 other chosen positives remain unresolved alongside108 earlier unknowns. SAME incoming phase21 assignments and SAME c22,c23,c24 codes are retained. No55/56/57 profile is assumed. All new positive witnesses include the exact original65..79 witness. No outgoing79, scalar endpoint or whole cap is asserted. Exported memo_extension and forced_extension contain ONLY fresh classifications for the stronger endpoint; all earlier free65 inputs and this result must be retained for a future continuation. Interrupted states are not negative and unresolved record alternatives remain retained. Finite completeness and actual-row Lean proofs remain separate.",
   old_one_column_query_replays:0,old_two_column_query_replays:0,old_third_column_query_replays:0,
   old_sparse_query_replays:0,old_terminal_query_replays:0,incoming_image_enumerations:0,
   old_transition_model_invocations:0,old_census_replays:0,Lean_invocations:0};
}


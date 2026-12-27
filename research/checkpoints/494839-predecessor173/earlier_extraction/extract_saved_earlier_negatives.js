"use strict";
// Saved-negative certificate extraction only. No feasibility or forced-history routine.
function extractPreimage171EarlierClosure(I) {
 const ck=(p,m)=>{if(!p)throw Error("CERTIFICATE_BOUNDARY: "+m);};
 const same=(a,b)=>JSON.stringify(a)===JSON.stringify(b), pop=m=>{let n=0;for(;m;m&=m-1)n++;return n;};
 const integer=(x,a,b)=>Number.isSafeInteger(x)&&a<=x&&x<=b, MASK=(1<<19)-1;
 const mask=x=>integer(x,0,MASK), start=Date.now();
 const limits={max_new_states:250000,max_reconstructed_carries:500000,max_elapsed_ms:60000};
 const budget=()=>ck(Date.now()-start<=limits.max_elapsed_ms,"extraction wall limit");
 const {flat,leftRows,oneBase,oneDelta,twoBase,twoDelta,thirdBase,sparse,priorMid,priorLast,priorMixed,priorThird}=I;
 ck(sparse.complete===true&&sparse.stopped===null&&sparse.unfinished_keys.length===0,"complete sparse result");
 ck(thirdBase.complete===true&&thirdBase.stopped===null,"complete original third result");
 ck(leftRows.length===8&&leftRows.every(r=>r.length===20&&r.every(x=>integer(x,0,18))),"scalar shape");
 const stages=new Map(flat.filter(s=>22<=s.phase&&s.phase<=53).map(s=>[s.phase,s])),out=new Map();
 ck(stages.size===32,"all saved stages22..53");
 for(let t=22;t<=53;t++){
  const s=stages.get(t),depth=12-(Math.floor((t-1)/4)-5);
  ck(s&&s.states.length>0&&s.states.every(q=>q.length===depth&&q.every(x=>integer(x,0,18))),"natural depths/bounds");
  if(t===22)continue;const prev=stages.get(t-1),m=new Map();
  s.edges.forEach((e,ei)=>{const[i,c,j]=e;ck(e.length===3&&integer(i,0,prev.states.length-1)&&integer(c,0,1)&&integer(j,0,s.states.length-1)&&!m.has(2*i+c),"saved deterministic edge");m.set(2*i+c,{target:j,saved_edge_index:ei});});out.set(t-1,m);
 }
 const one=new Map();
 for(const l of oneBase.levels){const n=stages.get(l.phase)?.states.length;
  ck(n!==undefined&&!one.has(l.phase)&&l.visited.length===n&&l.live.length===n&&l.prior_dead.length===n,"one shape");
  for(let i=0;i<n;i++)ck(mask(l.visited[i])&&mask(l.live[i])&&mask(l.prior_dead[i])&&(l.live[i]&l.visited[i])===l.live[i]&&(l.prior_dead[i]&l.visited[i])===l.prior_dead[i]&&!(l.prior_dead[i]&l.live[i]),"one masks");
  one.set(l.phase,{v:l.visited.slice(),live:l.live.slice(),base:l.visited.slice(),old:l.prior_dead.slice()});
 }
 const deltaPhases=new Set();
 for(const l of oneDelta.memo_extension){const m=one.get(l.phase);ck(m&&!deltaPhases.has(l.phase)&&l.visited_added.length===m.v.length&&l.live_added.length===m.v.length,"one delta shape");deltaPhases.add(l.phase);
  for(let i=0;i<m.v.length;i++){const v=l.visited_added[i],p=l.live_added[i];ck(mask(v)&&mask(p)&&(p&v)===p&&!(m.v[i]&v),"one disjoint delta");m.v[i]|=v;m.live[i]|=p;}
 }
 ck(one.size===32&&deltaPhases.size===32,"one phase coverage");
 let oneCount=0;for(const l of one.values())for(const v of l.v)oneCount+=pop(v);ck(oneCount===124289,"124289 unchanged one decisions");
 const oneNeg=(t,i,x)=>{const m=one.get(t),b=1<<x;return(m.v[i]&b)&&!(m.live[i]&b)?(m.base[i]&b?"one_base":"one_delta"):null;};
 const two=new Map(Array.from(stages.keys(),t=>[t,new Map()])),three=new Map(Array.from(stages.keys(),t=>[t,new Map()]));
 function merge(dst,ls,n,origin,extension){const phases=new Set();for(const l of ls){const m=dst.get(l.phase),count=stages.get(l.phase)?.states.length;ck(m&&!phases.has(l.phase),origin+" phase");phases.add(l.phase);const seen=new Set();
  for(const e of l.entries){ck(e.length===n+3,origin+" arity");const i=e[0],xs=e.slice(1,n),v=e[n],p=e[n+1],w=e[n+2],k=xs.reduce((a,x)=>19*a+x,i);
   ck(integer(i,0,count-1)&&xs.every(x=>integer(x,0,18))&&mask(v)&&mask(p)&&mask(w)&&(p&v)===p&&(w&p)===w&&!seen.has(k),origin+" key/masks");seen.add(k);
   const old=m.get(k)||{v:0,live:0,origins:{}};ck(extension?!(old.v&v):!m.has(k),origin+" disjoint");old.v|=v;old.live|=p;old.origins[origin]=v;m.set(k,old);
  }}ck(phases.size===32,origin+" all phases");}
 merge(two,twoBase.levels,2,"two_base",false);merge(two,twoDelta.memo_extension,2,"two_delta",true);
 merge(three,thirdBase.levels,3,"third_base",false);merge(three,sparse.memo_extension,3,"third_sparse",true);
 let twoCount=0,threeCount=0,sparseCount=0,sparseLive=0;
 for(const m of two.values())for(const r of m.values())twoCount+=pop(r.v);
 for(const m of three.values())for(const r of m.values()){threeCount+=pop(r.v);const b=r.origins.third_sparse||0;sparseCount+=pop(b);sparseLive+=pop(b&r.live);}
 ck(twoCount===38020&&threeCount===66547+8843&&sparseCount===8843&&sparseLive===353,"complete inherited decision totals");
 function neg(dst,t,k,z){const m=dst.get(t).get(k),b=1<<z;if(!m||!(m.v&b)||(m.live&b))return null;for(const[o,v]of Object.entries(m.origins))if(v&b)return o;throw Error("negative origin absent");}
 const twoNeg=(t,i,x,y)=>neg(two,t,i*19+x,y),threeNeg=(t,i,x,y,z)=>neg(three,t,(i*19+x)*19+y,z);
 const priorOne=new Map(Array.from(stages.keys(),t=>[t,new Map()])),priorTwo=new Map(Array.from(stages.keys(),t=>[t,new Map()]));
 const priorCounts={initial:0,mid:0,last:0,mixed_one:0,mixed_two:0};
 function oldOne(t,i,x,origin,row){const k=i*19+x,m=priorOne.get(t);ck(m&&integer(i,0,stages.get(t).states.length-1)&&integer(x,0,18)&&!m.has(k)&&oneNeg(t,i,x),"prior one identity/negative");if(row)ck(same(row,stages.get(t).states[i].concat(x)),"prior one row");m.set(k,origin);priorCounts[origin]++;}
 for(const[t,l]of one)for(let i=0;i<l.old.length;i++)for(let x=0;x<19;x++)if(l.old[i]&(1<<x))oldOne(t,i,x,"initial");
 for(const[pack,origin]of[[priorMid,"mid"],[priorLast,"last"]])for(const l of pack.levels)for(const n of l.nodes)oldOne(l.phase,n.old_index,n.extra,origin,n.row);
 for(const l of priorMixed.one_levels)for(const n of l.nodes)oldOne(l.phase,n.old_index,n.extra,"mixed_one",n.row);
 for(const l of priorMixed.two_levels)for(const n of l.nodes){const t=l.phase,i=n.old_index,x=n.first_extra,y=n.second_extra,k=(i*19+x)*19+y,m=priorTwo.get(t);ck(m&&integer(i,0,stages.get(t).states.length-1)&&integer(x,0,18)&&integer(y,0,18)&&!m.has(k)&&twoNeg(t,i,x,y)&&same(n.row,stages.get(t).states[i].concat(x,y)),"prior two identity/negative/row");m.set(k,"mixed_two");priorCounts.mixed_two++;}
 ck(same(priorCounts,{initial:8898,mid:15848,last:1302,mixed_one:12536,mixed_two:842}),"38584/842 prior forest boundary");
 priorCounts.third_one=0;priorCounts.third_two=0;
 for(const l of priorThird.one_levels)for(const n of l.nodes)oldOne(l.phase,n.old_index,n.extras[0],"third_one",n.row);
 for(const l of priorThird.two_levels)for(const n of l.nodes){
  const t=l.phase,i=n.old_index,[x,y]=n.extras,k=(i*19+x)*19+y,m=priorTwo.get(t);
  ck(m&&integer(i,0,stages.get(t).states.length-1)&&integer(x,0,18)&&integer(y,0,18)&&!m.has(k)&&twoNeg(t,i,x,y)&&same(n.row,stages.get(t).states[i].concat(x,y)),"prior third two identity");
  m.set(k,"third_two");priorCounts.third_two++;
 }
 ck(priorCounts.third_one===priorThird.counts.new_one_states&&priorCounts.third_two===priorThird.counts.new_two_states,"exact prior third one/two forest additions");

 const levels=[1,2,3].map(()=>new Map(Array.from(stages.keys(),phase=>[phase,{phase,nodes:[],branches:[],keys:new Map()}])));
 const usedPriorOne=new Map(),usedPriorTwo=new Map();
 const counts={new_one_states:0,new_two_states:0,new_three_states:0,reconstructed_carries:0,present_saved_edges:0,absent_edge_obligations:0,initial_triples:0,omitted_C_first_zero:0};
 const norm=(p,c)=>{for(const x of p)c=Math.floor((x+c)/10);return c;},lowCache=new Map();
 function low(t,i){const key=t+"/"+i;if(lowCache.has(key))return lowCache.get(key);const p=stages.get(t).states[i],r=leftRows[t%8],L=norm(p,norm(r.slice(0,Math.floor((t+3)/4)%20),norm(r.concat(r),0)));ck(integer(L,0,1),"source low carry bit");lowCache.set(key,L);return L;}
 function linked(t,i,extras,eta){const p=stages.get(t).states[i],L=low(t,i),high=Array(extras.length+1);high[extras.length]=eta;
  for(let a=extras.length-1;a>=0;a--)high[a]=Math.floor((extras[a]+high[a+1])/10);
  const next=[],lows=[L];for(let a=0;a<extras.length;a++){const digit=extras[a],h=t%2===1?(digit+high[a+1])%10:((a===0?p[p.length-1]:extras[a-1])+high[a])%10;next.push((digit+lows[a])%10+h);lows.push(Math.floor((digit+lows[a])/10));}
  ck(high.every(c=>integer(c,0,1))&&lows.every(c=>integer(c,0,1))&&next.every(x=>integer(x,0,18)),"linked arithmetic bounds");
  return{old_carry:high[0],high_carries:high,low_carries:lows,next_extras:next};
 }
 function priorRef(layer,t,i,extras,origin){const key=[t,i,...extras].join(","),used=layer===1?usedPriorOne:usedPriorTwo;if(!used.has(key))used.set(key,{phase:t,old_index:i,extras:extras.slice(),origin});return{kind:"prior_"+layer,phase:t,old_index:i,extras:extras.slice()};}
 function add(layer,t,i,extras){budget();const x=extras[0];
  if(layer>1&&oneNeg(t,i,x))return add(1,t,i,[x]);
  if(layer>2&&twoNeg(t,i,x,extras[1]))return add(2,t,i,extras.slice(0,2));
  const origin=layer===1?oneNeg(t,i,x):layer===2?twoNeg(t,i,x,extras[1]):threeNeg(t,i,x,extras[1],extras[2]);
  ck(origin!==null,"recursive state not already saved negative "+[layer,t,i,...extras]);
  const key=extras.reduce((a,z)=>19*a+z,i);
  if(layer===1&&priorOne.get(t).has(key))return priorRef(1,t,i,extras,priorOne.get(t).get(key));
  if(layer===2&&priorTwo.get(t).has(key))return priorRef(2,t,i,extras,priorTwo.get(t).get(key));
  const l=levels[layer-1].get(t);if(l.keys.has(key))return{kind:"new_"+layer,phase:t,node:l.keys.get(key)};
  ck(t<53,"no dead terminal or final-cap assertion");
  ck(counts.new_one_states+counts.new_two_states+counts.new_three_states+forcedCounts.one_states+forcedCounts.two_states<limits.max_new_states,"new state cap");
  const index=l.nodes.length;l.keys.set(key,index);l.nodes.push({old_index:i,extras:extras.slice(),row:stages.get(t).states[i].concat(extras),negative_origin:origin});counts[["new_one_states","new_two_states","new_three_states"][layer-1]]++;
  for(let eta=0;eta<2;eta++){budget();ck(counts.reconstructed_carries+forcedCounts.reconstructed_carries<limits.max_reconstructed_carries,"carry reconstruction cap");counts.reconstructed_carries++;
   const u=linked(t,i,extras,eta),e=out.get(t).get(2*i+u.old_carry),branch={source:index,eta,...u};
   if(e===undefined){counts.absent_edge_obligations++;l.branches.push({...branch,status:"SAVED_BASE_EDGE_ABSENT_FINITE_REJECTION_REQUIRED",obligation:"Generated partialEdgeB-plus-guard implication must reject this carry; saved graph absence is not a premise."});}
   else{counts.present_saved_edges++;const target=add(layer,t+1,e.target,u.next_extras);l.branches.push({...branch,status:"SAVED_EDGE_TO_SAVED_NEGATIVE",saved_edge_index:e.saved_edge_index,target_old_index:e.target,target});}
  }return{kind:"new_"+layer,phase:t,node:index};
 }

 const oneForced=new Map(oneDelta.forced_memo);
 ck(oneForced.size===oneDelta.forced_memo.length,"distinct retained one forced keys");
 const twoForced=new Map(twoBase.forced_levels.map(l=>[l.phase,new Map(l.entries)]));
 ck(twoForced.size===3&&[22,23,24].every(t=>twoForced.has(t)),"retained two forced phases");
 const forcedLevels=[1,2].map(()=>new Map([22,23,24].map(phase=>[phase,{phase,nodes:[],branches:[],keys:new Map()}])));
 const forcedCounts={one_states:0,two_states:0,known_one_forced_reads:0,known_two_forced_reads:0,reconstructed_carries:0,gate_rejections:0,absent_edge_obligations:0,present_saved_edges:0};
 function forcedRef(layer,t,node){return{kind:"forced_"+layer,phase:t,node};}
 function forced(layer,t,i,extras,code){
  budget();ck(integer(t,22,25)&&integer(code,0,(1<<(25-t))-1),"forced phase/suffix");
  if(oneNeg(t,i,extras[0]))return add(1,t,i,[extras[0]]);
  if(layer===2&&twoNeg(t,i,extras[0],extras[1]))return add(2,t,i,extras);
  ck(t<25,"negative forced endpoint lacks saved unforced negative");
  let originalKey;
  if(layer===1){
   const suffix=Array.from({length:25-t},(_,j)=>(code>>j)&1).join("");
   originalKey=t+"/"+i+"/"+extras[0]+"/"+suffix;
   ck(oneForced.has(originalKey)&&oneForced.get(originalKey)===null,"one forced state not recorded negative "+originalKey);
   forcedCounts.known_one_forced_reads++;
  }else{
   originalKey=((i*19+extras[0])*19+extras[1])*8+code;
   ck(twoForced.get(t).has(originalKey)&&twoForced.get(t).get(originalKey)===0,"two forced state not recorded negative "+[t,originalKey]);
   forcedCounts.known_two_forced_reads++;
  }
  const l=forcedLevels[layer-1].get(t),key=[i,...extras,code].join(",");
  if(l.keys.has(key))return forcedRef(layer,t,l.keys.get(key));
  ck(forcedCounts.one_states+forcedCounts.two_states+counts.new_one_states+counts.new_two_states<limits.max_new_states,"combined state limit");
  const index=l.nodes.length;l.keys.set(key,index);
  l.nodes.push({old_index:i,extras:extras.slice(),row:stages.get(t).states[i].concat(extras),remaining_code:code,required_carry:code&1,original_negative_key:originalKey});
  forcedCounts[layer===1?"one_states":"two_states"]++;
  for(let eta=0;eta<2;eta++){
   budget();ck(forcedCounts.reconstructed_carries+counts.reconstructed_carries<limits.max_reconstructed_carries,"combined carry limit");
   forcedCounts.reconstructed_carries++;
   const u=linked(t,i,extras,eta),branch={source:index,eta,...u};
   if(u.old_carry!==(code&1)){
    forcedCounts.gate_rejections++;l.branches.push({...branch,status:"FORCED_CARRY_GATE_REJECTION",required_carry:code&1,obligation:"The exact source-gate antecedent must reject this carry in the finite certificate."});continue;
   }
   const e=out.get(t).get(2*i+u.old_carry);
   if(e===undefined){
    forcedCounts.absent_edge_obligations++;l.branches.push({...branch,status:"SAVED_BASE_EDGE_ABSENT_FINITE_REJECTION_REQUIRED",obligation:"Actual partialEdgeB plus the exact target guard must reject this carry; saved absence is not a premise."});continue;
   }
   forcedCounts.present_saved_edges++;
   const target=forced(layer,t+1,e.target,u.next_extras,code>>1);
   l.branches.push({...branch,status:"SAVED_EDGE_TO_RECORDED_NEGATIVE",saved_edge_index:e.saved_edge_index,target_old_index:e.target,remaining_code:code>>1,target});
  }
  return forcedRef(layer,t,index);
 }
 const preimage=171,old_index=1240,parameter=[15,0,9,5],row=[18,11,6,13,16,15,9,7,6,11,9,5];
 ck(same(stages.get(22).states[old_index],row),"exact preimage171 phase22 row");
 const oneDecisions=oneDelta.future_decisions.filter(d=>d.preimage===preimage&&[0,4].includes(d.future));
 const twoDecisions=twoBase.future_decisions.filter(d=>d.preimage===preimage&&[3,7].includes(d.future));
 ck(oneDecisions.length===2&&twoDecisions.length===2,"four original decisions");
 for(const d of oneDecisions.concat(twoDecisions))ck(same(d.parameter,parameter)&&d.old_index===old_index&&d.feasible===false&&d.witness===null,"same original negative decision");
 ck(same(oneDecisions.map(d=>[d.future,d.carries]),[[0,[0,0,0]],[4,[1,0,0]]]),"one code mapping");
 ck(same(twoDecisions.map(d=>[d.future,d.carries]),[[3,[0,1,1]],[7,[1,1,1]]]),"two code mapping");
 const incoming=twoBase.incoming_pairs.find(d=>d.preimage===preimage);
 ck(incoming&&incoming.old_index===old_index&&incoming.c21===0&&incoming.low21===0&&same(incoming.parameter,parameter),"same incoming pair context");
 const pairKeys=new Set();for(const p of incoming.pairs){
  ck(integer(p.x22,0,18)&&integer(p.y22,0,18)&&!pairKeys.has(19*p.x22+p.y22),"retained pair distinct/bounded");pairKeys.add(19*p.x22+p.y22);
 }
 const initialOne=[];
 for(const code of[0,1])for(let x=0;x<19;x++)initialOne.push({code,extra:x,target:forced(1,22,old_index,[x],code)});
 const initialTwo=[];
 for(const code of[6,7])for(const p of incoming.pairs)initialTwo.push({code,extras:[p.x22,p.y22],target:forced(2,22,old_index,[p.x22,p.y22],code)});
 const inheritedInitialOne=[];
 for(let x=0;x<19;x++)if(oneNeg(22,old_index,x))inheritedInitialOne.push({extra:x,target:add(1,22,old_index,[x])});
 ck(initialOne.length===38&&initialTwo.length===2*incoming.pairs.length,"all retained initial choices");
 ck(counts.reconstructed_carries===2*(counts.new_one_states+counts.new_two_states)&&forcedCounts.reconstructed_carries===2*(forcedCounts.one_states+forcedCounts.two_states),"two complete Fin2 obligations per node");
 const clean=m=>Array.from(m.values(),({phase,nodes,branches})=>({phase,nodes,branches})),ls=levels.map(clean);
 ck(ls.every(a=>a[31].phase===53&&a[31].nodes.length===0),"three empty phase53 layers");
 const refs=m=>Array.from(m.values()).sort((a,b)=>a.phase-b.phase||a.old_index-b.old_index||a.extras[0]-b.extras[0]||(a.extras[1]||0)-(b.extras[1]||0));

 return{schema:"p196-preimage171-four-earlier-negative-closure-v1",status:"SAVED_NEGATIVE_DAG_EXTRACTED_FINITE_LEAN_OBLIGATIONS_NOT_INVOKED",
  preimage,old_index,parameter,row,original_negative_decisions:{one:oneDecisions,two:twoDecisions},incoming_pairs_record:incoming,
  initial_one:initialOne,initial_two:initialTwo,inherited_initial_one:inheritedInitialOne,
  one_levels:ls[0],two_levels:ls[1],forced_one_levels:clean(forcedLevels[0]),forced_two_levels:clean(forcedLevels[1]),
  counts,forced_counts:forcedCounts,prior_counts:priorCounts,used_prior_one:refs(usedPriorOne),used_prior_two:refs(usedPriorTwo),
  inherited_classifications:{one:oneCount,two:twoCount,third_original:66547,third_sparse:sparseCount,sparse_live:sparseLive},
  original_one_forced_key_count:oneForced.size,original_two_forced_key_counts:Array.from(twoForced,([phase,m])=>({phase,count:m.size})),
  final_phase:53,width_hypothesis:"14 <= width; intended original15 consumer retains 15 <= width",limits,elapsed_ms:Date.now()-start,
  finite_obligations:["Complete actual same-context incoming-image cover into retained incoming pairs OR known one-column negatives; deduplicated source witnesses are not a completeness proof.",
   "Both Fin2 source inlets, actual partialEdgeB, exact projected target guard, complete destination union membership.",
   "At phases22..24 require the SAME projected base-depth carry bits; every recorded gate rejection remains a finite source-gate implication.",
   "Every absent saved edge is a full partialEdgeB-plus-guard rejection obligation, never an assumed impossibility.",
   "Use the existing Terminal22PersistentThreeColumnFourCut oneTree/twoTree forests and their exact source proofs, without recertifying them."],
  qualification:"Only preimage171 original negative future ordinals0/4 (one column) and3/7 (two columns), packed codes0/1 and6/7. Every new node is already negative in an authenticated original memo before its two links are reconstructed. No unobserved decision, positive-root exclusion, new recurrence search or new feasibility query is permitted. Explicit phase21 same-row/c21=0/low21=0 premises and actual guards are still required by the consumer.",
  new_feasibility_queries:0,original_query_replays:0,old_proofs_reexecuted:0,classification_mutations:0,Lean_invocations:0};
}
if(typeof module!=="undefined")module.exports={extractPreimage171EarlierClosure};

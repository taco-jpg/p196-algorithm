"use strict";
// Fixed-data shorter-provider closure preparation. No new feasibility decision or query replay.
function extractSelected16ShorterClosure(I) {
 const ck=(p,m)=>{if(!p)throw Error("CERTIFICATE_BOUNDARY: "+m);};
 const same=(a,b)=>JSON.stringify(a)===JSON.stringify(b), pop=m=>{let n=0;for(;m;m&=m-1)n++;return n;};
 const integer=(x,a,b)=>Number.isSafeInteger(x)&&a<=x&&x<=b, MASK=(1<<19)-1;
 const mask=x=>integer(x,0,MASK), start=Date.now();
 const limits={max_new_states:250000,max_reconstructed_carries:500000,max_elapsed_ms:60000};
 const budget=()=>ck(Date.now()-start<=limits.max_elapsed_ms,"extraction wall limit");
 const {flat,leftRows,oneBase,oneDelta,twoBase,twoDelta,thirdBase,sparse,priorMid,priorLast,priorMixed,priorThird,priorEarlier,initialRequests,free65Requests}=I;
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

 // Existing forest literals remain separate, already reviewed source dependencies.
 const priorThree=new Map(Array.from(stages.keys(),t=>[t,new Map()]));
 priorCounts.third_three=0;priorCounts.earlier_one=0;priorCounts.earlier_two=0;
 for(const l of priorThird.three_levels)for(const n of l.nodes){
  const t=l.phase,i=n.old_index,xs=n.extras,k=xs.reduce((a,x)=>19*a+x,i),m=priorThree.get(t);
  ck(m&&xs.length===3&&xs.every(x=>integer(x,0,18))&&!m.has(k)&&threeNeg(t,i,...xs)&&same(n.row,stages.get(t).states[i].concat(xs)),"prior three forest literal identity");
  m.set(k,"third_three");priorCounts.third_three++;
 }
 for(const l of priorEarlier.one_levels)for(const n of l.nodes)oldOne(l.phase,n.old_index,n.extras[0],"earlier_one",n.row);
 for(const l of priorEarlier.two_levels)for(const n of l.nodes){
  const t=l.phase,i=n.old_index,xs=n.extras,k=xs.reduce((a,x)=>19*a+x,i),m=priorTwo.get(t);
  ck(m&&xs.length===2&&xs.every(x=>integer(x,0,18))&&!m.has(k)&&twoNeg(t,i,...xs)&&same(n.row,stages.get(t).states[i].concat(xs)),"earlier two forest literal identity");
  m.set(k,"earlier_two");priorCounts.earlier_two++;
 }
 ck(priorCounts.third_three===8531&&priorCounts.earlier_one===1971&&priorCounts.earlier_two===22,"exact reused source-literal additions");
 const oneForced=new Map(oneDelta.forced_memo);
 ck(oneForced.size===oneDelta.forced_memo.length,"distinct retained one forced keys");
 function forcedTable(data,dimension,label){
  const table=new Map();let total=0;
  for(const l of data.forced_levels){
   ck(integer(l.phase,22,24)&&!table.has(l.phase),label+" unique phase");const m=new Map();
   for(const e of l.entries){const[k,v]=e;
    ck(e.length===2&&integer(k,0,stages.get(l.phase).states.length*19**dimension*8-1)&&k%8<2**(25-l.phase)&&integer(v,0,2)&&!m.has(k),label+" exact completed/unknown key");m.set(k,v);total++;
   }table.set(l.phase,m);
  }ck(table.size===3,label+" all forced phases");return{table,total};
 }
 const twoForcedInfo=forcedTable(twoBase,2,"twoBase"),threeForcedInfo=forcedTable(thirdBase,3,"thirdBase");
 const twoForced=twoForcedInfo.table,threeForced=threeForcedInfo.table;
 ck(twoForcedInfo.total===73115&&threeForcedInfo.total===66624,"unchanged original forced memo sizes");
 function forcedOrigin(layer,t,i,xs,code){
  if(!integer(t,22,24)||!integer(code,0,2**(25-t)-1))return null;
  if(layer===1){const suffix=Array.from({length:25-t},(_,j)=>(code>>j)&1).join("");const k=t+"/"+i+"/"+xs[0]+"/"+suffix;
   return oneForced.has(k)&&oneForced.get(k)===null?{origin:"one_delta.forced_memo",key:k}:null;
  }
  const k=xs.reduce((a,x)=>19*a+x,i)*8+code,m=(layer===2?twoForced:threeForced).get(t);
  return m.has(k)&&m.get(k)===0?{origin:layer===2?"two_base.forced_levels":"third_base.forced_levels",key:k}:null;
 }
 const priorForced=[1,2].map(()=>new Map([22,23,24].map(t=>[t,new Map()])));
 const priorForcedCounts={one:0,two:0};
 for(const layer of[1,2])for(const l of priorEarlier[layer===1?"forced_one_levels":"forced_two_levels"])for(const n of l.nodes){
  const i=n.old_index,xs=n.extras,code=n.remaining_code,k=xs.reduce((a,x)=>19*a+x,i)*8+code,m=priorForced[layer-1].get(l.phase),origin=forcedOrigin(layer,l.phase,i,xs,code);
  ck(m&&!m.has(k)&&xs.length===layer&&origin&&same(n.original_negative_key,origin.key)&&same(n.row,stages.get(l.phase).states[i].concat(xs)),"exact earlier forced source membership");
  m.set(k,{origin:"earlier_forced_"+layer,original_negative_key:origin.key});priorForcedCounts[layer===1?"one":"two"]++;
 }
 ck(priorForcedCounts.one===28&&priorForcedCounts.two===538,"exact existing forced source counts");
 const levels=[1,2,3].map(()=>new Map(Array.from(stages.keys(),phase=>[phase,{phase,nodes:[],branches:[],keys:new Map()}])));
 const forcedLevels=[1,2,3].map(()=>new Map([22,23,24].map(phase=>[phase,{phase,nodes:[],branches:[],keys:new Map()}])));
 const usedPrior=new Map(),usedForcedPrior=new Map();
 const counts={new_one_states:0,new_two_states:0,new_three_states:0,reconstructed_carries:0,present_saved_edges:0,absent_edge_obligations:0};
 const forcedCounts={one_states:0,two_states:0,three_states:0,reconstructed_carries:0,gate_rejections:0,present_saved_edges:0,absent_edge_obligations:0};
 const totalStates=()=>counts.new_one_states+counts.new_two_states+counts.new_three_states+forcedCounts.one_states+forcedCounts.two_states+forcedCounts.three_states;
 const totalLinks=()=>counts.reconstructed_carries+forcedCounts.reconstructed_carries;
 const norm=(p,c)=>{for(const x of p)c=Math.floor((x+c)/10);return c;},lowCache=new Map();
 function low(t,i){const key=t+"/"+i;if(lowCache.has(key))return lowCache.get(key);const p=stages.get(t).states[i],r=leftRows[t%8],L=norm(p,norm(r.slice(0,Math.floor((t+3)/4)%20),norm(r.concat(r),0)));ck(integer(L,0,1),"source low carry bit");lowCache.set(key,L);return L;}
 function linked(t,i,extras,eta){const p=stages.get(t).states[i],L=low(t,i),high=Array(extras.length+1);high[extras.length]=eta;
  for(let a=extras.length-1;a>=0;a--)high[a]=Math.floor((extras[a]+high[a+1])/10);
  const next=[],lows=[L];for(let a=0;a<extras.length;a++){const digit=extras[a],h=t%2===1?(digit+high[a+1])%10:((a===0?p[p.length-1]:extras[a-1])+high[a])%10;next.push((digit+lows[a])%10+h);lows.push(Math.floor((digit+lows[a])/10));}
  ck(high.every(c=>integer(c,0,1))&&lows.every(c=>integer(c,0,1))&&next.every(x=>integer(x,0,18)),"linked arithmetic bounds");
  return{old_carry:high[0],high_carries:high,low_carries:lows,next_extras:next};
 }
 function unforcedOrigin(layer,t,i,xs){return layer===1?oneNeg(t,i,xs[0]):layer===2?twoNeg(t,i,...xs):threeNeg(t,i,...xs);}

 function priorRef(layer,t,i,xs,origin){
  const key=[layer,t,i,...xs].join(","),forest=(layer===3?"W20ScalarT240.Terminal22PersistentThreeColumnFourCut.threeTree":"W20ScalarT240.Terminal22Preimage171Earlier."+(layer===1?"oneTree":"twoTree"))+t;
  if(!usedPrior.has(key))usedPrior.set(key,{layer,phase:t,old_index:i,extras:xs.slice(),row:stages.get(t).states[i].concat(xs),origin,forest,qualification:"EXACT_RETAINED_SOURCE_MEMBERSHIP_NOT_NEW_NATIVE_ACCEPTANCE"});
  return{kind:"prior_"+layer,phase:t,old_index:i,extras:xs.slice(),forest};
 }
 function priorForcedRef(layer,t,i,xs,code,r){
  const key=[layer,t,i,...xs,code].join(","),forest="W20ScalarT240.Terminal22Preimage171Earlier.forced"+(layer===1?"One":"Two")+t+"_"+code+"Tree";
  if(!usedForcedPrior.has(key))usedForcedPrior.set(key,{layer,phase:t,old_index:i,extras:xs.slice(),remaining_code:code,row:stages.get(t).states[i].concat(xs),forest,...r});
  return{kind:"prior_forced_"+layer,phase:t,old_index:i,extras:xs.slice(),remaining_code:code,forest};
 }
 function add(layer,t,i,xs){
  budget();ck(integer(layer,1,3)&&xs.length===layer&&integer(t,22,53)&&integer(i,0,stages.get(t).states.length-1)&&xs.every(x=>integer(x,0,18)),"unforced requested state shape");
  if(layer>1&&oneNeg(t,i,xs[0]))return add(1,t,i,xs.slice(0,1));
  if(layer>2&&twoNeg(t,i,xs[0],xs[1]))return add(2,t,i,xs.slice(0,2));
  const origin=unforcedOrigin(layer,t,i,xs);ck(origin!==null,"state absent from complete saved-negative memo "+[layer,t,i,...xs]);
  const key=xs.reduce((a,x)=>19*a+x,i),prior=[priorOne,priorTwo,priorThree][layer-1].get(t);
  if(prior.has(key))return priorRef(layer,t,i,xs,prior.get(key));
  const l=levels[layer-1].get(t);if(l.keys.has(key))return{kind:"new_"+layer,phase:t,node:l.keys.get(key)};
  ck(t<53,"no unproved dead phase53 endpoint");ck(totalStates()<limits.max_new_states,"combined forced/unforced state limit");
  const index=l.nodes.length;l.keys.set(key,index);l.nodes.push({old_index:i,extras:xs.slice(),row:stages.get(t).states[i].concat(xs),negative_origin:origin});counts[["new_one_states","new_two_states","new_three_states"][layer-1]]++;
  for(let eta=0;eta<2;eta++){
   budget();ck(totalLinks()<limits.max_reconstructed_carries,"combined forced/unforced link limit");counts.reconstructed_carries++;
   const u=linked(t,i,xs,eta),e=out.get(t).get(2*i+u.old_carry),branch={source:index,eta,...u};
   if(e===undefined){counts.absent_edge_obligations++;l.branches.push({...branch,status:"SAVED_BASE_EDGE_ABSENT_FINITE_REJECTION_REQUIRED",obligation:"Full partialEdgeB plus exact projected target guard must reject this inlet; absence is not a mathematical premise."});}
   else{counts.present_saved_edges++;const target=add(layer,t+1,e.target,u.next_extras);l.branches.push({...branch,status:"SAVED_EDGE_TO_ALREADY_NEGATIVE_STATE",saved_edge_index:e.saved_edge_index,target_old_index:e.target,target});}
  }return{kind:"new_"+layer,phase:t,node:index};
 }
 function forced(layer,t,i,xs,code){
  budget();ck(integer(layer,1,3)&&xs.length===layer&&integer(t,22,25)&&integer(code,0,2**(25-t)-1)&&integer(i,0,stages.get(t).states.length-1)&&xs.every(x=>integer(x,0,18)),"forced state shape and suffix");
  for(let n=1;n<=layer;n++)if(unforcedOrigin(n,t,i,xs.slice(0,n)))return add(n,t,i,xs.slice(0,n));
  ck(t<25,"forced endpoint lacks an already recorded unforced negative");
  if(layer===3&&forcedOrigin(2,t,i,xs.slice(0,2),code))return forced(2,t,i,xs.slice(0,2),code);
  for(let n=1;n<=Math.min(layer,2);n++){
   const sub=xs.slice(0,n),k=sub.reduce((a,x)=>19*a+x,i)*8+code,prior=priorForced[n-1].get(t);
   if(prior.has(k))return priorForcedRef(n,t,i,sub,code,prior.get(k));
  }
  const origin=forcedOrigin(layer,t,i,xs,code);ck(origin!==null,"forced state absent from complete saved-negative memo "+[layer,t,i,...xs,code]);
  const key=xs.reduce((a,x)=>19*a+x,i)*8+code,l=forcedLevels[layer-1].get(t);if(l.keys.has(key))return{kind:"forced_"+layer,phase:t,node:l.keys.get(key)};
  ck(totalStates()<limits.max_new_states,"combined forced/unforced state limit");
  const index=l.nodes.length;l.keys.set(key,index);l.nodes.push({old_index:i,extras:xs.slice(),row:stages.get(t).states[i].concat(xs),remaining_code:code,required_carry:code&1,original_negative:origin});forcedCounts[["one_states","two_states","three_states"][layer-1]]++;
  for(let eta=0;eta<2;eta++){
   budget();ck(totalLinks()<limits.max_reconstructed_carries,"combined forced/unforced link limit");forcedCounts.reconstructed_carries++;
   const u=linked(t,i,xs,eta),branch={source:index,eta,...u};
   if(u.old_carry!==(code&1)){forcedCounts.gate_rejections++;l.branches.push({...branch,status:"FORCED_CARRY_GATE_REJECTION",required_carry:code&1,obligation:"The finite source-gate antecedent must reject this same inlet; no actual carry is substituted."});continue;}
   const e=out.get(t).get(2*i+u.old_carry);
   if(e===undefined){forcedCounts.absent_edge_obligations++;l.branches.push({...branch,status:"SAVED_BASE_EDGE_ABSENT_FINITE_REJECTION_REQUIRED",obligation:"Full partialEdgeB plus exact target guard must reject this inlet; saved absence is not a premise."});continue;}
   forcedCounts.present_saved_edges++;const target=forced(layer,t+1,e.target,u.next_extras,code>>1);
   l.branches.push({...branch,status:"SAVED_EDGE_TO_ALREADY_NEGATIVE_STATE",saved_edge_index:e.saved_edge_index,target_old_index:e.target,remaining_code:code>>1,target});
  }return{kind:"forced_"+layer,phase:t,node:index};
 }

 // Normalize fixed saved requests. No incoming enumeration is performed.
 const dimensions={ONE_NEGATIVE:1,TWO_NEGATIVE:2,THIRD_NEGATIVE:3,TWO_FORCED_NEGATIVE:2,THIRD_FORCED_NEGATIVE:3};
 const seeds=new Map(),requestCounts={initial:0,free65_shorter:0,free65_late_untouched:0},labelCounts={};
 function request(label,st,locator,provider){
  budget();const layer=dimensions[label],t=st.phase,i=st.old_index,forcedFlag=label.includes("FORCED"),code=forcedFlag?st.remaining_forced_code:null;
  ck(layer&&integer(t,22,53)&&integer(i,0,stages.get(t).states.length-1)&&st.extras.length===3&&st.extras.every(x=>integer(x,0,18)),"exact requested state shape");
  const base=stages.get(t).states[i],xs=st.extras.slice(0,layer);
  ck(same(st.prefix,base.concat(st.extras))&&st.full_depth===base.length+3,"same physical requested full prefix");
  if(st.retained_depth!==undefined)ck(st.retained_depth===base.length,"same retained base depth");
  if(forcedFlag)ck(integer(t,22,24)&&integer(code,0,2**(25-t)-1),"same saved forced suffix");
  const origin=forcedFlag?forcedOrigin(layer,t,i,xs,code):unforcedOrigin(layer,t,i,xs);
  ck(origin!==null,"original request label has no exact saved-negative provenance");
  if(provider){
   ck(same(provider.prefix,base.concat(xs))&&provider.status==="EXPLICIT_SHORTER_FINITE_PROVIDER_OBLIGATION","FREE65 exact projected prefix qualification");
   const r=provider.saved_record,source={firstBase:oneBase,firstDelta:oneDelta,twoBase,thirdBase}[r.origin];
   ck(source&&["levels","memo_extension"].includes(r.field)&&integer(r.level_ordinal,0,31),"FREE65 original memo locator");
   const level=source[r.field][r.level_ordinal];ck(level.phase===t,"FREE65 exact original phase");let row;
   if(layer===1){const names=r.origin==="firstBase"?["visited","live","witness_eta_one"]:["visited_added","live_added","witness_eta_one_added"];
    ck(r.entry_ordinal===i,"FREE65 one original row index");row=[i,...names.map(n=>level[n][i])];
   }else{ck(integer(r.entry_ordinal,0,level.entries.length-1),"FREE65 exact bucket ordinal");row=level.entries[r.entry_ordinal];}
   ck(same(r.complete_saved_row,row)&&same(row.slice(0,layer),[i,...xs.slice(0,layer-1)])&&r.visited===row[layer]&&r.live===row[layer+1]&&r.tested_bit===xs[layer-1]&&(r.visited&(1<<r.tested_bit))&&!(r.live&(1<<r.tested_bit))&&r.value==="COMPLETE_SAVED_NEGATIVE","FREE65 full original negative row identity");
  }
  const key=[layer,t,i,...xs,forcedFlag?code:"U"].join("/");
  if(!seeds.has(key))seeds.set(key,{id:key,label,layer,phase:t,old_index:i,extras:xs,remaining_code:code,row:base.concat(xs),original_negative:origin,requests:[]});
  seeds.get(key).requests.push({...locator,original_label:label,full_state_id:st.id??null});labelCounts[label]=(labelCounts[label]||0)+1;
 }
 ck(Array.isArray(initialRequests)&&initialRequests.length===28479,"exact retained initial/early unbound universe");
 for(let j=0;j<initialRequests.length;j++){
  const r=initialRequests[j];ck(r.status==="NO_MEMBERSHIP_IN_COMPARED_FORMAL_FORESTS"&&r.bindings.length===0,"unbound provider qualification preserved");
  request(r.label,r.state,{input:"initialRequests",record:j,original_external_line:r.original_line,origin:r.origin});requestCounts.initial++;
 }
 ck(Array.isArray(free65Requests)&&free65Requests.length===9990,"exact old FREE65 external provider stream");
 for(let j=0;j<free65Requests.length;j++){
  const r=free65Requests[j],label=r.provider.kind;
  if(label==="EXACT_EXISTING_LATE_FOREST_MEMBERSHIP"){requestCounts.free65_late_untouched++;continue;}
  ck(["ONE_NEGATIVE","TWO_NEGATIVE","THIRD_NEGATIVE"].includes(label),"no full-depth provider imported");
  request(label,r.state,{input:"free65Requests",line:j+1,reference_kind:r.reference_kind},r.provider);requestCounts.free65_shorter++;
 }
 ck(requestCounts.free65_shorter===8618&&requestCounts.free65_late_untouched===1372&&seeds.size===4238,"exact narrowed request boundary");
 const seedCounts={};for(const s of seeds.values())seedCounts[s.label]=(seedCounts[s.label]||0)+1;
 ck(same(seedCounts,{TWO_FORCED_NEGATIVE:1246,THIRD_FORCED_NEGATIVE:1578,ONE_NEGATIVE:115,THIRD_NEGATIVE:991,TWO_NEGATIVE:308}),"exact projected request families");
 const initial=[];
 for(const s of seeds.values()){
  const target=s.remaining_code===null?add(s.layer,s.phase,s.old_index,s.extras):forced(s.layer,s.phase,s.old_index,s.extras,s.remaining_code);
  initial.push({...s,target});
 }
 ck(totalLinks()===2*totalStates(),"both Fin2 obligations for every newly serialized state");
 const clean=m=>Array.from(m.values(),({phase,nodes,branches})=>({phase,nodes,branches}));
 const ls=levels.map(clean),fl=forcedLevels.map(clean);
 ck(ls.every(a=>a[31].phase===53&&a[31].nodes.length===0),"all new unforced phase53 forests empty");
 const refs=m=>Array.from(m.values()).sort((a,b)=>a.phase-b.phase||a.layer-b.layer||a.old_index-b.old_index||JSON.stringify(a.extras).localeCompare(JSON.stringify(b.extras)));
 return{schema:"p196-selected16-shorter-provider-fixed-negative-closure-v1",status:"SAVED_NEGATIVE_DAG_EXTRACTED_ALL_LEAN_OBLIGATIONS_PENDING",
  scope:"Only the 4238 projected ONE/TWO/THIRD requests from the two pinned request files; no full-depth FREE65/LATE65 source expansion.",
  initial,request_counts:requestCounts,request_label_counts:labelCounts,seed_counts:seedCounts,
  one_levels:ls[0],two_levels:ls[1],three_levels:ls[2],forced_one_levels:fl[0],forced_two_levels:fl[1],forced_three_levels:fl[2],
  counts,forced_counts:forcedCounts,prior_counts:priorCounts,prior_forced_counts:priorForcedCounts,used_prior:refs(usedPrior),used_prior_forced:refs(usedForcedPrior),
  inherited_classifications:{one:oneCount,two:twoCount,third_original:66547,third_sparse:sparseCount,sparse_live:sparseLive},
  final_phase:53,limits,elapsed_ms:Date.now()-start,
  finite_obligations:["Every requested physical prefix must have a checked finite forest membership, with its exact phase and forced suffix retained.",
   "Every finite step must cover both actual Fin2 inlet alternatives using full partialEdgeB and the unchanged shortest-prefix target guard.",
   "Missing saved edges and carry-gate rejections remain explicit finite implications, never axioms or absence premises.",
   "Existing Earlier75 one/two and old185 third sources are exact dependencies, with their prior native qualifications unchanged.",
   "The 2740 omitted initial triples remain separate unclassified obligations; this closure does not assign them a truth value."],
  qualification:"Only saved-negative membership is read. Local linked coefficient expressions reconstruct two obligations for an already classified state. No new truth value, feasibility search, original query replay, Lean invocation, original object adoption, or current cohort mutation is permitted.",
  new_feasibility_queries:0,original_query_replays:0,classification_mutations:0,Lean_invocations:0,old_proofs_reexecuted:0};
}
if(typeof module!=="undefined")module.exports={extractSelected16ShorterClosure};


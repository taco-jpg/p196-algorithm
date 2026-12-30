function reviewForestExtensionData(data,flat,dp,oldData,midData,H){
 const checks=[];const ck=(name,pass)=>{checks.push({name,pass:!!pass});if(!pass)throw Error(name);};
 const eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b),key=(phase,i,q)=>phase+"/"+i+"/"+q;
 const stages=new Map(flat.source_stages.map(x=>[x.phase,x])),memo=new Map(dp.levels.map(x=>[x.phase,x]));
 const old=new Map(),mid=new Map();
 for(const [obj,map] of [[oldData,old],[midData,mid]])for(const l of obj.levels)for(const n of l.nodes)map.set(key(l.phase,n.old_index,n.extra),n.row);
 ck("prior old states count",old.size===8898);ck("prior middle states count",mid.size===15848);
 ck("exact new parameter",eq(data.parameter,[10,1,5,18]));
 ck("exact seed",eq(data.seed,[18,11,6,13,16,15,9,7,6,2,5,18]));
 ck("exact eighteen extras",eq(data.excluded_extra_values,Array.from({length:18},(_,i)=>i))&&data.sole_uncoupled_live_extra===18);
 const root=dp.roots.find(x=>eq(x.parameter,data.parameter));ck("exact saved DP root",!!root&&root.old_index===626&&root.live_extra_mask===262144);
 ck("exact phase range",eq(data.levels.map(x=>x.phase),Array.from({length:24},(_,i)=>i+22)));
 ck("empty boundary45",data.first_empty_new_phase===45&&data.last_needed_phase===45&&data.levels[23].nodes.length===0);
 const nodeRecords=[],edgeRecords=[],absentRecords=[],targetRecords=[],coverage=[];
 const levels=new Map(data.levels.map(x=>[x.phase,x])),slotMaps=new Map(data.levels.slice(0,-1).map(x=>[x.phase,new Map()]));
 let nodes=0,newLinks=0,prior1Links=0,prior2Links=0;
 for(const l of data.levels){
  const st=stages.get(l.phase),m=memo.get(l.phase),seen=new Set(),seenRows=new Set();ck("saved phase "+l.phase,!!st&&!!m);
  for(let i=0;i<l.nodes.length;i++){
   const n=l.nodes[i],k=key(l.phase,n.old_index,n.extra),r=st.states[n.old_index];
   ck("bounded node "+l.phase+"/"+i,Number.isSafeInteger(n.old_index)&&n.old_index>=0&&Array.isArray(r)&&Number.isSafeInteger(n.extra)&&n.extra>=0&&n.extra<=18);
   ck("exact full row "+l.phase+"/"+i,eq(n.row,r.concat([n.extra]))&&n.row.every(x=>Number.isSafeInteger(x)&&x>=0&&x<=18));
   ck("saved dead node "+l.phase+"/"+i,!!(m.visited[n.old_index]&(1<<n.extra))&&!(m.live[n.old_index]&(1<<n.extra)));
   ck("new outside old layers "+l.phase+"/"+i,!old.has(k)&&!mid.has(k)&&!(m.prior_dead[n.old_index]&(1<<n.extra)));
   ck("unique state and row "+l.phase+"/"+i,!seen.has(k)&&!seenRows.has(JSON.stringify(n.row)));seen.add(k);seenRows.add(JSON.stringify(n.row));nodes++;
   nodeRecords.push({phase:l.phase,index:i,old_index:n.old_index,extra:n.extra,row:n.row,saved_dead:true,new_outside_prior_layers:true});
  }
  if(l.phase===22){ck("initial edges empty",l.edges.length===0);ck("all initial rows exact",eq(l.nodes.map(x=>x.row),Array.from({length:18},(_,q)=>data.seed.concat([q]))));continue;}
  const s=l.phase-1,prev=levels.get(s),slots=slotMaps.get(s);
  for(let i=0;i<l.edges.length;i++){
   const e=l.edges[i],n=prev.nodes[e.source],oe=st.edges[e.old_edge],sk=e.source+"/"+e.eta;
   ck("bounded edge "+l.phase+"/"+i,!!n&&Array.isArray(oe)&&[0,1].includes(e.eta)&&[0,1].includes(e.old_carry));
   ck("exact stored old edge "+l.phase+"/"+i,eq(oe,[n.old_index,e.old_carry,e.target_old_index]));
   ck("unique source carry slot "+l.phase+"/"+i,!slots.has(sk));slots.set(sk,{kind:"edge",destination_phase:l.phase,index:i});
   const targetRow=st.states[e.target_old_index]?.concat([e.target_extra]),m=memo.get(l.phase);
   ck("saved target dead "+l.phase+"/"+i,Array.isArray(targetRow)&&e.target_extra>=0&&e.target_extra<=18&&Number.isSafeInteger(e.target_extra)&&!!(m.visited[e.target_old_index]&(1<<e.target_extra))&&!(m.live[e.target_old_index]&(1<<e.target_extra)));
   if(e.target_kind==="new"){const dest=l.nodes[e.target];ck("exact new destination "+l.phase+"/"+i,!!dest&&dest.old_index===e.target_old_index&&dest.extra===e.target_extra&&eq(dest.row,targetRow));newLinks++;}
   else {const k=key(l.phase,e.target_old_index,e.target_extra),which=e.target_kind==="prior1"?old:e.target_kind==="prior2"?mid:null;ck("exact prior destination "+l.phase+"/"+i,!!which&&eq(which.get(k),targetRow));if(e.target_kind==="prior1")prior1Links++;else prior2Links++;}
   edgeRecords.push({phase:l.phase,index:i,source_row:n.row,old_edge:oe,target_row:targetRow,...e});
  }
 }
 for(let i=0;i<data.rejected.length;i++){
  const r=data.rejected[i],l=levels.get(r.phase),st=stages.get(r.phase+1),n=l?.nodes[r.source],slots=slotMaps.get(r.phase),sk=r.source+"/"+r.eta;
  ck("bounded absent slot "+i,!!n&&!!slots&&[0,1].includes(r.eta)&&[0,1].includes(r.old_carry));
  ck("stored edge genuinely absent "+i,!st.edges.some(e=>e[0]===n.old_index&&e[1]===r.old_carry));
  ck("disjoint absent slot "+i,!slots.has(sk));slots.set(sk,{kind:"saved_absent",index:i});
  absentRecords.push({...r,source_old_index:n.old_index,source_row:n.row,qualification:"Absence is checked only against saved graph records. It is not a premise of any Lean transition statement."});
 }
 for(const l of data.levels.slice(0,-1)){
  const slots=slotMaps.get(l.phase);for(let i=0;i<l.nodes.length;i++)for(const c of [0,1])ck("complete source carry coverage "+l.phase+"/"+i+"/"+c,slots.has(i+"/"+c));
  ck("exact source slot count "+l.phase,slots.size===2*l.nodes.length);
  coverage.push({phase:l.phase,source_rows:l.nodes.length,source_carry_slots:slots.size,new_links:data.levels.find(x=>x.phase===l.phase+1).edges.filter(e=>e.target_kind==="new").length,prior_links:data.levels.find(x=>x.phase===l.phase+1).edges.filter(e=>e.target_kind!=="new").length,absent_slots:data.rejected.filter(e=>e.phase===l.phase).length});
 }
 const observedPrior=new Set(edgeRecords.filter(e=>e.target_kind!=="new").map(e=>key(e.phase,e.target_old_index,e.target_extra)));
 ck("all prior targets exact",data.prior_targets.length===observedPrior.size);
 for(let i=0;i<data.prior_targets.length;i++){const t=data.prior_targets[i],k=key(t.phase,t.old_index,t.extra),m=t.prior_kind===1?old:t.prior_kind===2?mid:null;ck("complete prior target "+i,observedPrior.has(k)&&!!m&&eq(m.get(k),t.row));targetRecords.push(t);}
 ck("exact new state total",nodes===1302&&nodes===data.counts.new_states);
 ck("exact new edge total",newLinks===2116&&newLinks===data.counts.new_links);
 ck("exact prior links",prior1Links===0&&prior2Links===144&&prior1Links===data.counts.prior1_links&&prior2Links===data.counts.prior2_links);
 ck("exact complete carry accounting",2*nodes===2604&&newLinks+prior1Links+prior2Links+data.rejected.length===2604&&data.counts.carry_values_reconstructed===2604);
 ck("exact absent count",data.rejected.length===344&&data.counts.absent_saved_edges===344);
 ck("exact seventy-two middle targets",targetRecords.length===72&&targetRecords.every(t=>t.prior_kind===2));
 ck("no new query or native claim",data.new_feasibility_queries===0&&data.Lean_invocations===0);
 return {schema:"p196-forest-extension26-independent-saved-data-comparison-v1",checks,failed:0,nodeRecords,edgeRecords,absentRecords,targetRecords,coverage,counts:{new_rows:nodes,new_links:newLinks,prior_links:prior1Links+prior2Links,prior_targets:targetRecords.length,carry_slots:2604,absent_slots:data.rejected.length},qualification:"Structural saved-data comparison only: no partialRaw, partialEdgeB, low/high normalization, guard or model arithmetic was executed. Lean statements independently quantify both original carry values."};
}
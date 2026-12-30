function filterSavedThreeRowBoundary(d,prior,incoming,leftRows){
 const expect=(v,m)=>{if(!v)throw Error(m);},same=(a,b)=>JSON.stringify(a)===JSON.stringify(b),key=p=>[p.V,p.K,p.x,p.y].join(","),rk=q=>q.join(",");
 const norm=(q,c)=>{for(const x of q)c=Math.floor((x+c)/10);return c;},lowCache=new Map(),lowRecords=[];
 const inlet=t=>{const r=leftRows[t%8];return norm(r.slice(0,Math.floor((t+3)/4)%20),norm(r.concat(r),0));};
 function low(t,q){const k=t+"|"+rk(q);if(!lowCache.has(k)){const n=norm(q,inlet(t));expect(n===0||n===1,"low bit");lowCache.set(k,n);lowRecords.push({phase:t,row:q,left_low:inlet(t),low_exit:n});}return lowCache.get(k);}
 const chains={early:d.early_stages,common:d.common_stages,A:d.twelve_fourteen_branch,B:d.other45_branch};
 expect(leftRows.length===8&&leftRows.every(x=>x.length===20),"stock");
 expect(same(d.parameters.map(p=>p.row),d.early_stages[0].states),"root identity");
 const join36=prior.join36,join45=prior.join45;
 expect(join36.length===d.early_stages.at(-1).states.length,"join36 size");
 join36.forEach((j,i)=>expect(same(d.early_stages.at(-1).states[i],d.common_stages[0].states[j]),"join36 row"));
 join45.forEach((j,i)=>expect(same(d.common_stages.at(-1).states[i],chains[j.branch][0].states[j.index]),"join45 row"));
 const bit=(carry,memory)=>1<<(2*carry+memory),toCarry=m=>(m&1?1:0)|(m&4?2:0);
 function back(tag,endMasks){
  const g=chains[tag],out=Array(g.length),last=g.length-1;expect(endMasks.length===g[last].states.length,"terminal length");
  out[last]={phase:g[last].phase,masks:endMasks.slice(),choices:g[last].states.map(()=>[null,null,null,null]),old_rejections:0,new_rejections:0};
  for(let j=last-1;j>=0;j--){
   const source=g[j],target=g[j+1],next=out[j+1],masks=source.states.map(()=>0),choices=source.states.map(()=>[null,null,null,null]);let oldReject=0,newReject=0;
   expect(target.phase===source.phase+1,"consecutive");
   target.edges.forEach((e,edgeIndex)=>{
    const [i,c,k]=e,q=source.states[i];expect(q&&target.states[k]&&(c===0||c===1),"edge range");
    expect(target.states[k].length===q.length-(source.phase%4===0?1:0),"width");
    for(let n=0;n<2;n++){
     const nextMemory=source.phase%2===1&&n===c&&low(source.phase,q)!==c?1:0;
     if(!(next.masks[k]&bit(n,nextMemory)))continue;
     const oldBad=source.phase%2===0&&q.at(-1)===9&&low(source.phase,q)!==c&&n===c;
     if(oldBad){oldReject++;continue;}
     for(let memory=0;memory<2;memory++){
      const newBad=source.phase%2===0&&memory===1&&q.at(-1)===9&&low(source.phase,q)===c&&n===c;
      if(newBad){newReject++;continue;}
      const b=2*c+memory;masks[i]|=1<<b;if(choices[i][b]===null)choices[i][b]=[edgeIndex,n,nextMemory];
     }
    }
   });
   out[j]={phase:source.phase,masks,choices,old_rejections:oldReject,new_rejections:newReject};
  }return out;
 }
 const A=back("A",d.twelve_fourteen_branch.at(-1).states.map(()=>15)),B=back("B",d.other45_branch.at(-1).states.map(()=>15));
 const common=back("common",join45.map(x=>(x.branch==="A"?A:B)[0].masks[x.index]));
 const early=back("early",join36.map(j=>common[0].masks[j])),filtered={A,B,common,early};
 let checks=0;
 for(const [tag,levels]of Object.entries(filtered)){
  const old=prior.filtered_carry_states[tag];expect(levels.length===old.length,"stage count");
  levels.forEach((level,j)=>{expect(level.phase===old[j].phase&&level.masks.length===old[j].masks.length,"stage shape");level.masks.forEach((m,i)=>{
   const base=toCarry(m);expect((base&old[j].masks[i])===base,"monotone old");
   for(let c=0;c<2;c++){expect(!(m&bit(c,1))||!!(m&bit(c,0)),"memory monotone");if(level.phase%2===1)expect(!!(m&bit(c,0))===!!(m&bit(c,1)),"odd memory irrelevant");}
   checks++;
  });});
 }
 const live=d.parameters.filter((p,i)=>toCarry(early[0].masks[i])!==0),liveKeys=new Set(live.map(key));
 expect(prior.counts.new_roots===595&&prior.surviving_parameters.length===595,"baseline595");
 const oldKeys=new Set(prior.surviving_parameters.map(key));expect(live.every(p=>oldKeys.has(key(p))),"root subset");
 const incomingLive=prior.incoming_surviving_parameters.filter(p=>liveKeys.has(key(p)));
 const triples=ps=>[...new Map(ps.map(p=>[[p.V,p.K,p.x].join(","),[p.V,p.K,p.x]])).values()],pairs=ps=>[...new Map(ps.map(p=>[[p.V,p.K].join(","),[p.V,p.K]])).values()];
 const removed=prior.surviving_parameters.filter(p=>!liveKeys.has(key(p))),incomingRemoved=prior.incoming_surviving_parameters.filter(p=>!liveKeys.has(key(p)));
 const summaries=Object.fromEntries(Object.entries(filtered).map(([tag,levels])=>[tag,levels.map(s=>({phase:s.phase,live_rows:s.masks.filter(m=>toCarry(m)).length,live_carry_states:s.masks.reduce((a,m)=>a+((m&1)?1:0)+((m&4)?1:0),0),old_rejections:s.old_rejections,new_rejections:s.new_rejections}))]));
 return {schema:"P196.saved-three-row-boundary-filter.v1",status:"COMPUTATIONAL_ONLY_NOT_LEAN_VERIFIED",scope:"Old actual carry-labelled DAG; extra memory tracks whether preceding clock0 Q had low!=high and shared high with current R. Initial22 memory=false existentially forgets unrepresented21. Same36 join preserves both memory bits; same45 branch preserved.",formula:"At clock1 source R, last9 and currentLow=currentHigh=nextHigh and preceding-clock0 mismatch with shared high are forbidden.",baseline:{roots:595,incoming:158,triples:31},counts:{roots:live.length,incoming:incomingLive.length,triples:triples(live).length,incoming_triples:triples(incomingLive).length,pairs:pairs(live).length,incoming_pairs:pairs(incomingLive).length,removed:removed.length,incoming_removed:incomingRemoved.length,low_records:lowRecords.length,subset_checks:checks},surviving_parameters:live,incoming_surviving_parameters:incomingLive,surviving_triples:triples(live),incoming_surviving_triples:triples(incomingLive),excluded_previous_survivors:removed,incoming_excluded_previous_survivors:incomingRemoved,filtered_memory_states:filtered,stage_summaries:summaries,low_carry_records:lowRecords,join36,join45,transition_model_calls:0,Lean_invocations:0};
}
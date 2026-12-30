function filterSavedFourRowProduct(d,prior,leftRows,newBadCodes){
 const expect=(v,m)=>{if(!v)throw Error(m);},same=(a,b)=>JSON.stringify(a)===JSON.stringify(b),key=p=>[p.V,p.K,p.x,p.y].join(","),norm=(q,c)=>{for(const x of q)c=Math.floor((x+c)/10);return c;};
 const cache=new Map(),lowRecords=[],bad=new Set(newBadCodes),pair=(c,n)=>1<<(2*c+n);
 const inlet=t=>{const r=leftRows[t%8];return norm(r.slice(0,Math.floor((t+3)/4)%20),norm(r.concat(r),0));};
 function low(t,q){const k=t+"|"+q.join(",");if(!cache.has(k)){const l=norm(q,inlet(t));expect(l===0||l===1,"low bit");cache.set(k,l);lowRecords.push({phase:t,row:q,left_low:inlet(t),low_exit:l});}return cache.get(k);}
 const oldOK=(s,q,c,n)=>s%2===1||q.at(-1)!==9||low(s,q)===c||n!==c;
 const threeOK=(s,q,r,c,n,e)=>r.at(-1)!==9||low(s,q)===c||n!==c||low(s+1,r)!==c||e!==c;
 const inv36=new Map();prior.join36.forEach((j,i)=>{expect(!inv36.has(j),"36injective");inv36.set(j,i);expect(same(d.early_stages.at(-1).states[i],d.common_stages[0].states[j]),"36row");});
 const flat=[...d.early_stages,...d.common_stages.slice(1).map((s,i)=>i===0?{...s,edges:s.edges.map(e=>[inv36.get(e[0]),e[1],e[2]])}:s)];
 const inv45={A:new Map(),B:new Map()};prior.join45.forEach((x,i)=>{expect(!inv45[x.branch].has(x.index),"45injective");inv45[x.branch].set(x.index,i);expect(same(d.common_stages.at(-1).states[i],(x.branch==="A"?d.twelve_fourteen_branch:d.other45_branch)[0].states[x.index]),"45row");});
 for(let j=1;j<d.twelve_fourteen_branch.length;j++){
  const a=d.twelve_fourteen_branch[j],b=d.other45_branch[j],aprev=d.twelve_fourteen_branch[j-1];expect(a.phase===b.phase,"branch phase");
  const edges=[...a.edges.map(e=>[j===1?inv45.A.get(e[0]):e[0],e[1],e[2]]),...b.edges.map(e=>[j===1?inv45.B.get(e[0]):aprev.states.length+e[0],e[1],a.states.length+e[2]])];
  flat.push({phase:a.phase,states:[...a.states,...b.states],edges,origins:[...a.states.map((_,i)=>["A",i]),...b.states.map((_,i)=>["B",i])]});
 }
 const stage=new Map(flat.map(s=>[s.phase,s])),out=new Map();
 for(const s of flat.slice(1)){const m=new Map(),prev=stage.get(s.phase-1);s.edges.forEach((e,j)=>{expect(e[0]!==undefined&&prev.states[e[0]]&&s.states[e[2]],"edge bounds");const k=e[0]+"/"+e[1];expect(!m.has(k),"saved deterministic edge");m.set(k,{target:e[2],edge:j});});out.set(s.phase-1,m);}
 const edge=(s,i,c)=>out.get(s).get(i+"/"+c);
 function run(useFour){
  const levels=[],byPhase=new Map();
  for(let s=51;s>=23;s-=2){
   const Q=stage.get(s),R=stage.get(s+1),S=stage.get(s+2),T=stage.get(s+3),next=byPhase.get(s+2),masks=Q.states.map(()=>0),choices=Q.states.map(()=>[null,null,null,null]);let rejectedOld=0,rejectedThree=0,rejectedFour=0;
   for(let i=0;i<Q.states.length;i++)for(let c=0;c<2;c++){
    const a=edge(s,i,c);if(!a)continue;const r=R.states[a.target];
    for(let n=0;n<2;n++){const b=edge(s+1,a.target,n);if(!b)continue;const q=Q.states[i],z=S.states[b.target];
     for(let e=0;e<2;e++){
      if(!oldOK(s+1,r,n,e)){rejectedOld++;continue;}
      if(!threeOK(s,q,r,c,n,e)){rejectedThree++;continue;}
      if(s===51){masks[i]|=pair(c,n);if(choices[i][2*c+n]===null)choices[i][2*c+n]=[a.edge,b.edge,e];continue;}
      for(let f=0;f<2;f++){
       if(!(next.masks[b.target]&pair(e,f)))continue;
       const ce=edge(s+2,b.target,e);expect(ce,"next witness edge");const w=T.states[ce.target];
       const code=10*(128*low(s,q)+64*c+32*low(s+1,r)+16*n+8*low(s+2,z)+4*e+2*low(s+3,w)+f)+(r.at(-1)+n)%10;
       if(useFour&&bad.has(code)){rejectedFour++;continue;}
       masks[i]|=pair(c,n);if(choices[i][2*c+n]===null)choices[i][2*c+n]=[a.edge,b.edge,e,f,ce.edge,code];
      }
     }
    }
   }
   const level={phase:s,masks,choices,rejected_old:rejectedOld,rejected_three:rejectedThree,rejected_four:rejectedFour};levels.unshift(level);byPhase.set(s,level);
  }
  const start=stage.get(22),next=byPhase.get(23),masks=start.states.map(()=>0),choices=start.states.map(()=>[null,null]);
  for(let i=0;i<start.states.length;i++)for(let c=0;c<2;c++){const a=edge(22,i,c);if(!a)continue;for(let n=0;n<2;n++)for(let e=0;e<2;e++){if(!(next.masks[a.target]&pair(n,e))||!oldOK(22,start.states[i],c,n))continue;masks[i]|=1<<c;if(choices[i][c]===null)choices[i][c]=[a.edge,n,e];}}
  return{initial:{phase:22,masks,choices},odd_levels:levels};
 }

 expect(d.parameters.every((p,i)=>same(p.row,stage.get(22).states[i])),"root rows");
 const baseline=run(false),filtered=run(true),oldMasks=prior.filtered_memory_states.early[0].masks.map(m=>(m&1?1:0)|(m&4?2:0));
 expect(same(baseline.initial.masks,oldMasks),"exact existing three-row inlet baseline");
 const baselineKeys=d.parameters.filter((p,i)=>baseline.initial.masks[i]).map(key).sort();
 expect(same(baselineKeys,prior.surviving_parameters.map(key).sort())&&baselineKeys.length===579,"baseline579");
 filtered.initial.masks.forEach((m,i)=>expect((m&baseline.initial.masks[i])===m,"root monotone"));
 filtered.odd_levels.forEach((l,j)=>l.masks.forEach((m,i)=>expect((m&baseline.odd_levels[j].masks[i])===m,"state monotone")));
 const live=d.parameters.filter((p,i)=>filtered.initial.masks[i]),keys=new Set(live.map(key)),incoming=prior.incoming_surviving_parameters.filter(p=>keys.has(key(p)));
 const triples=ps=>[...new Map(ps.map(p=>[[p.V,p.K,p.x].join(","),[p.V,p.K,p.x]])).values()],ts=triples(incoming),tskeys=new Set(ts.map(x=>x.join(",")));
 return{schema:"P196.saved-four-row-product-filter.v1",status:"COMPUTATIONAL_ONLY_NOT_LEAN_VERIFIED",width_lower_bound_required:13,scope:"Strictly interior source cut k<=12<width. Two-adjacent-carry states at odd phases retain overlapping four-row relations; actual45 branch origin preserved through53. Four-row constraints stop at source49; base51 uses existing three-row constraints.",baseline:{roots:579,incoming:157,exact_existing_initial_carry_masks:true},counts:{roots:live.length,incoming:incoming.length,root_triples:triples(live).length,incoming_triples:ts.length,removed_roots:579-live.length,removed_incoming:157-incoming.length,low_records:lowRecords.length},surviving_parameters:live,incoming_surviving_parameters:incoming,surviving_triples:triples(live),incoming_surviving_triples:ts,excluded_previous_roots:prior.surviving_parameters.filter(p=>!keys.has(key(p))),excluded_previous_incoming:prior.incoming_surviving_parameters.filter(p=>!keys.has(key(p))),removed_previous_incoming_triples:prior.incoming_surviving_triples.filter(x=>!tskeys.has(x.join(","))),baseline_pair_states:baseline,filtered_pair_states:filtered,stage_summaries:filtered.odd_levels.map(l=>({phase:l.phase,live_rows:l.masks.filter(m=>m!==0).length,pair_states:l.masks.reduce((a,m)=>a+[0,1,2,3].filter(b=>m&(1<<b)).length,0),old:l.rejected_old,three:l.rejected_three,four:l.rejected_four})),flat_stage_origins:flat.map(s=>({phase:s.phase,rows:s.states.length,edges:s.edges.length,origins:s.origins??null})),join36:prior.join36,join45:prior.join45,low_carry_records:lowRecords,transition_model_calls:0,Lean_invocations:0};
}
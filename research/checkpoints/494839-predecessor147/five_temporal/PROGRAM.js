function fiveRowSavedTemporalJoin(d,oldFour,priorLate,suffix,novelCodes,leftRows,fourCodes){
 const ok=(p,m)=>{if(!p)throw Error(m);},same=(a,b)=>JSON.stringify(a)===JSON.stringify(b),bad5=new Set(novelCodes),bad4=new Set(fourCodes),lowCache=new Map(),newLow=[],used=new Map();
 const norm=(q,c)=>{for(const x of q)c=Math.floor((x+c)/10);return c;},inlet=t=>{const r=leftRows[t%8];return norm(r.slice(0,Math.floor((t+3)/4)%20),norm(r.concat(r),0));};
 for(const x of [...oldFour.low_carry_records,...priorLate.new_low_carry_records])lowCache.set(x.phase+"|"+x.row.join(","),x.low_exit);
 function low(t,q){const k=t+"|"+q.join(",");if(!lowCache.has(k)){const l=norm(q,inlet(t));ok(l<2,"low bit");lowCache.set(k,l);newLow.push({phase:t,row:q,left_low:inlet(t),low_exit:l});}return lowCache.get(k);}
 const inv36=new Map(oldFour.join36.map((j,i)=>[j,i]));oldFour.join36.forEach((j,i)=>ok(same(d.early_stages.at(-1).states[i],d.common_stages[0].states[j]),"join36 row"));
 const flat=[...d.early_stages,...d.common_stages.slice(1).map((s,i)=>i===0?{...s,edges:s.edges.map(e=>[inv36.get(e[0]),e[1],e[2]])}:s)],inv45={A:new Map(),B:new Map()};
 oldFour.join45.forEach((x,i)=>{inv45[x.branch].set(x.index,i);ok(same(d.common_stages.at(-1).states[i],(x.branch==="A"?d.twelve_fourteen_branch:d.other45_branch)[0].states[x.index]),"join45 row");});
 for(let j=1;j<d.twelve_fourteen_branch.length;j++){const a=d.twelve_fourteen_branch[j],b=d.other45_branch[j],pa=d.twelve_fourteen_branch[j-1];ok(a.phase===b.phase,"phase");flat.push({phase:a.phase,states:[...a.states,...b.states],edges:[...a.edges.map(e=>[j===1?inv45.A.get(e[0]):e[0],e[1],e[2]]),...b.edges.map(e=>[j===1?inv45.B.get(e[0]):pa.states.length+e[0],e[1],a.states.length+e[2]])]});}
 const saved53=suffix.source_stages[0],mapping=priorLate.mapping53;ok(flat.at(-1).phase===53&&flat.at(-1).states.length===mapping.length,"53shape");mapping.forEach((j,i)=>ok(same(flat.at(-1).states[i],saved53.states[j]),"53row"));
 const edges54=[];suffix.source_stages[1].edges.forEach(e=>mapping.forEach((j,i)=>{if(j===e[0])edges54.push([i,e[1],e[2]]);}));
 flat.push({...suffix.source_stages[1],edges:edges54},...suffix.source_stages.slice(2));const stage=new Map(flat.map(x=>[x.phase,x])),out=new Map();
 for(const s of flat.slice(1)){const m=new Map(),p=stage.get(s.phase-1);s.edges.forEach((e,j)=>{ok(p.states[e[0]]&&s.states[e[2]],"bounds");const k=e[0]+"/"+e[1];ok(!m.has(k),"deterministic");m.set(k,{target:e[2],index:j});});out.set(s.phase-1,m);}const edge=(s,i,c)=>out.get(s)?.get(i+"/"+c);
 const suffixTriples=new Map(suffix.modes[2].levels.filter(l=>l.phase%2===1).map(l=>[l.phase,new Set(l.links.map(x=>[x[0],x[1],x[2],x[4]].join(",")))]));
 const priorMasks=new Map(priorLate.filtered_pair_states.odd_levels.map(x=>[x.phase,x.masks])),levels=[],byPhase=new Map(),base={phase:63,masks:stage.get(63).states.map(()=>0),choices:stage.get(63).states.map(()=>Array(8).fill(null))};
 for(const x of suffix.modes[2].levels.find(l=>l.phase===63).links){const [i,c,n,j,e]=x,a=edge(63,i,c),b=edge(64,j,n);ok(a&&a.target===j&&b&&e<2,"base links");const k=4*c+2*n+e;base.masks[i]|=1<<k;base.choices[i][k]=[a.index,b.index];}levels.unshift(base);byPhase.set(63,base);
 for(let s=61;s>=23;s-=2){const Q=stage.get(s),R=stage.get(s+1),S=stage.get(s+2),T=stage.get(s+3),U=stage.get(s+4),next=byPhase.get(s+2),masks=Q.states.map(()=>0),choices=Q.states.map(()=>Array(8).fill(null));let rejected5=0,rejected4=0;
  for(let i=0;i<Q.states.length;i++)for(let c=0;c<2;c++){const a=edge(s,i,c);if(!a)continue;const q=Q.states[i],r=R.states[a.target];
   for(let n=0;n<2;n++){const b=edge(s+1,a.target,n);if(!b)continue;const z=S.states[b.target];
    if(s<53&&!(priorMasks.get(s)[i]&(1<<(2*c+n))))continue;
    for(let e=0;e<2;e++){
     if(s>=53){const si=s===53?mapping[i]:i;if(!suffixTriples.get(s).has([si,c,n,e].join(",")))continue;}
     else {if(r.at(-1)===9&&low(s+1,r)!==n&&e===n)continue;if(r.at(-1)===9&&low(s,q)!==c&&n===c&&low(s+1,r)===c&&e===c)continue;}
     const ce=edge(s+2,b.target,e);if(!ce)continue;const w=T.states[ce.target];
     for(let f=0;f<2;f++){const de=edge(s+3,ce.target,f);if(!de)continue;const u=U.states[de.target];
      for(let g=0;g<2;g++){if(!(next.masks[b.target]&(1<<(4*e+2*f+g))))continue;
       const bits4=128*low(s,q)+64*c+32*low(s+1,r)+16*n+8*low(s+2,z)+4*e+2*low(s+3,w)+f,digitR=(r.at(-1)+n)%10,code4=10*bits4+digitR;
       if(s<=51&&bad4.has(code4)){rejected4++;continue;}
       const code5=100*(4*bits4+2*low(s+4,u)+g)+10*digitR+(w.at(-1)+f)%10;
       if(bad5.has(code5)){rejected5++;if(!used.has(code5))used.set(code5,{phase:s,row:i,c,n,e,f,g,code:code5});continue;}
       const k=4*c+2*n+e;masks[i]|=1<<k;if(choices[i][k]===null)choices[i][k]=[a.index,b.index,f,g,ce.index,de.index,code4,code5];
      }
     }
    }
   }
  }
  const l={phase:s,masks,choices,rejected_five:rejected5,rejected_four:rejected4};levels.unshift(l);byPhase.set(s,l);
 }
 const pairProjection=m=>{let p=0;for(let k=0;k<8;k++)if(m&(1<<k))p|=1<<(k>>1);return p;};
 for(const l of levels.filter(l=>l.phase<53))l.masks.forEach((m,i)=>ok((pairProjection(m)&priorMasks.get(l.phase)[i])===pairProjection(m),"old mask monotone"));
 const start=stage.get(22),next=byPhase.get(23),masks=start.states.map(()=>0),choices=start.states.map(()=>[null,null]);
 for(let i=0;i<start.states.length;i++)for(let c=0;c<2;c++){const a=edge(22,i,c);if(!a)continue;for(let k=0;k<8;k++)if(next.masks[a.target]&(1<<k)){const n=k>>2;if(start.states[i].at(-1)===9&&low(22,start.states[i])!==c&&n===c)continue;masks[i]|=1<<c;if(choices[i][c]===null)choices[i][c]=[a.index,k];}}
 masks.forEach((m,i)=>ok((m&priorLate.filtered_pair_states.initial.masks[i])===m,"root monotone"));
 const key=p=>[p.V,p.K,p.x,p.y].join(","),live=d.parameters.filter((_,i)=>masks[i]),keys=new Set(live.map(key)),incoming=priorLate.incoming_surviving_parameters.filter(p=>keys.has(key(p))),trips=new Set(incoming.map(p=>[p.V,p.K,p.x].join(",")));
 return{schema:"P196.five-row-saved-temporal-join.v1",status:"COMPUTATIONAL_ONLY_NOT_LEAN_VERIFIED",initial:{phase:22,masks,choices},odd_levels:levels,pair_masks23:next.masks.map(pairProjection),surviving_parameters:live,incoming_surviving_parameters:incoming,excluded_previous_roots:priorLate.surviving_parameters.filter(p=>!keys.has(key(p))),excluded_previous_incoming:priorLate.incoming_surviving_parameters.filter(p=>!keys.has(key(p))),novel_codes_used:[...used.keys()].sort((a,b)=>a-b),first_rejected_contexts:[...used.values()],new_low_carry_records:newLow,counts:{roots:live.length,incoming:incoming.length,triples:trips.size,novel_codes_used:used.size,new_low_records:newLow.length,five_rejections:levels.reduce((n,l)=>n+(l.rejected_five||0),0)},scope:"New triple-carry state joins on the saved22..65 DAG; only novel five-cell zero-outdegree codes are added. Prefix four-row gates stop at51; suffix three-row links are reused exactly. No late four-row query is performed.",model_calls:0,old_selector_replays:0,Lean_invocations:0};
}
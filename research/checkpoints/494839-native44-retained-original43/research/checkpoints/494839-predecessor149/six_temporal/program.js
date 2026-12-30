function sixRowSavedTemporalJoin(flat,five,local,oldFour,priorLate,leftRows,parameters,fiveOutdegree) {
 const ok=(v,m)=>{if(!v)throw Error(m);};
 const stage=new Map(flat.map(s=>[s.phase,s])),out=new Map(),old=new Map(five.odd_levels.map(s=>[s.phase,s]));
 for(const s of flat.slice(1)){const map=new Map();for(let j=0;j<s.edges.length;j++){const e=s.edges[j],key=e[0]+"/"+e[1];ok(!map.has(key),"deterministic");map.set(key,{target:e[2],index:j});}out.set(s.phase-1,map);}
 const edge=(s,i,c)=>out.get(s)?.get(i+"/"+c),lowCache=new Map(),newLow=[];
 for(const r of [...oldFour.low_carry_records,...priorLate.new_low_carry_records,...five.new_low_carry_records])lowCache.set(r.phase+"|"+r.row.join(","),r.low_exit);
 const norm=(q,c)=>{for(const x of q)c=Math.floor((x+c)/10);return c;};
 const inlet=t=>{const r=leftRows[t%8];return norm(r.slice(0,Math.floor((t+3)/4)%20),norm(r.concat(r),0));};
 function low(t,q){const key=t+"|"+q.join(",");if(!lowCache.has(key)){const v=norm(q,inlet(t));ok(v<2,"low bit");lowCache.set(key,v);newLow.push({phase:t,row:q,left_low:inlet(t),low_exit:v});}return lowCache.get(key);}
 const code5=(s,q,r,z,t,u,c,n,e,f,g)=>100*(512*low(s,q)+256*c+128*low(s+1,r)+64*n+32*low(s+2,z)+16*e+8*low(s+3,t)+4*f+2*low(s+4,u)+g)+10*((r.at(-1)+n)%10)+(t.at(-1)+f)%10;
 const byPhase=new Map(),levels=[],novel=new Set(local.novel_over_five),used=new Map();
 const base={phase:61,masks:stage.get(61).states.map(()=>0),choices:stage.get(61).states.map(()=>Array(16).fill(null))};
 for(let i=0;i<base.masks.length;i++)for(let k=0;k<8;k++)if(old.get(61).masks[i]&(1<<k)){
  const c=k>>2,n=(k>>1)&1,e=k&1,a=edge(61,i,c),b=a&&edge(62,a.target,n),ce=b&&edge(63,b.target,e);if(!ce)continue;
  for(let f=0;f<2;f++){const de=edge(64,ce.target,f);if(!de)continue;for(let g=0;g<2;g++){
   if(!(old.get(63).masks[b.target]&(1<<(4*e+2*f+g))))continue;
   const code=code5(61,stage.get(61).states[i],stage.get(62).states[a.target],stage.get(63).states[b.target],stage.get(64).states[ce.target],stage.get(65).states[de.target],c,n,e,f,g);
   if(fiveOutdegree[code]===0)continue;
   const tag=2*k+f;base.masks[i]|=1<<tag;if(base.choices[i][tag]===null)base.choices[i][tag]=[g,a.index,b.index,ce.index,de.index,code];
  }}
 }
 levels.unshift(base);byPhase.set(61,base);
 for(let s=59;s>=23;s-=2){
  const Q=stage.get(s),R=stage.get(s+1),S=stage.get(s+2),T=stage.get(s+3),U=stage.get(s+4),next=byPhase.get(s+2);
  const masks=Q.states.map(()=>0),choices=Q.states.map(()=>Array(16).fill(null));let rejected=0,newRejected=0;
  for(let i=0;i<Q.states.length;i++)for(let k=0;k<8;k++)if(old.get(s).masks[i]&(1<<k)){
   const c=k>>2,n=(k>>1)&1,e=k&1,a=edge(s,i,c),b=a&&edge(s+1,a.target,n),ce=b&&edge(s+2,b.target,e);if(!ce)continue;
   const q=Q.states[i],r=R.states[a.target],z=S.states[b.target],t=T.states[ce.target];
   for(let f=0;f<2;f++){const de=edge(s+3,ce.target,f);if(!de)continue;const u=U.states[de.target];
    for(let g=0;g<2;g++){const ee=edge(s+4,de.target,g);if(!ee)continue;
     const oldCode=code5(s,q,r,z,t,u,c,n,e,f,g);
     for(let h=0;h<2;h++){const nextTag=8*e+4*f+2*g+h;if(!(next.masks[b.target]&(1<<nextTag)))continue;
      const code=200*Math.floor(oldCode/100)+100*h+oldCode%100;
      if(!local.outdegree[code]){rejected++;if(novel.has(code)){newRejected++;if(!used.has(code))used.set(code,{phase:s,row:i,c,n,e,f,g,h});}continue;}
      const tag=2*k+f;masks[i]|=1<<tag;if(choices[i][tag]===null)choices[i][tag]=[g,h,a.index,b.index,ce.index,de.index,ee.index,code];
     }
    }
   }
  }
  const level={phase:s,masks,choices,rejected,new_rejected:newRejected};levels.unshift(level);byPhase.set(s,level);
 }
 const pairProjection=m=>{let p=0;for(let k=0;k<16;k++)if(m&(1<<k))p|=1<<(k>>2);return p;};
 const tripleProjection=m=>{let p=0;for(let k=0;k<16;k++)if(m&(1<<k))p|=1<<(k>>1);return p;};
 for(const l of levels)l.masks.forEach((m,i)=>ok((tripleProjection(m)&old.get(l.phase).masks[i])===tripleProjection(m),"old triple monotone"));
 const start=stage.get(22),next=byPhase.get(23),masks=start.states.map(()=>0),choices=start.states.map(()=>[null,null]);
 for(let i=0;i<start.states.length;i++)for(let c=0;c<2;c++){
  if(!(five.initial.masks[i]&(1<<c)))continue;const a=edge(22,i,c);if(!a)continue;
  for(let k=0;k<16;k++)if(next.masks[a.target]&(1<<k)){const n=k>>3;if(start.states[i].at(-1)===9&&low(22,start.states[i])!==c&&n===c)continue;masks[i]|=1<<c;if(choices[i][c]===null)choices[i][c]=[a.index,k];}
 }
 const key=p=>[p.V,p.K,p.x,p.y].join(","),live=parameters.filter((_,i)=>masks[i]),keys=new Set(live.map(key)),incoming=five.incoming_surviving_parameters.filter(p=>keys.has(key(p)));
 return{schema:"P196.six-row-saved-temporal-join.v1",status:"COMPUTATIONAL_ONLY_NOT_LEAN_VERIFIED",initial:{phase:22,masks,choices},odd_levels:levels,pair_masks23:next.masks.map(pairProjection),surviving_parameters:live,incoming_surviving_parameters:incoming,excluded_previous_roots:five.surviving_parameters.filter(p=>!keys.has(key(p))),excluded_previous_incoming:five.incoming_surviving_parameters.filter(p=>!keys.has(key(p))),novel_codes_used:[...used.keys()].sort((a,b)=>a-b),first_rejected_contexts:[...used.values()],new_low_carry_records:newLow,counts:{roots:live.length,incoming:incoming.length,triples:new Set(incoming.map(p=>[p.V,p.K,p.x].join(","))).size,novel_codes_used:used.size,six_rejections:levels.reduce((a,l)=>a+(l.rejected||0),0),novel_six_rejections:levels.reduce((a,l)=>a+(l.new_rejected||0),0)},scope:"Four actual carry bits joined on saved22..65 DAG; six-cell table at odd sources23..59; exact saved five-cell/three-carry terminal projection at61. Earlier saved five masks remain necessary filters. No old transition or selector replay.",model_calls:0,old_selector_replays:0,Lean_invocations:0};
}

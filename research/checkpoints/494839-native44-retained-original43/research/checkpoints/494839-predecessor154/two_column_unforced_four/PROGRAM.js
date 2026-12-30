function unforcedFourSecondColumn(flat,leftRows,base,delta,prior) {
 const assert=(p,m)=>{if(!p)throw Error(m);},stages=new Map(flat.filter(s=>s.phase>=22&&s.phase<=53).map(s=>[s.phase,s])),edges=new Map();
 for(let t=22;t<53;t++)edges.set(t,new Map(stages.get(t+1).edges.map(([i,c,j])=>[2*i+c,j])));
 const one=new Map(base.levels.map(l=>[l.phase,{v:l.visited.slice(),l:l.live.slice()}]));
 for(const l of delta.memo_extension){const m=one.get(l.phase);for(let i=0;i<m.v.length;i++){m.v[i]|=l.visited_added[i];m.l[i]|=l.live_added[i];}}
 const old=new Map(prior.levels.map(l=>[l.phase,new Map(l.entries.map(([i,x,v,p,w])=>[i*19+x,{v,l:p,w}]))]));
 const memo=new Map(prior.levels.map(l=>[l.phase,new Map(l.entries.map(([i,x,v,p,w])=>[i*19+x,{v,l:p,w}]))]));
 const norm=(p,c)=>{for(const x of p)c=Math.floor((x+c)/10);return c;},lowCache=new Map();
 const low=(t,i)=>{const k=t+"/"+i;if(lowCache.has(k))return lowCache.get(k);const row=leftRows[t%8],p=stages.get(t).states[i],c=norm(p,norm(row.slice(0,Math.floor((t+3)/4)%20),norm(row.concat(row),0)));lowCache.set(k,c);return c;};
 const counts={prior_two_column_states:prior.counts.completed_future_states,prior_one_column_states:base.counts.visited_states+delta.counts.added_future_states,old_dead_reuses:0,old_two_column_lookups:0,new_states:0,transitions:0,missing_edges:0,new_terminals:0};
 const future=(t,i,x,y)=>{
  const o=one.get(t);if((o.v[i]&(1<<x))&&!(o.l[i]&(1<<x))){counts.old_dead_reuses++;return false;}
  const m=memo.get(t),k=i*19+x,bit=1<<y,found=m.get(k);if(found&&(found.v&bit)){counts.old_two_column_lookups++;return !!(found.l&bit);}
  counts.new_states++;let live=false,choice=0;
  if(t===53){live=true;counts.new_terminals++;}
  else {const p=stages.get(t).states[i],L=low(t,i);
   for(let eta=0;eta<2;eta++){counts.transitions++;const h1=Math.floor((y+eta)/10),c=Math.floor((x+h1)/10),L1=Math.floor((x+L)/10),j=edges.get(t).get(2*i+c);if(j===undefined){counts.missing_edges++;continue;}
    const xp=(x+L)%10+(t%2===1?(x+h1)%10:(p[p.length-1]+c)%10),yp=(y+L1)%10+(t%2===1?(y+eta)%10:(x+h1)%10);
    if(future(t+1,j,xp,yp)){live=true;choice=eta;break;}
   }
  }
  const r=m.get(k)||{v:0,l:0,w:0};r.v|=bit;if(live){r.l|=bit;if(choice)r.w|=bit;}m.set(k,r);return live;
 };
 const roots=[];
 for(const p of prior.new_excluded_parameters){
  const a=base.roots.find(r=>r.parameter.join(",")===[p.V,p.K,p.x,p.y].join(","));assert(a,"same saved root");
  const live_masks=[];for(let x=0;x<19;x++){let mask=0;for(let y=0;y<19;y++)if(future(22,a.old_index,x,y))mask|=1<<y;live_masks.push(mask);}
  roots.push({parameter:[p.V,p.K,p.x,p.y],old_index:a.old_index,seed:p.row,live_masks});
 }
 const pop=m=>{let n=0;for(;m;m&=m-1)n++;return n;};let added=0,live=0;
 const extension=Array.from(memo,([phase,m])=>({phase,entries:Array.from(m,([k,r])=>{const b=old.get(phase).get(k)||{v:0,l:0,w:0};assert((r.v&b.v)===b.v&&(r.l&b.v)===b.l,"old classifications unchanged");const v=r.v&~b.v;if(!v)return null;const l=r.l&v;added+=pop(v);live+=pop(l);return[Math.floor(k/19),k%19,v,l,r.w&v];}).filter(Boolean)}));
 assert(added===counts.new_states,"exact delta");
 return{schema:"P196.four-excluded-roots-unforced-two-column-relaxation.v1",status:"COMPUTATIONAL_ONLY_NOT_LEAN_VERIFIED",roots,memo_extension:extension,counts:{...counts,added_live:live,added_dead:added-live},qualification:"Only the four newly excluded tuples are examined, now without any incoming or c22/c23/c24 restriction. All one-column and all37607 prior two-column classifications are reused. Only previously unqueried states are evaluated. This separates intrinsic future obstructions from context-dependent ones. Width14 and actual covers remain proof obligations.",previous_model_replays:0,Lean_invocations:0};
}

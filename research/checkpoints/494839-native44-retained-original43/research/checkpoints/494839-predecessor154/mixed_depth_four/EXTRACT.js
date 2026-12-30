function extractMixedDepthClosure(flat,leftRows,base,delta,two,extra,mid,last){
 const stages=new Map(flat.filter(s=>s.phase>=22&&s.phase<=53).map(s=>[s.phase,s])),out=new Map();
 for(let t=22;t<53;t++)out.set(t,new Map(stages.get(t+1).edges.map(([i,c,j])=>[2*i+c,j])));
 const one=new Map(base.levels.map(l=>[l.phase,{v:l.visited.slice(),l:l.live.slice(),old:l.prior_dead.slice()}]));
 for(const l of delta.memo_extension){const a=one.get(l.phase);for(let i=0;i<a.v.length;i++){a.v[i]|=l.visited_added[i];a.l[i]|=l.live_added[i];}}
 const prior=new Map(Array.from(stages.keys(),s=>[s,new Set()]));
 for(const pack of[mid,last])for(const l of pack.levels)for(const n of l.nodes)prior.get(l.phase).add(n.old_index*19+n.extra);
 const tm=new Map(two.levels.map(l=>[l.phase,new Map(l.entries.map(([i,x,v,p])=>[i*19+x,{v,l:p}]))]));
 for(const l of extra.memo_extension)for(const[i,x,v,p]of l.entries){const m=tm.get(l.phase),r=m.get(i*19+x)||{v:0,l:0};r.v|=v;r.l|=p;m.set(i*19+x,r);}
 const norm=(p,c)=>{for(const x of p)c=Math.floor((x+c)/10);return c;},lc=new Map();
 const low=(t,i)=>{const k=t+"/"+i;if(lc.has(k))return lc.get(k);const r=leftRows[t%8],v=norm(stages.get(t).states[i],norm(r.slice(0,Math.floor((t+3)/4)%20),norm(r.concat(r),0)));lc.set(k,v);return v;};
 const A=new Map(),B=new Map();for(let t=22;t<=53;t++){A.set(t,{phase:t,nodes:[],edges:[],map:new Map()});B.set(t,{phase:t,nodes:[],edges:[],map:new Map()});}
 const counts={one_new_states:0,two_new_states:0,one_new_links:0,two_new_links:0,links_to_prior:0,links_from_two_to_one:0,missing_one_edges:0,missing_two_edges:0,carry_values_reconstructed:0};
 const dead=(t,i,x)=>{const o=one.get(t),bit=1<<x;return!!((o.v[i]&bit)&&!(o.l[i]&bit));};
 const addOne=(t,i,x)=>{
  if(!dead(t,i,x))throw Error("one not saved dead");
  if((one.get(t).old[i]&(1<<x))||prior.get(t).has(i*19+x)){counts.links_to_prior++;return{kind:"prior_one",phase:t,old_index:i,extra:x};}
  const a=A.get(t),k=i*19+x;if(a.map.has(k))return{kind:"new_one",phase:t,target:a.map.get(k)};
  if(t===53)throw Error("dead terminal");const index=a.nodes.length;a.map.set(k,index);a.nodes.push({old_index:i,extra:x,row:stages.get(t).states[i].concat(x)});counts.one_new_states++;
  const p=stages.get(t).states[i],L=low(t,i);
  for(let eta=0;eta<2;eta++){counts.carry_values_reconstructed++;const c=Math.floor((x+eta)/10),j=out.get(t).get(2*i+c);if(j===undefined){counts.missing_one_edges++;continue;}
   const xp=(x+L)%10+(t%2===1?(x+eta)%10:(p[p.length-1]+c)%10),target=addOne(t+1,j,xp);a.edges.push({source:index,eta,old_carry:c,...target});counts.one_new_links++;
  }return{kind:"new_one",phase:t,target:index};
 };
 const addTwo=(t,i,x,y)=>{
  if(dead(t,i,x)){counts.links_from_two_to_one++;return addOne(t,i,x);}
  const m=tm.get(t).get(i*19+x),bit=1<<y;if(!m||!(m.v&bit)||(m.l&bit))throw Error("two not saved dead");
  const b=B.get(t),k=(i*19+x)*19+y;if(b.map.has(k))return{kind:"new_two",phase:t,target:b.map.get(k)};
  if(t===53)throw Error("dead terminal");const index=b.nodes.length;b.map.set(k,index);b.nodes.push({old_index:i,first_extra:x,second_extra:y,row:stages.get(t).states[i].concat(x,y)});counts.two_new_states++;
  const p=stages.get(t).states[i],L=low(t,i),L1=Math.floor((x+L)/10);
  for(let eta=0;eta<2;eta++){counts.carry_values_reconstructed++;const h1=Math.floor((y+eta)/10),c=Math.floor((x+h1)/10),j=out.get(t).get(2*i+c);if(j===undefined){counts.missing_two_edges++;continue;}
   const xp=(x+L)%10+(t%2===1?(x+h1)%10:(p[p.length-1]+c)%10),yp=(y+L1)%10+(t%2===1?(y+eta)%10:(x+h1)%10);
   const target=addTwo(t+1,j,xp,yp);b.edges.push({source:index,eta,inner_carry:h1,old_carry:c,...target});counts.two_new_links++;
  }return{kind:"new_two",phase:t,target:index};
 };
 const seeds=extra.roots.map(r=>{const initial=[];for(let x=0;x<19;x++)for(let y=0;y<19;y++)initial.push({first_extra:x,second_extra:y,...addTwo(22,r.old_index,x,y)});return{parameter:r.parameter,row:r.seed,old_index:r.old_index,initial};});
 const clean=m=>Array.from(m.values(),({phase,nodes,edges})=>({phase,nodes,edges}));
 const a=clean(A),b=clean(B),lastNonempty=Math.max(44,...a.concat(b).filter(l=>l.nodes.length).map(l=>l.phase));
 return{schema:"P196.four-root-mixed-depth-closed-certificate.v1",status:"EXTRACTED_SAVED_NEGATIVES_ONLY_LEAN_PENDING",seeds,one_levels:a.filter(l=>l.phase<=lastNonempty+1),two_levels:b.filter(l=>l.phase<=lastNonempty+1),counts,first_combined_empty_phase:lastNonempty+1,reused_prior_one_states:26048,qualification:"All four roots and all361 two-column extensions are covered. One-column dead projections stop in the existing8898+15848+1302 closed forest or in a new one-column layer. Otherwise a new two-column layer is followed. This extracts links from saved negative decisions only; it does not run another feasibility search.",new_feasibility_queries:0,Lean_invocations:0};
}

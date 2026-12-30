function extractTenOneFiveEighteenClosure(flat,leftRows,dp,fiveClosure) {
 const assert=(p,m)=>{if(!p)throw Error(m);},stages=new Map(flat.map(s=>[s.phase,s])),memo=new Map(dp.levels.map(s=>[s.phase,s])),out=new Map(),priorTwo=new Map();
 for(const s of flat.filter(s=>s.phase>22&&s.phase<=53)){const m=new Map();s.edges.forEach((e,j)=>m.set(2*e[0]+e[1],{target:e[2],old_edge:j}));out.set(s.phase-1,m);}
 for(const s of dp.levels)priorTwo.set(s.phase,Array(s.visited.length).fill(0));
 const dead=(t,i,q)=>!!(memo.get(t).visited[i]&(1<<q))&&!(memo.get(t).live[i]&(1<<q));
 const kind=(t,i,q)=>(memo.get(t).prior_dead[i]&(1<<q))?1:(priorTwo.get(t)[i]&(1<<q))?2:0;
 let secondStates=0;
 for(const l of fiveClosure.levels)for(const n of l.nodes){assert(dead(l.phase,n.old_index,n.extra)&&kind(l.phase,n.old_index,n.extra)===0,"disjoint saved second closure");assert(stages.get(l.phase).states[n.old_index].concat([n.extra]).join(",")===n.row.join(","),"second full row");priorTwo.get(l.phase)[n.old_index]|=1<<n.extra;secondStates++;}
 assert(secondStates===15848,"entire second closure");
 const root=dp.roots.find(r=>r.parameter.join(",")==="10,1,5,18");assert(root&&root.live_extra_mask===(1<<18),"exact sole surviving extra");
 const seed=stages.get(22).states[root.old_index];
 let cur=Array.from({length:18},(_,q)=>({old_index:root.old_index,extra:q,row:seed.concat([q])}));
 const levels=[{phase:22,nodes:cur,edges:[]}],rejected=[],oldTargets=new Map();let firstEmpty=null,attempts=0,newLinks=0,prior1Links=0,prior2Links=0;
 const norm=(p,c)=>{for(const x of p)c=Math.floor((x+c)/10);return c;};
 const low=(t,p)=>{const r=leftRows[t%8];return norm(p,norm(r.slice(0,Math.floor((t+3)/4)%20),norm(r.concat(r),0)));};
 for(let t=22;t<53;t++){
  const next=[],keys=new Map(),edges=[],s=stages.get(t),ns=stages.get(t+1);
  for(let i=0;i<cur.length;i++){
   const n=cur[i],p=s.states[n.old_index],L=low(t,p);assert(dead(t,n.old_index,n.extra)&&kind(t,n.old_index,n.extra)===0,"new source is saved dead");
   for(let eta=0;eta<2;eta++){
    attempts++;const c=Math.floor((n.extra+eta)/10),e=out.get(t).get(2*n.old_index+c);
    if(!e){rejected.push({phase:t,source:i,eta,old_carry:c});continue;}
    const q=(n.extra+L)%10+(t%2===1?(n.extra+eta)%10:(p.at(-1)+c)%10);
    assert(dead(t+1,e.target,q),"target already saved dead");
    const common={source:i,eta,old_edge:e.old_edge,old_carry:c,target_old_index:e.target,target_extra:q},k=kind(t+1,e.target,q);
    if(k){const key=(t+1)+"/"+e.target+"/"+q;oldTargets.set(key,{phase:t+1,old_index:e.target,extra:q,prior_kind:k,row:ns.states[e.target].concat([q])});edges.push({...common,target_kind:"prior"+k});if(k===1)prior1Links++;else prior2Links++;continue;}
    const key=e.target+"/"+q;let j=keys.get(key);
    if(j===undefined){j=next.length;keys.set(key,j);next.push({old_index:e.target,extra:q,row:ns.states[e.target].concat([q])});}
    edges.push({...common,target_kind:"new",target:j});newLinks++;
   }
  }
  levels.push({phase:t+1,nodes:next,edges});cur=next;
  if(!cur.length){firstEmpty=t+1;break;}
 }
 assert(firstEmpty!==null,"closure by53");
 const priorTargets=Array.from(oldTargets.values());
 return{schema:"P196.ten-one-five-eighteen-restricted-extra-closure.v1",status:"CERTIFICATE_DATA_ONLY_NOT_LEAN_VERIFIED",parameter:[10,1,5,18],seed,excluded_extra_values:Array.from({length:18},(_,i)=>i),sole_uncoupled_live_extra:18,levels,rejected,prior_targets:priorTargets,first_empty_new_phase:firstEmpty,last_needed_phase:Math.max(45,firstEmpty),counts:{initial_extensions:18,new_states:levels.reduce((n,l)=>n+l.nodes.length,0),new_links:newLinks,prior1_links:prior1Links,prior2_links:prior2Links,distinct_prior1_targets:priorTargets.filter(t=>t.prior_kind===1).length,distinct_prior2_targets:priorTargets.filter(t=>t.prior_kind===2).length,carry_values_reconstructed:attempts,absent_saved_edges:rejected.length,prior1_states_reused:8898,prior2_states_reused:secondStates},qualification:"Dependency extraction for the18 already-dead phase22 extras0..17. Existing8898 and15848 closed sets are reused without replaying their searches or transition proofs. Link values are reconstructed only to emit a finite certificate; no new future feasibility query or actual guard evaluation occurs. The excluded surviving extra18 requires the separate actual incoming theorem.",new_feasibility_queries:0,Lean_invocations:0};
}

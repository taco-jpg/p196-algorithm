function extractFiveNegativeColumnClosure(flat,leftRows,dp,priorDead) {
 const assert=(p,m)=>{if(!p)throw Error(m);},stages=new Map(flat.map(s=>[s.phase,s])),masks=new Map(dp.levels.map(s=>[s.phase,s]));
 const out=new Map();
 for(const s of flat.filter(s=>s.phase>22&&s.phase<=53)){const m=new Map();s.edges.forEach((e,j)=>m.set(2*e[0]+e[1],{target:e[2],old_edge:j}));out.set(s.phase-1,m);}
 const norm=(p,c)=>{for(const x of p)c=Math.floor((x+c)/10);return c;};
 const low=(t,p)=>{const r=leftRows[t%8];return norm(p,norm(r.slice(0,Math.floor((t+3)/4)%20),norm(r.concat(r),0)));};
 const isDead=(t,i,q)=>{const m=masks.get(t),bit=1<<q;return !!(m.visited[i]&bit)&&!(m.live[i]&bit);};
 const isPrior=(t,i,q)=>!!(masks.get(t).prior_dead[i]&(1<<q));
 const seeds=dp.roots.filter(r=>r.live_extra_mask===0).map(r=>({...r,row:stages.get(22).states[r.old_index]}));
 assert(seeds.length===5,"five selected negatives");
 let cur=[],startKeys=new Set();
 for(const r of seeds)for(let q=0;q<19;q++){const key=r.old_index+"/"+q;assert(isDead(22,r.old_index,q)&&!isPrior(22,r.old_index,q),"new negative seed");if(!startKeys.has(key)){startKeys.add(key);cur.push({old_index:r.old_index,extra:q,row:r.row.concat([q])});}}
 const levels=[{phase:22,nodes:cur,edges:[]}],rejected=[],priorTargets=new Map();
 let firstEmpty=null,attempts=0,links=0,oldLinks=0;
 for(let t=22;t<53;t++){
  const next=[],keys=new Map(),edges=[],s=stages.get(t),ns=stages.get(t+1);
  for(let i=0;i<cur.length;i++){
   const n=cur[i],p=s.states[n.old_index],L=low(t,p);
   assert(isDead(t,n.old_index,n.extra)&&!isPrior(t,n.old_index,n.extra),"new source classification");
   for(let eta=0;eta<2;eta++){
    attempts++;const c=Math.floor((n.extra+eta)/10),e=out.get(t).get(2*n.old_index+c);
    if(!e){rejected.push({phase:t,source:i,eta,old_carry:c});continue;}
    const q=(n.extra+L)%10+(t%2===1?(n.extra+eta)%10:(p.at(-1)+c)%10);
    assert(isDead(t+1,e.target,q),"every reconstructed target is saved dead");
    assert(ns.states[e.target].length+1===n.row.length-(t%4===0?1:0),"depth");
    const common={source:i,eta,old_edge:e.old_edge,old_carry:c,target_old_index:e.target,target_extra:q};
    if(isPrior(t+1,e.target,q)){const k=(t+1)+"/"+e.target+"/"+q;priorTargets.set(k,{phase:t+1,old_index:e.target,extra:q,row:ns.states[e.target].concat([q])});edges.push({...common,target_kind:"prior"});oldLinks++;continue;}
    const key=e.target+"/"+q;let j=keys.get(key);
    if(j===undefined){j=next.length;keys.set(key,j);next.push({old_index:e.target,extra:q,row:ns.states[e.target].concat([q])});}
    edges.push({...common,target_kind:"new",target:j});links++;
   }
  }
  levels.push({phase:t+1,nodes:next,edges});cur=next;
  if(cur.length===0){firstEmpty=t+1;break;}
 }
 assert(firstEmpty!==null,"five negative closures must empty by53");
 return{schema:"P196.five-new-root-negative-column-certificate-extraction.v1",status:"CERTIFICATE_DATA_ONLY_NOT_LEAN_VERIFIED",seeds,levels,rejected,prior_targets:Array.from(priorTargets.values()),first_empty_new_phase:firstEmpty,last_needed_phase:Math.max(firstEmpty,priorDead.first_empty_phase),counts:{seeds:seeds.length,initial_extensions:levels[0].nodes.length,new_states:levels.reduce((n,l)=>n+l.nodes.length,0),new_links:links,links_to_prior:oldLinks,distinct_prior_targets:priorTargets.size,carry_values_reconstructed:attempts,absent_saved_edges:rejected.length},qualification:"Extracts only the dependency closure of the five saved negative roots. It reconstructs link values from the pinned formula, checks their already-computed dead masks, and stops at existing prior dead states. It performs no new feasibility search, guard predicate evaluation, old census, or Lean invocation. New finite certificates must validate every actual partialEdgeB/guard successor; the prior transition proofs are reused.",new_feasibility_queries:0,prior_closed_lift_replays:0,Lean_invocations:0};
}

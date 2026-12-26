function liftOneSavedColumn(flat,leftRows,seed,lastPhase) {
 const assert=(p,m)=>{if(!p)throw Error(m);},stages=new Map(flat.map(s=>[s.phase,s])),out=new Map();
 for(const s of flat.slice(1)){const map=new Map();s.edges.forEach((e,j)=>{const key=e[0]+"/"+e[1];assert(!map.has(key),"old edge deterministic");map.set(key,{target:e[2],index:j});});out.set(s.phase-1,map);}
 const norm=(q,c)=>{for(const x of q)c=Math.floor((x+c)/10);return c;};
 const low=(t,p)=>{const r=leftRows[t%8],c=norm(r.slice(0,Math.floor((t+3)/4)%20),norm(r.concat(r),0));return norm(p,c);};
 const start=stages.get(22),oldIndex=start.states.findIndex(r=>r.join(",")===seed.join(","));assert(oldIndex>=0,"seed absent");
 let current=Array.from({length:19},(_,q)=>({old_index:oldIndex,extra:q,row:seed.concat([q])}));
 const levels=[{phase:22,nodes:current,edges:[]}],rejected=[];let attempts=0,firstEmpty=null;
 for(let t=22;t<lastPhase;t++){
  const old=stages.get(t),nextOld=stages.get(t+1),next=[],keys=new Map(),edges=[];
  for(let i=0;i<current.length;i++){
   const state=current[i],p=old.states[state.old_index],q=state.extra,L=low(t,p);
   assert(L===0||L===1,"left carry bit");assert(state.row.join(",")===p.concat([q]).join(","),"projection");
   for(let eta=0;eta<2;eta++){
    attempts++;const c=Math.floor((q+eta)/10),e=out.get(t).get(state.old_index+"/"+c);
    if(!e){rejected.push({phase:t,source:i,eta,old_carry:c,reason:"saved_prefix_edge_absent"});continue;}
    const qnext=(q+L)%10+(t%2===1?(q+eta)%10:(p.at(-1)+c)%10);
    assert(qnext>=0&&qnext<=18,"next coefficient range");
    const row=nextOld.states[e.target].concat([qnext]),key=e.target+"/"+qnext;
    assert(row.length===state.row.length-(t%4===0?1:0),"aligned lengths");
    let j=keys.get(key);if(j===undefined){j=next.length;keys.set(key,j);next.push({old_index:e.target,extra:qnext,row});}
    edges.push({source:i,eta,target:j,old_edge:e.index,old_carry:c});
   }
  }
  levels.push({phase:t+1,nodes:next,edges});current=next;
  if(next.length===0){firstEmpty=t+1;break;}
 }
 return{schema:"P196.single-next-column-saved-DAG-lift.v1",status:"COMPUTATIONAL_ONLY_NOT_LEAN_VERIFIED",seed,source_phase:22,last_requested_phase:lastPhase,first_empty_phase:firstEmpty,levels,rejected,counts:{seed_extensions:19,attempts,states:levels.reduce((a,l)=>a+l.nodes.length,0),edges:levels.reduce((a,l)=>a+l.edges.length,0),remaining:current.length},qualification:"The full next coefficient persists across actual prefix advances. Saved edge absence is only computational evidence until finite partial-edge certificates with the exact inherited guards compile. No previously computed census, selector, temporal join, or expanded-column lift is replayed.",Lean_invocations:0};
}

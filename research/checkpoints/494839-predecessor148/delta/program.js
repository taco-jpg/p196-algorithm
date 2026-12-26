function selectMissingFifthBranch(prior,zeroCodes,oldLow,leftRows){
 const bad=new Set(zeroCodes),stage=new Map(prior.source_stages.map(s=>[s.phase,s])),out=new Map(),known=new Map(prior.levels.map(l=>[l.phase,new Set(l.nodes.map(n=>n.join(",")))]));known.set(51,new Set());
 const lowMap=new Map(oldLow.map(r=>[r.phase+"|"+r.row.join(","),r.low_exit])),newLow=[],norm=(q,c)=>{for(const x of q)c=Math.floor((x+c)/10);return c;};
 const inlet=t=>{const r=leftRows[t%8];return norm(r.slice(0,Math.floor((t+3)/4)%20),norm(r.concat(r),0));};
 const low=(t,q)=>{const k=t+"|"+q.join(",");if(!lowMap.has(k)){const l=norm(q,inlet(t));lowMap.set(k,l);newLow.push({phase:t,row:q,left_low:inlet(t),low_exit:l});}return lowMap.get(k);};
 for(const s of prior.source_stages.slice(1))out.set(s.phase-1,new Map(s.edges.map((e,i)=>[e[0]+"/"+e[1],{target:e[2],index:i}])));
 const edge=(s,i,c)=>out.get(s).get(i+"/"+c),seeds=[[276,1,0,0],[276,1,0,1]];
 if(JSON.stringify(stage.get(23).states[276])!==JSON.stringify([16,11,8,10,11,13,5,17,13,8,5,9]))throw Error("seed row");for(const n of seeds)if(known.get(23).has(n.join(",")))throw Error("not disjoint");
 let current=seeds;const levels=[],badUsed=new Set(),merges=[];
 for(let s=23;s<=49&&current.length;s+=2){
  const next=new Map(),links=[],closed=[],counts={edge:0,clock:0,three:0,five:0,merged:0};
  for(let ni=0;ni<current.length;ni++){
   const [i,c,n,e]=current[ni],q=stage.get(s).states[i],a=edge(s,i,c);if(!a){counts.edge++;continue;}const r=stage.get(s+1).states[a.target],b=edge(s+1,a.target,n);if(!b){counts.edge++;continue;}const z=stage.get(s+2).states[b.target];
   if(r.at(-1)===9&&low(s+1,r)!==n&&e===n){counts.clock++;continue;}
   if(r.at(-1)===9&&low(s,q)!==c&&n===c&&low(s+1,r)===c&&e===c){counts.three++;continue;}
   const ce=edge(s+2,b.target,e);if(!ce){counts.edge++;continue;}const w=stage.get(s+3).states[ce.target];
   for(let f=0;f<2;f++){const de=edge(s+3,ce.target,f);if(!de){counts.edge++;continue;}const u=stage.get(s+4).states[de.target];
    for(let g=0;g<2;g++){
     const code=100*(512*low(s,q)+256*c+128*low(s+1,r)+64*n+32*low(s+2,z)+16*e+8*low(s+3,w)+4*f+2*low(s+4,u)+g)+10*((r.at(-1)+n)%10)+(w.at(-1)+f)%10;
     if(bad.has(code)){badUsed.add(code);closed.push([ni,f,g,code]);counts.five++;continue;}
     const node=[b.target,e,f,g],k=node.join(","),merge=known.get(s+2)?.has(k)===true;
     links.push([ni,f,g,node,a.index,b.index,ce.index,de.index,code,merge]);
     if(merge){counts.merged++;merges.push({from_phase:s,from:current[ni],to_phase:s+2,to:node});}else next.set(k,node);
    }
   }
  }
  levels.push({phase:s,nodes:current,links,closed,counts});current=[...next.values()];
 }
 return{schema:"P196.fifth-seed-disjoint-forward-delta.v1",status:"COMPUTATIONAL_ONLY_NOT_LEAN_VERIFIED",seed_phase:23,seeds,levels,merges,terminal_new_nodes:current,used_bad_codes:[...badUsed].sort((a,b)=>a-b),new_low_carry_records:newLow,counts:{seed_nodes:2,new_nodes:levels.reduce((n,l)=>n+l.nodes.length,0),links:levels.reduce((n,l)=>n+l.links.length,0),merged:merges.length,bad_codes:badUsed.size,unclosed_new_nodes:current.length},scope:"Only missing c23=1,c24=0,c25∈{0,1} seeds. Stop when joining an existing selected closed state; no previous root/selector is rerun. Existing finite closure remains source-only pending Lean verification.",model_calls:0,old_selector_replays:0,Lean_invocations:0};
}
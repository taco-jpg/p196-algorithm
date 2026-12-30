function assembleUnion(original,delta) {
 const assert=(v,m)=>{if(!v)throw Error(m);};
 const stages=new Map(original.source_stages.map(s=>[s.phase,s.states]));
 const cmp=(a,b)=>{for(let i=0;i<Math.min(a.length,b.length);i++)if(a[i]!==b[i])return a[i]-b[i];return a.length-b.length;};
 const old=new Map(original.levels.map(s=>[s.phase,s]));
 const add=new Map(delta.levels.map(s=>[s.phase,s]));
 const levels=[];
 let links=0;
 for(let phase=23;phase<=51;phase+=2){
  const nodes=[...(old.get(phase)?.nodes||[]),...(add.get(phase)?.nodes||[])];
  assert(new Set(nodes.map(n=>n.join(","))).size===nodes.length,"node overlap "+phase);
  const families=Array.from({length:8},()=>[]);
  for(const [i,c,d,e]of nodes){assert([c,d,e].every(x=>x===0||x===1),"carry bit");const row=stages.get(phase)[i];assert(Array.isArray(row),"row index");families[4*c+2*d+e].push(row);}
  families.forEach(xs=>{xs.sort(cmp);assert(new Set(xs.map(x=>x.join(","))).size===xs.length,"duplicate row");});
  nodes.sort(cmp);levels.push({phase,nodes,families,counts:families.map(x=>x.length)});
 }
 const byPhase=new Map(levels.map(x=>[x.phase,new Set(x.nodes.map(n=>n.join(",")))]));
 for(let phase=23;phase<51;phase+=2)for(const source of[old.get(phase),add.get(phase)])if(source)for(const link of source.links){assert(byPhase.get(phase+2).has(link[3].join(",")),"missing retained target");links++;}
 assert(levels.at(-1).nodes.length===0,"empty terminal");
 return {schema:"P196.five-row-complete-union.v1",status:"SAVED_DATA_UNION_NO_MODEL_REPLAY",levels,roots:original.roots.map((r,i)=>({V:r.V,K:r.K,x:r.x,y:r.y,row22:r.row22,carry23_or24_required:i===4})),counts:{nodes:levels.reduce((a,x)=>a+x.nodes.length,0),stored_link_bindings_checked:links,phases:levels.length},scope:{first_empty_state_phase:51,last_actual_lookahead_phase:53,established_Terminal53_guards:true,new_late53_65_masks:false},model_queries:0,selector_replays:0,Lean_invocations:0};
}
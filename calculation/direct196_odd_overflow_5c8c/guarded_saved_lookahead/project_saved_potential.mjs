// Saved-edge projection analysis only. No original transition enumeration.
function potentialQuotientWitness(knownPairs, seeds, centreStates, selectorName, minDepth=23){
 const growth=[1,1,0,0,0,0,1,0,1,0],feature=p=>{
  const f=p.map(([lo,hi,de],i)=>10*lo-hi+(growth[i]?de:0)),c=p.map(([lo,hi])=>lo+hi);
  const phi=j=>f.reduce((s,x,i)=>s+(i>=j?2**(9-i)*x:0),0),mass=j=>c.reduce((s,x,i)=>s+(i>=j?2**(9-i)*x:0),0);
  return selectorName==="phi"?[phi(0)]:selectorName==="fourPhi"?[0,3,5,7].map(phi):selectorName.startsWith("mod")?[((phi(0)%Number(selectorName.slice(3)))+Number(selectorName.slice(3)))%Number(selectorName.slice(3))]:[phi(0),mass(0)];
 };
 const key=s=>JSON.stringify(feature(typeof s==="string"?JSON.parse(s):s));
 const graph=new Map(),concreteFeatures=new Map();
 for(const [state,edges]of knownPairs){
  const a=key(state);concreteFeatures.set(state,a);
  if(!graph.has(a))graph.set(a,new Map());
  for(let ei=0;ei<edges.length;ei++){
   const e=edges[ei],b=key(e.to),bit=(e.coefficients[3]>=10?1:0)|(e.coefficients[5]>=10?2:0)|(e.coefficients[7]>=10?4:0);
   const tag=b+"|"+bit;
   if(!graph.get(a).has(tag))graph.get(a).set(tag,{to:b,bits:bit,concrete_source:state,concrete_target:e.to,edge_index:ei,coefficients:e.coefficients});
  }
 }
 const terminals=new Map();
 for(const c of centreStates){const k=key(c.ports);if(!terminals.has(k))terminals.set(k,[]);terminals.get(k).push(c);}
 const reports=[];
 for(const seed of seeds){
  const queue=[],seen=new Set();let found=null;
  const add=(q,mask,depth,parent,edge,si)=>{const tag=q+"|"+mask+"|"+Math.min(depth,minDepth);if(seen.has(tag))return;seen.add(tag);queue.push({q,mask,depth,parent,edge,seed_index:si});};
  seed.states.forEach((s,i)=>add(key(s.state),s.mask,seed.depth,null,null,i));
  for(let h=0;h<queue.length;h++){
   const s=queue[h];
   if(s.depth>=minDepth && s.mask===7 && terminals.has(s.q)){found={node:h,terminal:terminals.get(s.q)[0]};break;}
   for(const e of graph.get(s.q)?.values()||[])add(e.to,s.mask|e.bits,s.depth+1,h,e,s.seed_index);
  }
  let witness=null;
  if(found){
   const path=[];for(let at=found.node;queue[at].parent!==null;at=queue[at].parent)path.push(queue[at]);path.reverse();
   const final=queue[found.node],initial=seed.states[final.seed_index];
   const switches=[];
   let current=initial.state;
   path.forEach((p,i)=>{if(current!==p.edge.concrete_source)switches.push({at:i,from:current,to:p.edge.concrete_source,equal_abstract:key(current)});current=p.edge.concrete_target;});
   if(current!==JSON.stringify(found.terminal.ports))switches.push({at:path.length,from:current,to:JSON.stringify(found.terminal.ports),equal_abstract:key(current)});
   witness={m:seed.m,b:seed.b,seed_depth:seed.depth,final_depth:final.depth,R_width:2*final.depth+1,
     seed:initial,steps:path,terminal:found.terminal,switches};
  }
  reports.push({m:seed.m,b:seed.b,states_visited:queue.length,found:!!found,witness});
 }
 return{status:"QUOTIENT_RESEARCH_NOT_AN_ORDINARY_COUNTEREXAMPLE",selector:selectorName,minDepth,source_classes:graph.size,
   projected_edges:[...graph.values()].reduce((a,m)=>a+m.size,0),reports};
}

export { potentialQuotientWitness };

function boundedClosureWitness(data,candidate,knownKeys,options){
 const N=candidate.states,K=11,edges=Array.from({length:data.states.length},()=>[]),terms=Array.from({length:data.states.length},()=>[]);
 data.edges.forEach((e,i)=>edges[e.source].push(i));data.terminalRows.forEach((t,i)=>terms[t.source].push(i));
 const known=new Set(knownKeys),seen=new Set(),queue=[],parent=[],parentEdge=[];let traversed=0,terminals=0,knownViolations=0;
 function add(t,a,b,p,e){const k=(t*N+a)*N+b;if(seen.has(k))return true;if(queue.length>=options.maxStates)return false;seen.add(k);queue.push([t,a,b]);parent.push(p);parentEdge.push(e);return true;}
 function output(status,witness,complete){return{schema:"bounded-current-dfa-closure-witness-v1",status,states:N,options,complete_product_scan:complete,reached_product_states:queue.length,physical_edges_traversed:traversed,terminal_records_inspected:terminals,prior_physical_violations_seen:knownViolations,witness,old_candidate_replays:0,old_physics_replays:0,p196:"UNRESOLVED"};}
 if(!add(0,0,0,-1,-1)||!add(1,0,0,-1,-1))throw Error("Initial product bound");
 for(let i=0;i<queue.length;i++){const[t,a,b]=queue[i];
  for(const ti of terms[t]){terminals++;const x=data.terminalRows[ti],out=x.extra===null?b:candidate.transitions[b][x.extra],cs=x.center===null?0:x.center/2+1,os=x.outputCenter===null?0:x.outputCenter/2+1;
   if(!candidate.terminals[a][cs]||candidate.terminals[out][os])continue;
   const path=[];let j=i;while(parent[j]!==-1){path.push(data.edges[parentEdge[j]]);j=parent[j];}path.reverse();
   const input={pairs:path.map(e=>e.input),center:x.center},next={pairs:path.map(e=>e.output).concat(x.extra===null?[]:[x.extra]),center:x.outputCenter},key=JSON.stringify([input.pairs,input.center,next.pairs,next.center]);
   if(known.has(key)){knownViolations++;continue;}
   return output("NEW_PHYSICAL_CLOSURE_COUNTEREXAMPLE",{input,output:next,input_state:a,input_slot:cs,output_state:out,output_slot:os,product_index:i,terminal_index:ti,physical_path_edge_indices:path.map(e=>data.edges.indexOf(e))},false);
  }
  for(const ei of edges[t]){traversed++;const e=data.edges[ei];if(!add(e.target,candidate.transitions[a][e.input],candidate.transitions[b][e.output],i,ei))return output("BOUND_REACHED_WITHOUT_NEW_WITNESS",null,false);}
 }
 return output(knownViolations?"ONLY_PREVIOUSLY_RECORDED_PHYSICAL_VIOLATIONS":"NO_CLOSURE_VIOLATION_IN_COMPLETE_PRODUCT",null,true);
}
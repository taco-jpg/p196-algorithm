function extendFixedFifteenPumpOneRow(pump,lookup){
 const E=makeRawColumnChoices(),out=[];
 function scanWord(code,word,g,guard){let frontier=[{code,inputs:[],states:[code]}];const levels=[];let rejected=0;
  for(let i=0;i<word.length;i++){const next=new Map();for(const p of frontier)for(const[x,c]of E.choices(p.code,g,word[i])){
   const q={code:c,inputs:p.inputs.concat([x]),states:p.states.concat([c])};
   if(guard&&i===2&&lookup(q.inputs).rank!==0){rejected++;continue;}
   const key=c+(guard&&i<2?":"+q.inputs.join(","):"");if(!next.has(key))next.set(key,q);
  }frontier=[...next.values()];levels.push(frontier.length);}
  return{frontier,levels,rejected};
 }
 const prefix=pump.prefix.map(e=>e.inputs[14]),cycle=pump.cycle.map(e=>e.inputs[14]),suffix=pump.suffix.map(e=>e.inputs[14]);
 for(const g of[0,1]){const states=Array.from({length:g?40:4},(_,i)=>(g?68:64)+i),P=scanWord(g?9:0,prefix,g,true),cycles=[],terminals=[];
  for(const code of states){const transfer=scanWord(code,cycle,g,false);cycles.push({from:code,paths:transfer.frontier});
   const tail=scanWord(code,suffix,g,false),closures=[];for(const p of tail.frontier)for(let x=0;x<=18;x+=g?2:1){const middle=g?[x]:[x,x],image=transformShortCentre(p.code,g,middle);if(JSON.stringify(image)==="[14,14]")closures.push({...p,oldestCentre:middle});}
   terminals.push({from:code,paths:closures});
  }
  const graph=new Map(cycles.map(r=>[r.from,r.paths])),R=new Map(),queue=[];for(const p of P.frontier){R.set(p.code,{initial:p,prior:null,edge:null});queue.push(p.code);}
  for(let i=0;i<queue.length;i++)for(const edge of graph.get(queue[i]))if(!R.has(edge.code)){R.set(edge.code,{initial:null,prior:queue[i],edge});queue.push(edge.code);}
  const hit=terminals.filter(t=>R.has(t.from)&&t.paths.length),selfLoops=[];
  for(const code of queue){const loop=graph.get(code).find(x=>x.code===code);if(loop){let path=[],v=code;while(R.get(v).prior!==null){path.push(R.get(v).edge);v=R.get(v).prior;}const terminal=terminals.find(t=>t.from===code);if(terminal.paths.length)selfLoops.push({cycleState:code,macroPrefix:path.reverse(),initial:R.get(v).initial,loop,suffix:terminal.paths[0]});}}
  out.push({growth:g,prefix:P,cycleWord:cycle,cycles,terminals,reachableStates:queue,acceptingReachableStates:hit.map(x=>x.from),selfLoopFamilies:selfLoops,status:hit.length?"SURVIVES_FIXED_FAMILY":"NO_LIFT_FOR_ANY_CYCLE_COUNT",closureComplete:true});
 }
 return{schema:"fixed15-pump-one-older-v1",inputBaseM:51,inputCycleColumns:32,prefixColumns:prefix.length,suffixColumns:suffix.length,prefixWord:prefix,cycleWord:cycle,suffixWord:suffix,results:out,choiceStats:E.stats(),scope:"Fixed15-row word family only. No exhaustive16-row or196 conclusion. Computational; Lean pending."};
}

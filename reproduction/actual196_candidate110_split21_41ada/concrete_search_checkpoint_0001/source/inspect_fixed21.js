function inspectConcrete21(corpus, table, details=true){ const N=21,K=11;let evaluations=0;
 function evaluate(table,details=false){
  evaluations++;
  const states=new Uint8Array(corpus.nodes.length);for(let i=1;i<states.length;i++){const n=corpus.nodes[i];states[i]=table[states[n.parent]][n.symbol];}
  const forced=new Uint8Array(N*K),reasons=Array(N*K).fill(null);
  for(const w of corpus.positives){const id=states[w.node]*K+w.slot;forced[id]=1;reasons[id]=w;}
  let changed=true;while(changed){changed=false;for(const e of corpus.implications){const a=states[e.input.node]*K+e.input.slot,b=states[e.output.node]*K+e.output.slot;if(forced[a]&&!forced[b]){forced[b]=1;reasons[b]=e.output;changed=true;}}}
  const forbidden=new Uint8Array(N*K),badWords=details?Array(N*K).fill(null):null;
  function forbid(s,slot,pairs){const id=s*K+slot;forbidden[id]=1;if(details&&badWords[id]===null)badWords[id]={pairs,center:slot===0?null:2*(slot-1)};}
  for(let slot=2;slot<=5;slot++)forbid(0,slot,[]);
  function traverse(first,alphabet,slots){
   const seen=new Uint8Array(N),todo=[],paths=details?Array(N).fill(null):null;
   for(const q of first){const s=table[0][q];if(!seen[s]){seen[s]=1;todo.push(s);if(details)paths[s]=[q];}}
   for(let i=0;i<todo.length;i++){const s=todo[i];for(const slot of slots)forbid(s,slot,details?paths[s]:null);for(const q of alphabet){const t=table[s][q];if(!seen[t]){seen[t]=1;todo.push(t);if(details)paths[t]=paths[s].concat(q);}}}
  }
  traverse([1,2,3,4,5,6,7,8,9],[0,1,2,3,4,5,6,7,8,9],[0,1,2,3,4,5]);
  traverse([11],[0,11],[0,1]);
  let negativeViolations=0,unsafeSlots=0;const conflicts=[];
  for(const w of corpus.negatives){const id=states[w.node]*K+w.slot;if(forced[id]){negativeViolations++;if(details)conflicts.push({positive:reasons[id],negative:w,kind:"retained_or_new_negative",slot:id});}}
  for(let id=0;id<N*K;id++)if(forced[id]&&forbidden[id]){unsafeSlots++;if(details)conflicts.push({positive:reasons[id],negative:badWords[id],kind:"global_safety",slot:id});}
  return {score:negativeViolations+3*unsafeSlots,negativeViolations,unsafeSlots,conflicts,forced:Array.from(forced),states:details?Array.from(states):undefined};
 }
return evaluate(table,details);
}
function constructNextBadGuard(data,target,options){
 const M=target.states,T=data.states.length,states=T*M,slot=c=>c===null?0:c/2+1;
 const bySource=Array.from({length:T},()=>[]),termBySource=Array.from({length:T},()=>[]);
 data.edges.forEach(e=>bySource[e.source].push(e));data.terminalRows.forEach(r=>termBySource[r.source].push(r));
 const subsets=[],index=new Map(),transitions=[],terminal_masks=[];
 function add(values){const a=[...new Set(values)].sort((x,y)=>x-y),key=a.join(",");if(index.has(key))return index.get(key);if(subsets.length>=options.maximumSubsetStates)throw Error("Backward guard subset bound");const i=subsets.length;subsets.push(a);index.set(key,i);return i;}
 add([target.initial,M+target.initial]);
 for(let i=0;i<subsets.length;i++){
  const next=Array.from({length:19},()=>[]);let mask=0;
  for(const code of subsets[i]){const t=Math.floor(code/M),a=code%M;
   for(const e of bySource[t])next[e.input].push(e.target*M+target.transitions[a][e.output]);
   for(const r of termBySource[t]){const b=r.extra===null?a:target.transitions[a][r.extra];if(target.terminal_masks[b]&(1<<slot(r.outputCenter)))mask|=1<<slot(r.center);}
  }
  terminal_masks.push(mask);transitions.push(next.map(add));
 }
 function minimize(rows,masks){
  const ids0=new Map();let classes=masks.map(m=>{if(!ids0.has(m))ids0.set(m,ids0.size);return ids0.get(m);});const sizes=[ids0.size];
  for(let round=0;round<=rows.length;round++){const ids=new Map(),next=rows.map((row,i)=>{const key=masks[i]+":"+row.map(j=>classes[j]).join(",");if(!ids.has(key))ids.set(key,ids.size);return ids.get(key);});sizes.push(ids.size);const same=next.every((x,i)=>x===classes[i]);classes=next;if(same){const representatives=Array(ids.size).fill(-1);classes.forEach((c,i)=>{if(representatives[c]<0)representatives[c]=i;});return{states:ids.size,initial:classes[0],transitions:representatives.map(i=>rows[i].map(j=>classes[j])),terminal_masks:representatives.map(i=>masks[i]),classes,representatives,refinementSizes:sizes};}}
  throw Error("Backward guard refinement did not stabilize");
 }
 const preimage=minimize(transitions,terminal_masks);
 // Union the exact prior target language with its new one-step preimage.
 const unionPairs=[],unionIndex=new Map(),unionRows=[],unionMasks=[];
 function addPair(a,b){const key=a*preimage.states+b;if(unionIndex.has(key))return unionIndex.get(key);if(unionPairs.length>=options.maximumUnionStates)throw Error("Backward guard union bound");const i=unionPairs.length;unionIndex.set(key,i);unionPairs.push([a,b]);return i;}
 addPair(target.initial,preimage.initial);
 for(let i=0;i<unionPairs.length;i++){const[a,b]=unionPairs[i];unionMasks.push(target.terminal_masks[a]|preimage.terminal_masks[b]);unionRows.push(Array.from({length:19},(_,q)=>addPair(target.transitions[a][q],preimage.transitions[b][q])));}
 const union=minimize(unionRows,unionMasks);
 return{schema:"exact-next-backward-Bad-guard-v1",status:"V8_COMPUTATIONAL_UNCOMPILED",target_states:M,physical_states:T,determinized:{states:subsets.length,subsets,transitions,terminal_masks},preimage,union_input:{states:unionPairs.length,pairs:unionPairs,transitions:unionRows,terminal_masks:unionMasks},union,physical_successor_evaluations:0,old_product_replays:0,scope:"Exact regular preimage and union construction on retained source tables. Interpretation and soundness remain uncompiled; no original-196 conclusion."};
}

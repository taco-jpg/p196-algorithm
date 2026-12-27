function closeUniformBadResidualSkeleton(data, transitions, label){
 const N=transitions.length, K=11;
 const bySource=Array.from({length:data.states.length},()=>[]),termsBySource=Array.from({length:data.states.length},()=>[]);
 data.edges.forEach((e,i)=>bySource[e.source].push(i));data.terminalRows.forEach((r,i)=>termsBySource[r.source].push(i));
 const enc=(t,a,b)=>(t*N+a)*N+b, dec=x=>{const b=x%N;x=(x-b)/N;return{t:Math.floor(x/N),a:x%N,b}};
 const ids=new Map(), queue=[], parent=[], parentEdge=[];
 function add(t,a,b,p,e){const key=enc(t,a,b);if(ids.has(key))return;ids.set(key,queue.length);queue.push(key);parent.push(p);parentEdge.push(e);}
 add(0,0,0,-1,-1);add(1,0,0,-1,-1);
 let traversedEdges=0;
 for(let i=0;i<queue.length;i++){const {t,a,b}=dec(queue[i]);for(const ei of bySource[t]){const e=data.edges[ei];traversedEdges++;add(e.target,transitions[a][e.input],transitions[b][e.output],i,ei);}}
 const slot=c=>c===null?0:c/2+1; const center=s=>s===0?null:2*(s-1);
 const excludedInputs=new Set();
 function prefixAt(index){const pairs=[];while(parent[index]!==-1){pairs.push(data.edges[parentEdge[index]].input);index=parent[index];}return pairs.reverse();}
 const bannedPrefixIndices=new Set();for(let i=0;i<queue.length;i++){const p=prefixAt(i);if(JSON.stringify(p)==="[6,14]"||JSON.stringify(p)==="[13,9]")bannedPrefixIndices.add(i);}
 const implicationMap=new Map();let terminalOccurrences=0,excludedKnownOccurrences=0;
 for(let i=0;i<queue.length;i++){const {t,a,b}=dec(queue[i]);for(const ti of termsBySource[t]){terminalOccurrences++;const r=data.terminalRows[ti];if(bannedPrefixIndices.has(i)&&excludedInputs.has(JSON.stringify([prefixAt(i),r.center]))){excludedKnownOccurrences++;continue;}const v=r.extra===null?b:transitions[b][r.extra],u=a*K+slot(r.center),w=v*K+slot(r.outputCenter);const key=u*N*K+w;if(!implicationMap.has(key))implicationMap.set(key,{from:u,to:w,productIndex:i,terminalIndex:ti});}}
 const implications=Array.from(implicationMap.values()), successors=Array.from({length:N*K},()=>[]);implications.forEach((x,i)=>successors[x.from].push(i));
 const forbidden=new Map();
 function forbid(state,c,pairs,kind){const id=state*K+slot(c);if(!forbidden.has(id))forbidden.set(id,{state,center:c,pairs,kind});}
 for(const c of [2,4,6,8])forbid(0,c,[],"ALL_COLUMNS_LE_9");
 function badReach(first,alphabet,centers,kind){const seen=new Set(),todo=[];for(const q of first){const s=transitions[0][q];if(!seen.has(s)){seen.add(s);todo.push({state:s,pairs:[q]});}}for(let i=0;i<todo.length;i++){const w=todo[i];for(const c of centers)forbid(w.state,c,w.pairs,kind);for(const q of alphabet){const s=transitions[w.state][q];if(!seen.has(s)){seen.add(s);todo.push({state:s,pairs:w.pairs.concat(q)});}}}return todo;}
 const safe9=badReach([1,2,3,4,5,6,7,8,9],[0,1,2,3,4,5,6,7,8,9],[null,0,2,4,6,8],"ALL_COLUMNS_LE_9");
 const safe11=badReach([11],[0,11],[null,0],"ZERO_OR_ELEVEN");
 const seedNode=transitions[0][7]*K+slot(18),forced=[seedNode],forcedIndex=new Map([[seedNode,0]]),forceParent=[-1],forceEdge=[-1];let contradictionIndex=forbidden.has(seedNode)?0:null;
 for(let i=0;i<forced.length;i++){for(const ei of successors[forced[i]]){const v=implications[ei].to;if(forcedIndex.has(v))continue;forcedIndex.set(v,forced.length);forceParent.push(i);forceEdge.push(ei);forced.push(v);if(contradictionIndex===null&&forbidden.has(v))contradictionIndex=forced.length-1;}}
 function concrete(imp){let i=imp.productIndex;const edges=[];while(parent[i]!==-1){edges.push(data.edges[parentEdge[i]]);i=parent[i];}edges.reverse();const r=data.terminalRows[imp.terminalIndex];return{...imp,input:{pairs:edges.map(e=>e.input),center:r.center},output:{pairs:edges.map(e=>e.output).concat(r.extra===null?[]:[r.extra]),center:r.outputCenter},fromState:Math.floor(imp.from/K),fromCenter:center(imp.from%K),toState:Math.floor(imp.to/K),toCenter:center(imp.to%K)};}
 const chain=[];if(contradictionIndex!==null){let i=contradictionIndex;while(forceParent[i]!==-1){chain.push(concrete(implications[forceEdge[i]]));i=forceParent[i];}chain.reverse();}
 const finals=Array.from({length:N},(_,a)=>Array.from({length:K},(_,c)=>forcedIndex.has(a*K+c)));
 const acceptedViolations=[];for(const e of implications)if(finals[Math.floor(e.from/K)][e.from%K]&&!finals[Math.floor(e.to/K)][e.to%K])acceptedViolations.push(e);
 const known=new Set(data.oldNegativeHeads.concat(data.allOldWords).map(w=>JSON.stringify([w.pairs,w.center])));
 // The exact known candidate110 obstruction is explicitly excluded from new findings.
 known.add(JSON.stringify([[6,14],18]));known.add(JSON.stringify([[13,9],18]));
 const freshViolations=acceptedViolations.map(concrete).filter(x=>!known.has(JSON.stringify([x.input.pairs,x.input.center])));
 return {
 schema:"uniform-residual-least-Horn-closure-construction-v1",label,excludedKnownOccurrences,
 status:contradictionIndex===null?"COMPUTATIONAL_SAFE_CLOSED_CANDIDATE_PENDING_LEAN":"COMPUTATIONAL_UNSAFE_HORN_CLOSURE",
 candidate:{states:N,construction:label,transitions,terminals:finals,seedNode},
 bounds:{productStateCapacity:data.states.length*N*N,terminalSlots:N*K,statesReached:queue.length,edgesTraversed:traversedEdges,terminalOccurrences,distinctImplications:implications.length,forbiddenSlots:forbidden.size,forcedSlots:forced.length},
 relation:{queue,parent,parentEdge,implications,forbidden:Array.from(forbidden.entries()),forced,forceParent,forceEdge},
 contradiction:contradictionIndex===null?null:{forcedIndex:contradictionIndex,chain,bad:forbidden.get(forced[contradictionIndex])},
 candidateClosureViolationCount:acceptedViolations.length,
 freshClosureViolations:freshViolations.slice(0,10),
 finiteSafetyRejectsAllForbiddenSlots:Array.from(forbidden.keys()).every(id=>!finals[Math.floor(id/K)][id%K]),
 noveltyExcludedWords:known.size,
 scope:"Construct the least abstract Horn-closed final-slot set from the original seed on a new uniform residual transition refinement. No old final table is passed or checked. A forced Bad slot rejects this refined skeleton; a safe result still requires every finite obligation and actual Lean validation. No P196 conclusion is asserted."
 };
}
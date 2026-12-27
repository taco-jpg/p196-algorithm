function searchConcreteNWithRootCut(corpus,startTable,options){
 const N=corpus.states,K=11;if(N<21||N>255||startTable.length!==N)throw Error("invalid state count");let rng=options.seed>>>0,evaluations=0,prunedEvaluations=0;
 function rand(){rng^=rng<<13;rng^=rng>>>17;rng^=rng<<5;return(rng>>>0)/4294967296;}
 const choice=a=>a[Math.floor(rand()*a.length)];
 function evaluate(table,details=false){
  evaluations++;

  const rigidCells=[[0,10,6],[6,3,0],[0,1,15],[15,4,9],[9,10,1],[1,16,4],[15,1,4]];
  if(rigidCells.every(([a,q,t])=>table[a][q]===t)){
   prunedEvaluations++;
   return{score:1000000000,negativeViolations:0,unsafeSlots:0,conflicts:[{positive:{pairs:[10,3,7],center:18},negative:{pairs:[1,4,10,16],center:null},kind:"Root_seven_cell_semantic_nogood",slot:null}],forced:Array(N*K).fill(0),pruned:true};
  }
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
 let table=startTable.map(r=>r.slice()),current=evaluate(table,true),best={score:current.score,table:table.map(r=>r.slice()),evaluation:current,step:0},history=[{step:0,score:current.score,negative:current.negativeViolations,unsafe:current.unsafeSlots}],lastImprovement=0;
 const tabu=new Int32Array(N*19).fill(-1000),incidents=[];
 function cells(w){let s=0;const a=[];for(const q of w.pairs){a.push([s,q]);s=table[s][q];}return a;}
 for(let step=1;step<=options.maxSteps&&best.score>0;step++){
  const conflict=choice(current.conflicts);
  let relevant=cells(conflict.positive).concat(cells(conflict.negative));
  if(rand()<0.08)relevant=relevant.concat(cells(choice(corpus.positives)));
  const unique=[...new Map(relevant.map(x=>[x.join(","),x])).values()];
  const permitted=unique.filter(([a,q])=>step-tabu[a*19+q]>options.tabuTenure);
  const pool=permitted.length?permitted:unique;
  let selected=null,localScore=Infinity,ties=0;
  const trials=Math.min(options.cellsPerStep,pool.length),picked=[];
  while(picked.length<trials){const cell=choice(pool);if(!picked.some(x=>x[0]===cell[0]&&x[1]===cell[1]))picked.push(cell);}
  for(const[a,q]of picked){const old=table[a][q];for(let t=0;t<N;t++){if(t===old)continue;table[a][q]=t;const e=evaluate(table,false);if(e.score<localScore){localScore=e.score;selected={a,q,t};ties=1;}else if(e.score===localScore){ties++;if(rand()<1/ties)selected={a,q,t};}}table[a][q]=old;}
  if(selected){table[selected.a][selected.q]=selected.t;tabu[selected.a*19+selected.q]=step;current=evaluate(table,true);}
  if(current.score<best.score){best={score:current.score,table:table.map(r=>r.slice()),evaluation:current,step};lastImprovement=step;history.push({step,score:current.score,negative:current.negativeViolations,unsafe:current.unsafeSlots});}
  if(step-lastImprovement>=options.restartAfter&&best.score>0){
   table=best.table.map(r=>r.slice());current=evaluate(table,true);
   for(let k=0;k<options.perturbations;k++){const cf=choice(current.conflicts),cs=cells(rand()<0.5?cf.positive:cf.negative);if(cs.length){const[a,q]=choice(cs);table[a][q]=Math.floor(rand()*N);current=evaluate(table,true);if(current.score===0)break;}}
   lastImprovement=step;incidents.push({step,kind:"bounded_restart_from_best",score:current.score});
   if(current.score<best.score){best={score:current.score,table:table.map(r=>r.slice()),evaluation:current,step};history.push({step,score:current.score,negative:current.negativeViolations,unsafe:current.unsafeSlots});}
  }
 }
 const finals=Array.from({length:N},(_,a)=>best.evaluation.forced.slice(a*K,(a+1)*K).map(Boolean));
 return {schema:"concreteN-finite-constraint-local-search-with-root-seven-cell-cut-v1",options,evaluations,prunedEvaluations,final_rng:rng>>>0,history,restarts:incidents,best_score:best.score,best_step:best.step,transitions:best.table,terminals:finals,best_evaluation:best.evaluation,
 status:best.score===0?"FINITE_CONSTRAINT_MODEL_FOUND_NOT_GLOBAL_CLOSURE":"BOUNDED_SEARCH_INCOMPLETE_NOT_UNSAT",
 proof_status:"V8 computation only; no Lean, SAT-provider, original, decoder, or runtime process invoked."};
}
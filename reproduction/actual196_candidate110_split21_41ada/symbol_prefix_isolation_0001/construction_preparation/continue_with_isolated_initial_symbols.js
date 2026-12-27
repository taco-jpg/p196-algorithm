function continueWithIsolatedInitialSymbols(corpus,guard,boundary,options){
 const N=corpus.nodes.length,K=11;let attempts=0,accepted=0,promotions=0,earlyLabelRejects=0,finiteRejects=0,safetyRejects=0,protectedStartRejects=0,protectedSeedRejects=0,protectedFirstSuccessorRejects=0,oneStepBadRejects=0,guardEvaluations=0,guardStatesVisited=0,guardTransitionsExamined=0,persistentSeparationRejects=0,recursiveSeparationRejects=0;
 const saved=boundary.snapshot.base;
 let base={parent:saved.parent.slice(),rows:saved.rows.map(r=>r===null?null:r.slice()),pos:new Uint16Array(saved.pos),neg:new Uint16Array(saved.neg)};
 const attemptBase=boundary.causal_original_attempt;
 const separationRejections=[],clauseRejectionCounts={};

 function root(parent,x){let y=x;while(parent[y]!==y)y=parent[y];while(parent[x]!==x){const z=parent[x];parent[x]=y;x=z;}return y;}
 function merge(graph,a,b){
  const parent=graph.parent.slice(),rows=graph.rows.slice(),pos=graph.pos.slice(),neg=graph.neg.slice(),todo=[[a,b]];let unions=0;
  for(let i=0;i<todo.length;i++){
   let u=root(parent,todo[i][0]),v=root(parent,todo[i][1]);if(u===v)continue;if(u>v){const t=u;u=v;v=t;}
   if(u===0||v===0)return{early:false,reason:"protected_start"};
   if(u===1||v===1)return{early:false,reason:"protected_seed"};
   if(u===2||v===2)return{early:false,reason:"protected_first_successor"};
   if(((pos[u]|pos[v])&(neg[u]|neg[v]))!==0)return{early:false};
   parent[v]=u;unions++;pos[u]|=pos[v];neg[u]|=neg[v];
   for(const clause of options.separationClauses)if(clause.pairs.every(([x,y])=>root(parent,x)===root(parent,y)))return{early:false,reason:"persistent_separation",clause_id:clause.id,pairs:clause.pairs,recursive:i>0,trigger_union:[u,v],congruence_unions:unions};
   const row=rows[u].slice(),other=rows[v];for(let q=0;q<19;q++){if(row[q]===-1)row[q]=other[q];else if(other[q]!==-1)todo.push([row[q],other[q]]);}
   rows[u]=row;rows[v]=null;
  }
  return{parent,rows,pos,neg,unions};
 }
 function evaluate(graph,details=false){
  const rr=Array.from({length:N},(_,i)=>root(graph.parent,i)),forced=new Uint16Array(N);
  for(const w of corpus.positives)forced[rr[w.node]]|=1<<w.slot;
  let changed=true,rounds=0;while(changed){changed=false;rounds++;for(const e of corpus.implications){const a=rr[e.input.node],b=rr[e.output.node],bit=1<<e.output.slot;if((forced[a]&(1<<e.input.slot))&&!(forced[b]&bit)){forced[b]|=bit;changed=true;}}}
  for(const w of corpus.negatives)if(forced[rr[w.node]]&(1<<w.slot))return{ok:false,kind:"finite_negative",word:details?w:undefined,rounds};
  const start=rr[0];if(forced[start]&60)return{ok:false,kind:"safety_empty_pairs",rounds};
  const step=(a,q)=>{const t=graph.rows[a][q];return t<0?-1:rr[t];};
  function badReach(first,alphabet,mask){
   const seen=new Uint8Array(N),queue=[];
   for(const q of first){const a=step(start,q);if(a>=0&&!seen[a]){seen[a]=1;queue.push(a);}}
   for(let i=0;i<queue.length;i++){const a=queue[i];if(forced[a]&mask)return true;for(const q of alphabet){const b=step(a,q);if(b>=0&&!seen[b]){seen[b]=1;queue.push(b);}}}return false;
  }
  if(badReach([1,2,3,4,5,6,7,8,9],[0,1,2,3,4,5,6,7,8,9],63)||badReach([11],[0,11],3))return{ok:false,kind:"global_safety",rounds};
  guardEvaluations++;
  const G=guard.states,seen=new Uint8Array(N*G),todo=[start*G+guard.initial];seen[todo[0]]=1;
  for(let i=0;i<todo.length;i++){
   const code=todo[i],a=Math.floor(code/G),g=code%G;guardStatesVisited++;
   if(forced[a]&guard.terminal_masks[g])return{ok:false,kind:"global_one_step_Bad_preimage",rounds,guard_states:todo.length};
   for(let q=0;q<19;q++){guardTransitionsExamined++;const b=step(a,q);if(b<0)continue;const next=b*G+guard.transitions[g][q];if(!seen[next]){seen[next]=1;todo.push(next);}}
  }
  return{ok:true,roots:rr,forced:Array.from(forced),rounds,global_guard_states:todo.length};
 }
 for(const clause of options.separationClauses)if(clause.pairs.every(([x,y])=>root(base.parent,x)===root(base.parent,y)))throw Error("Recovered baseline already violates new necessary clause");
 let valid=null,red=boundary.snapshot.red.slice();const history=[];let stopped=false,firstBluePending=true;
 while(true){
  red=[...new Set(red.map(x=>root(base.parent,x)))];
  const redSet=new Set(red),blue=new Set();
  for(const a of red)for(const t of base.rows[a])if(t>=0){const b=root(base.parent,t);if(!redSet.has(b))blue.add(b);}
  if(!blue.size)break;
  const b=[...blue].sort((x,y)=>x-y)[0];let done=false;
  if(firstBluePending&&b!==boundary.snapshot.blue)throw Error("Recovered blue frontier differs");
  const firstTarget=firstBluePending?boundary.snapshot.resume_target_index:0;
  for(let targetIndex=firstTarget;targetIndex<red.length;targetIndex++){const a=red[targetIndex];
   if(attempts>=options.maxAttempts){stopped=true;break;}attempts++;
   const trial=merge(base,a,b);if(trial.early===false){if(trial.reason==="protected_start")protectedStartRejects++;else if(trial.reason==="protected_seed")protectedSeedRejects++;else if(trial.reason==="protected_first_successor")protectedFirstSuccessorRejects++;else if(trial.reason==="persistent_separation"){persistentSeparationRejects++;clauseRejectionCounts[trial.clause_id]=(clauseRejectionCounts[trial.clause_id]||0)+1;if(trial.recursive)recursiveSeparationRejects++;if(separationRejections.length<128)separationRejections.push({attempt:attemptBase+attempts,merge:[a,b],...trial});}else earlyLabelRejects++;continue;}
   const ev=evaluate(trial,false);if(!ev.ok){if(ev.kind==="finite_negative")finiteRejects++;else if(ev.kind==="global_one_step_Bad_preimage")oneStepBadRejects++;else safetyRejects++;continue;}
   base=trial;valid=ev;accepted++;history.push({attempt:attemptBase+attempts,merge:[a,b],congruence_unions:trial.unions,finite_and_safety:true});done=true;break;
  }
  firstBluePending=false;
  if(stopped)break;
  if(!done){red.push(b);promotions++;history.push({attempt:attemptBase+attempts,promote:b});}
 }
 valid=evaluate(base,true);if(!valid.ok)throw Error("accepted graph invariant lost");
 const rr=valid.roots;if(rr.some((r,i)=>i!==0&&r===0))throw Error("Protected initial class merged");if(rr.some((r,i)=>i!==1&&r===1)||rr[1]!==1)throw Error("Protected seed class merged");if(rr.some((r,i)=>i!==2&&r===2)||rr[2]!==2)throw Error("Protected first successor class merged");const indices=new Map(),representatives=[],transitions=[],terminals=[];
 function add(r){if(indices.has(r))return indices.get(r);const i=representatives.length;indices.set(r,i);representatives.push(r);return i;}
 add(rr[0]);
 for(let i=0;i<representatives.length;i++){const r=representatives[i];if(r===-1){transitions.push(Array(19).fill(i));terminals.push(Array(11).fill(false));continue;}transitions.push(base.rows[r].map(t=>add(t<0?-1:rr[t])));terminals.push(Array.from({length:11},(_,c)=>!!(valid.forced[r]&(1<<c))));}
 return{schema:"two-initial-symbols-isolated-resumed-guarded-prefix-machine-v1",status:stopped?"BOUNDED_PARTIAL_MERGING_WITH_FINITE_MODEL":"FINITE_CONSTRAINT_MODEL_FOUND_NOT_GLOBAL_CLOSURE",options,original_prefix_nodes:N,states:transitions.length,transitions,terminals,representatives,original_node_classes:rr,forced_terminal_masks:valid.forced,attempts,accepted_merges:accepted,promotions,earlyLabelRejects,protectedStartRejects,protectedSeedRejects,protectedFirstSuccessorRejects,finiteRejects,safetyRejects,oneStepBadRejects,guardEvaluations,guardStatesVisited,guardTransitionsExamined,guard_states:guard.states,persistentSeparationRejects,recursiveSeparationRejects,separationRejections,clauseRejectionCounts,separation_clause_classes:options.separationClauses.map(clause=>({id:clause.id,pairs:clause.pairs.map(([x,y])=>[rr[x],rr[y]])})),all_separation_clauses_satisfied:options.separationClauses.every(clause=>clause.pairs.some(([x,y])=>rr[x]!==rr[y])), retained_attempts:boundary.prior_attempts_before_new_rejection,newly_rejected_causal_attempt:attemptBase,retained_accepted_merges:boundary.accepted_history_records_reconstructed,retained_promotions:boundary.promotions_reconstructed,history:boundary.retained_history_prefix.concat(history),persistent_pair_classes:options.forbiddenNodePairs.map(pair=>pair.map(i=>rr[i])),all_persistent_pairs_separated:options.forbiddenNodePairs.every(pair=>rr[pair[0]]!==rr[pair[1]]),final_finite_and_safety_check:valid.ok,global_closure_checked:false,protected_start_singleton:true,protected_seed_prefix_singleton:true,protected_first_successor_singleton:true,scope:"Resume only after the recorded union first merges the exact [15] prefix with another prefix; preserve the empty prefix, exact [7] and exact [15] as singleton classes. Preserve singleton start and seed-prefix nodes under every direct or recursive congruence union. Keep all prior finite obligations, the selected output-separation branch, necessary disjunctive clauses and the one-step Bad guard. Retain earlier decisions without finite/global checker replay. The fresh-seed run-preservation Lean source justifies this search restriction conditionally once compiled; cloning a failed candidate alone cannot repair its language. No candidate-only input is promoted to an unconditional positive.",proof_status:"V8 computation only; concrete Lean source remains required."};
}

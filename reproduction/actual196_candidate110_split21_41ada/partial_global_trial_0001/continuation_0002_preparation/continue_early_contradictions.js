function continueWithEarlyPartialContradictions(corpus,data,options,resume){
 const physicalEdges=Array.from({length:data.states.length},()=>[]),physicalTerms=Array.from({length:data.states.length},()=>[]);for(const e of data.edges)physicalEdges[e.source].push(e);for(const t of data.terminalRows)physicalTerms[t.source].push(t);let partialGlobalChecks=0,partialBoundRejects=0,totalPartialProductStates=0,earlyPartialContradictions=0;
 const N=corpus.nodes.length,K=11;let attempts=0,accepted=0,promotions=0,earlyLabelRejects=0,finiteRejects=0,safetyRejects=0;
 const baseSnapshot=resume.base;
 let base={parent:baseSnapshot.parent.slice(),rows:baseSnapshot.rows.map(r=>r===null?null:r.slice()),pos:Uint16Array.from(baseSnapshot.pos),neg:Uint16Array.from(baseSnapshot.neg)};
 function root(parent,x){let y=x;while(parent[y]!==y)y=parent[y];while(parent[x]!==x){const z=parent[x];parent[x]=y;x=z;}return y;}
 function merge(graph,a,b){
  const parent=graph.parent.slice(),rows=graph.rows.slice(),pos=graph.pos.slice(),neg=graph.neg.slice(),todo=[[a,b]];let unions=0;
  for(let i=0;i<todo.length;i++){
   let u=root(parent,todo[i][0]),v=root(parent,todo[i][1]);if(u===v)continue;if(u>v){const t=u;u=v;v=t;}
   if(((pos[u]|pos[v])&(neg[u]|neg[v]))!==0)return{early:false};
   parent[v]=u;unions++;pos[u]|=pos[v];neg[u]|=neg[v];
   const row=rows[u].slice(),other=rows[v];for(let q=0;q<19;q++){if(row[q]===-1)row[q]=other[q];else if(other[q]!==-1)todo.push([row[q],other[q]]);}
   rows[u]=row;rows[v]=null;
  }
  return{parent,rows,pos,neg,unions};
 }
 function evaluate(graph,details=false){
  const rr=Array.from({length:N},(_,i)=>root(graph.parent,i)),forced=new Uint16Array(N),forbidden=graph.neg.slice(),startNode=rr[0];
  forbidden[startNode]|=60;
  function markBad(first,alphabet,mask){const seen=new Uint8Array(N),queue=[];for(const q of first){const t=graph.rows[startNode][q];if(t>=0){const a=rr[t];if(!seen[a]){seen[a]=1;queue.push(a);}}}for(let i=0;i<queue.length;i++){const a=queue[i];forbidden[a]|=mask;for(const q of alphabet){const t=graph.rows[a][q];if(t>=0){const b=rr[t];if(!seen[b]){seen[b]=1;queue.push(b);}}}}}
  markBad([1,2,3,4,5,6,7,8,9],[0,1,2,3,4,5,6,7,8,9],63);markBad([11],[0,11],3);
  const product=[],ids=new Set(),adj=new Map(),finalQueue=[];let finalCursor=0,conflict=null,skippedTransitions=0,skippedTerminals=0,terminalImplications=0;
  function force(node,slot){const bit=1<<slot;if(forced[node]&bit)return;forced[node]|=bit;finalQueue.push(node*K+slot);if(forbidden[node]&bit)conflict={node,slot,kind:(graph.neg[node]&bit)?"finite_negative":"global_safety"};}
  function implication(a,b){let xs=adj.get(a);if(!xs){xs=[];adj.set(a,xs);}xs.push(b);if(forced[Math.floor(a/K)]&(1<<(a%K)))force(Math.floor(b/K),b%K);}
  function propagate(){while(finalCursor<finalQueue.length&&!conflict){const from=finalQueue[finalCursor++];for(const to of adj.get(from)||[]){force(Math.floor(to/K),to%K);if(conflict)break;}}}
  function finish(ok,kind){partialGlobalChecks++;totalPartialProductStates+=product.length;if(!ok){if(kind==="partial_product_bound")partialBoundRejects++;else earlyPartialContradictions++;return{ok:false,kind,conflict,partial_product_states:product.length};}return{ok:true,roots:rr,forced:Array.from(forced),rounds:1,partial_product_states:product.length,partial_terminal_implications:terminalImplications,skipped_transitions:skippedTransitions,skipped_terminals:skippedTerminals};}
  for(const e of corpus.implications)implication(rr[e.input.node]*K+e.input.slot,rr[e.output.node]*K+e.output.slot);
  for(const w of corpus.positives)force(rr[w.node],w.slot);propagate();if(conflict)return finish(false,conflict.kind);
  function add(t,a,b){const code=(t*N+a)*N+b;if(ids.has(code))return true;if(product.length>=options.maxProductStates)return false;ids.add(code);product.push([t,a,b]);return true;}
  if(!add(0,startNode,startNode)||!add(1,startNode,startNode))return finish(false,"partial_product_bound");
  for(let i=0;i<product.length;i++){const[t,a,b]=product[i];
   for(const term of physicalTerms[t]){let out=b;if(term.extra!==null){const d=graph.rows[b][term.extra];if(d<0){skippedTerminals++;continue;}out=rr[d];}implication(a*K+(term.center===null?0:term.center/2+1),out*K+(term.outputCenter===null?0:term.outputCenter/2+1));terminalImplications++;propagate();if(conflict)return finish(false,conflict.kind);}
   for(const e of physicalEdges[t]){const x=graph.rows[a][e.input],y=graph.rows[b][e.output];if(x<0||y<0){skippedTransitions++;continue;}if(!add(e.target,rr[x],rr[y]))return finish(false,"partial_product_bound");}
  }
  return finish(true,null);
 }
 let valid={...resume.valid,roots:resume.valid.roots.slice(),forced:resume.valid.forced.slice()};
 let red=resume.red.slice(),firstSkip=resume.skip_already_failed_red_prefix,firstIteration=true,pendingBlue=null,pendingRedPrefix=0;const history=[];let stopped=false;
 while(true){
  red=[...new Set(red.map(x=>root(base.parent,x)))];
  const redSet=new Set(red),blue=new Set();
  for(const a of red)for(const t of base.rows[a])if(t>=0){const b=root(base.parent,t);if(!redSet.has(b))blue.add(b);}
  if(!blue.size)break;
  const b=[...blue].sort((x,y)=>x-y)[0];let done=false;
  if(firstIteration&&b!==resume.pending_blue)throw Error("Saved blue cursor changed");firstIteration=false;const begin=firstSkip;firstSkip=0;pendingBlue=b;pendingRedPrefix=0;
  for(let ai=begin;ai<red.length;ai++){const a=red[ai];
   if(attempts>=options.maxAttempts){stopped=true;pendingRedPrefix=ai;break;}attempts++;
   const trial=merge(base,a,b);if(trial.early===false){earlyLabelRejects++;continue;}
   const ev=evaluate(trial,false);if(!ev.ok){if(ev.kind==="finite_negative")finiteRejects++;else if(ev.kind!=="partial_product_bound")safetyRejects++;continue;}
   base=trial;valid=ev;accepted++;history.push({attempt:attempts,cumulative_attempt:resume.old_attempts+attempts,merge:[a,b],congruence_unions:trial.unions,finite_safety_and_partial_closure:true});done=true;break;
  }
  if(stopped)break;
  if(!done){red.push(b);promotions++;history.push({attempt:attempts,cumulative_attempt:resume.old_attempts+attempts,promote:b});}
 }
 if(!valid.ok)throw Error("accepted graph invariant lost");
 const rr=valid.roots,indices=new Map(),representatives=[],transitions=[],terminals=[];
 function add(r){if(indices.has(r))return indices.get(r);const i=representatives.length;indices.set(r,i);representatives.push(r);return i;}
 add(rr[0]);
 for(let i=0;i<representatives.length;i++){const r=representatives[i];if(r===-1){transitions.push(Array(19).fill(i));terminals.push(Array(11).fill(false));continue;}transitions.push(base.rows[r].map(t=>add(t<0?-1:rr[t])));terminals.push(Array.from({length:11},(_,c)=>!!(valid.forced[r]&(1<<c))));}
 return{schema:"incremental-partial-global-continuation-v1",status:stopped?"BOUNDED_PARTIAL_MERGING_WITH_FINITE_MODEL":"FINITE_CONSTRAINT_MODEL_FOUND_NOT_GLOBAL_CLOSURE",options,original_prefix_nodes:N,states:transitions.length,transitions,terminals,representatives,original_node_classes:rr,forced_terminal_masks:valid.forced,attempts,accepted_merges:accepted,promotions,earlyLabelRejects,finiteRejects,safetyRejects,history,final_finite_and_safety_check:valid.ok,global_closure_checked:false,previous_attempts:resume.old_attempts,cumulative_attempts:resume.old_attempts+attempts,resume_cursor:{red,pending_blue:stopped?pendingBlue:null,skip_already_failed_red_prefix:stopped?pendingRedPrefix:0,search_complete:!stopped},partial_global_statistics:{partialGlobalChecks,partialBoundRejects,totalPartialProductStates,earlyPartialContradictions,final_product_states:valid.partial_product_states,final_terminal_implications:valid.partial_terminal_implications,final_skipped_transitions:valid.skipped_transitions,final_skipped_terminals:valid.skipped_terminals},scope:"Exact saved quotient continued at its first untried merge; new contradictions are propagated before the partial product completes. Missing transitions still require a future complete-product check. No claim of all-width closure or P196 resolution.",proof_status:"V8 computation only; concrete Lean source remains required."};
}
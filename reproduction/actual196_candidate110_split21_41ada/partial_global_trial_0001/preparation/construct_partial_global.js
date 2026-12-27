function constructWithPartialGlobalClosure(corpus,data,options){
 const physicalEdges=Array.from({length:data.states.length},()=>[]),physicalTerms=Array.from({length:data.states.length},()=>[]);for(const e of data.edges)physicalEdges[e.source].push(e);for(const t of data.terminalRows)physicalTerms[t.source].push(t);let partialGlobalChecks=0,partialBoundRejects=0,totalPartialProductStates=0;
 const N=corpus.nodes.length,K=11;let attempts=0,accepted=0,promotions=0,earlyLabelRejects=0,finiteRejects=0,safetyRejects=0;
 const initialRows=Array.from({length:N},()=>Array(19).fill(-1));
 for(let i=1;i<N;i++){const x=corpus.nodes[i];if(initialRows[x.parent][x.symbol]!==-1)throw Error("duplicate trie edge");initialRows[x.parent][x.symbol]=i;}
 const p0=Array.from({length:N},(_,i)=>i),pos0=new Uint16Array(N),neg0=new Uint16Array(N);
 for(const w of corpus.positives)pos0[w.node]|=1<<w.slot;
 for(const w of corpus.negatives)neg0[w.node]|=1<<w.slot;
 let base={parent:p0,rows:initialRows,pos:pos0,neg:neg0};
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
  const rr=Array.from({length:N},(_,i)=>root(graph.parent,i)),forced=new Uint16Array(N);
  const startNode=rr[0],ids=new Set(),product=[],adj=new Map();let skippedTransitions=0,skippedTerminals=0,terminalImplications=0;
  function add(t,a,b){const code=(t*N+a)*N+b;if(ids.has(code))return true;if(product.length>=options.maxProductStates)return false;ids.add(code);product.push([t,a,b]);return true;}
  function implication(a,b){let xs=adj.get(a);if(!xs){xs=[];adj.set(a,xs);}xs.push(b);}
  if(!add(0,startNode,startNode)||!add(1,startNode,startNode))throw Error("Partial product initialization bound");
  for(let i=0;i<product.length;i++){
   const [t,a,b]=product[i];
   for(const term of physicalTerms[t]){let out=b;if(term.extra!==null){const d=graph.rows[b][term.extra];if(d<0){skippedTerminals++;continue;}out=rr[d];}
    const from=a*K+(term.center===null?0:term.center/2+1),to=out*K+(term.outputCenter===null?0:term.outputCenter/2+1);
    implication(from,to);terminalImplications++;
   }
   for(const e of physicalEdges[t]){const x=graph.rows[a][e.input],y=graph.rows[b][e.output];if(x<0||y<0){skippedTransitions++;continue;}if(!add(e.target,rr[x],rr[y])){partialBoundRejects++;return{ok:false,kind:"partial_product_bound",partial_product_states:product.length};}}
  }
  partialGlobalChecks++;totalPartialProductStates+=product.length;
  for(const e of corpus.implications)implication(rr[e.input.node]*K+e.input.slot,rr[e.output.node]*K+e.output.slot);
  const finalQueue=[];function force(node,slot){const bit=1<<slot;if(forced[node]&bit)return;forced[node]|=bit;finalQueue.push(node*K+slot);}
  for(const w of corpus.positives)force(rr[w.node],w.slot);
  for(let i=0;i<finalQueue.length;i++)for(const to of adj.get(finalQueue[i])||[])force(Math.floor(to/K),to%K);
  const rounds=1;
  for(const w of corpus.negatives)if(forced[rr[w.node]]&(1<<w.slot))return{ok:false,kind:"finite_negative",word:details?w:undefined,rounds};
  const start=rr[0];if(forced[start]&60)return{ok:false,kind:"safety_empty_pairs",rounds};
  const step=(a,q)=>{const t=graph.rows[a][q];return t<0?-1:rr[t];};
  function badReach(first,alphabet,mask){
   const seen=new Uint8Array(N),queue=[];
   for(const q of first){const a=step(start,q);if(a>=0&&!seen[a]){seen[a]=1;queue.push(a);}}
   for(let i=0;i<queue.length;i++){const a=queue[i];if(forced[a]&mask)return true;for(const q of alphabet){const b=step(a,q);if(b>=0&&!seen[b]){seen[b]=1;queue.push(b);}}}return false;
  }
  if(badReach([1,2,3,4,5,6,7,8,9],[0,1,2,3,4,5,6,7,8,9],63)||badReach([11],[0,11],3))return{ok:false,kind:"global_safety",rounds};
  return{ok:true,roots:rr,forced:Array.from(forced),rounds,partial_product_states:product.length,partial_terminal_implications:terminalImplications,skipped_transitions:skippedTransitions,skipped_terminals:skippedTerminals};
 }
 let valid=evaluate(base,true);if(!valid.ok)return{status:valid.kind==="partial_product_bound"?"INITIAL_PARTIAL_PRODUCT_BOUND_NOT_A_CONFLICT":"INITIAL_LITERAL_CORPUS_CONFLICT",valid,attempts:0,proof_status:"V8 only"};
 let red=[0];const history=[];let stopped=false;
 while(true){
  red=[...new Set(red.map(x=>root(base.parent,x)))];
  const redSet=new Set(red),blue=new Set();
  for(const a of red)for(const t of base.rows[a])if(t>=0){const b=root(base.parent,t);if(!redSet.has(b))blue.add(b);}
  if(!blue.size)break;
  const b=[...blue].sort((x,y)=>x-y)[0];let done=false;
  for(const a of red){
   if(attempts>=options.maxAttempts){stopped=true;break;}attempts++;
   const trial=merge(base,a,b);if(trial.early===false){earlyLabelRejects++;continue;}
   const ev=evaluate(trial,false);if(!ev.ok){if(ev.kind==="finite_negative")finiteRejects++;else if(ev.kind!=="partial_product_bound")safetyRejects++;continue;}
   base=trial;valid=ev;accepted++;history.push({attempt:attempts,merge:[a,b],congruence_unions:trial.unions,finite_safety_and_partial_closure:true});done=true;break;
  }
  if(stopped)break;
  if(!done){red.push(b);promotions++;history.push({attempt:attempts,promote:b});}
 }
 valid=evaluate(base,true);if(!valid.ok)throw Error("accepted graph invariant lost");
 const rr=valid.roots,indices=new Map(),representatives=[],transitions=[],terminals=[];
 function add(r){if(indices.has(r))return indices.get(r);const i=representatives.length;indices.set(r,i);representatives.push(r);return i;}
 add(rr[0]);
 for(let i=0;i<representatives.length;i++){const r=representatives[i];if(r===-1){transitions.push(Array(19).fill(i));terminals.push(Array(11).fill(false));continue;}transitions.push(base.rows[r].map(t=>add(t<0?-1:rr[t])));terminals.push(Array.from({length:11},(_,c)=>!!(valid.forced[r]&(1<<c))));}
 return{schema:"partial-global-closure-merged-prefix-machine-v1",status:stopped?"BOUNDED_PARTIAL_MERGING_WITH_FINITE_MODEL":"FINITE_CONSTRAINT_MODEL_FOUND_NOT_GLOBAL_CLOSURE",options,original_prefix_nodes:N,states:transitions.length,transitions,terminals,representatives,original_node_classes:rr,forced_terminal_masks:valid.forced,attempts,accepted_merges:accepted,promotions,earlyLabelRejects,finiteRejects,safetyRejects,history,final_finite_and_safety_check:valid.ok,global_closure_checked:false,partial_global_statistics:{partialGlobalChecks,partialBoundRejects,totalPartialProductStates,final_product_states:valid.partial_product_states,final_terminal_implications:valid.partial_terminal_implications,final_skipped_transitions:valid.skipped_transitions,final_skipped_terminals:valid.skipped_terminals},scope:"One concrete machine synthesized with physical transducer closure on each partially defined quotient and complete finite bad-language reachability. No claim of all-width closure or P196 resolution.",proof_status:"V8 computation only; concrete Lean source remains required."};
}
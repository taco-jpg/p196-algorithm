function deriveHighThreeProofModel(state,plan){
 const nodes=state.nodes,transitions=[],transitionKeys=new Map(),cores=[],coreKeys=new Map(),nodeCores=new Map(),paths=[],pathKeys=new Map(),leaves=[],leafKeys=new Map();
 const eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
 const must=(p,m)=>{if(!p)throw Error(m);};
 const transition=id=>{
  const n=nodes[id];must(n[0].length>0&&n[1].length===0,"Only nonempty unseeded transition");
  const key=JSON.stringify([n[0][0],...n.slice(1,7)]),edges=n[7].map(e=>e.slice(0,3));
  if(transitionKeys.has(key)){const t=transitionKeys.get(key);must(eq(transitions[t].edges,edges),"Shared transition mismatch");return t;}
  const t=transitions.length;transitions.push({id:t,y:n[0][0],seed:n[1],parameters:n.slice(2,7),edges,first_source_node:id});transitionKeys.set(key,t);return t;
 };
 const empty=id=>{
  if(nodeCores.has(id))return nodeCores.get(id);
  const n=nodes[id];must(n&&n[8]===0&&n[0].length>0&&n[1].length===0,"Empty nonleaf node required");
  const children=n[7].map(e=>{must(e[4]<id,"Postorder edge");return {edge:e.slice(0,3),core:empty(e[4]),source_node:e[4]};});
  const depth=1+Math.max(0,...children.map(c=>cores[c.core].prefix.length));
  must(depth<=n[0].length,"Empty prefix depth");
  const prefix=n[0].slice(0,depth),parameters=n.slice(2,7),key=JSON.stringify([prefix,n[1],...parameters]);
  const normalized=children.map(c=>({...c,extra:prefix.slice(1+cores[c.core].prefix.length)}));
  normalized.forEach(c=>must(eq(cores[c.core].prefix, prefix.slice(1,1+cores[c.core].prefix.length)),"Trimmed child prefix"));
  if(coreKeys.has(key)){
   const c=coreKeys.get(key);
   must(eq(cores[c].children.map(x=>[x.edge,x.core,x.extra]),normalized.map(x=>[x.edge,x.core,x.extra])),"Shared empty proof mismatch");
   cores[c].source_nodes.push(id);nodeCores.set(id,c);return c;
  }
  const c=cores.length;cores.push({id:c,prefix,seed:n[1],parameters,transition:transition(id),children:normalized,source_nodes:[id]});
  coreKeys.set(key,c);nodeCores.set(id,c);return c;
 };
 const innerByWord={};
 for(const q of state.completedQueries.filter(q=>q.kind==="inner")){
  must(q.row_count===0,"Fixed row claim has counterexample");
  const key=q.word.join(",");if(!innerByWord[key])innerByWord[key]={word:q.word,roots:[]};
  innerByWord[key].roots[q.port]={port:q.port,root:q.root,core:empty(q.root),suffix:q.word.slice(cores[empty(q.root)].prefix.length)};
 }
 const excluded=Object.keys(innerByWord).sort().map((k,id)=>{const x=innerByWord[k];must(x.roots.length===2&&x.roots.every(Boolean),"Both pad-zero roots required");return {id,...x};});
 const excludedIndex=new Map(excluded.map(x=>[x.word.join(","),x.id]));
 const leaf=(side,word)=>{
  const key=side+":"+word.join(",");if(leafKeys.has(key))return leafKeys.get(key);
  const allowed=plan.fixed_rows[side===0?"low":"high"].some(w=>eq(w,word));
  must(allowed||excludedIndex.has(word.join(",")),"Unresolved terminal word");
  const id=leaves.length;leaves.push({id,side,word,kind:allowed?"allowed":"excluded",excluded:allowed?null:excludedIndex.get(word.join(","))});leafKeys.set(key,id);return id;
 };
 const path=(side,id,prefix)=>{
  const n=nodes[id];
  if(n[8]===0){const c=empty(id);return {kind:"empty",core:c,suffix:n[0].slice(cores[c].prefix.length),source_node:id};}
  const key=JSON.stringify([side,id,prefix]);if(pathKeys.has(key))return {kind:"path",path:pathKeys.get(key)};
  let record={side,prefix,ys:n[0],seed:n[1],parameters:n.slice(2,7),source_node:id};
  if(n[0].length===0){must(n[8]===1&&prefix.length===8,"Leaf count/length");record={...record,kind:"leaf",leaf:leaf(side,prefix)};}
  else{record={...record,kind:"cons",transition:transition(id),children:n[7].map(e=>({edge:e.slice(0,3),reference:path(side,e[4],prefix.concat(e[0]))}))};}
  const p=paths.length;paths.push({id:p,...record});pathKeys.set(key,p);return {kind:"path",path:p};
 };
 const roots=state.completedQueries.filter(q=>q.kind==="outer").map(q=>({port:q.port,source_node:q.root,reference:path(q.port,q.root,[])}));
 must(roots.length===2&&roots[0].port===0&&roots[1].port===1,"Two outer roots");
 const stats={source_nodes:nodes.length,source_queries:state.completedQueries.length,inner_empty_roots:excluded.length*2,distinct_excluded_words:excluded.length,
  local_transitions:transitions.length,shared_empty_prefixes:cores.length,outer_paths:paths.length,terminal_word_facts:leaves.length,
  allowed_word_facts:leaves.filter(l=>l.kind==="allowed").length,max_empty_prefix:Math.max(...cores.map(c=>c.prefix.length))};
 return {schema:"p196-high-three-factored-proof-model/v1",namespace:state.namespace,transitions,cores,excluded,leaves,paths,roots,stats,
  qualification:"Structural compression of the saved fresh DAG only. Empty prefixes are generalized to arbitrary remaining tails; Lean child coverage certifies that generalization. No inverse transition or query is rerun here."};
}

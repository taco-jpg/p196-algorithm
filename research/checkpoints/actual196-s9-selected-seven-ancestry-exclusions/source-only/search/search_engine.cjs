module.exports = function(state,inverse,budget){
 const started=Date.now(),limit=budget.max_expansions,ms=budget.max_ms;
 const nodes=new Map(state.nodes.map(n=>[n.key,n])),queued=new Set(state.queue),queue=state.queue.slice();
 const roots=state.roots,cursorStart=state.cursor;let cursor=state.cursor,expanded=0;
 function ensure(word){const key=word.join(",");if(!nodes.has(key))nodes.set(key,{key,word,status:"PENDING",parents:[]});if(!queued.has(key)){queued.add(key);queue.push(key);}return nodes.get(key);}
 function close(n){if(n.status!=="EXPANDED"||!n.children.every(k=>nodes.get(k)?.status==="CLOSED"))return;n.status="CLOSED";n.rank=n.children.length?1+Math.max(...n.children.map(k=>nodes.get(k).rank)):0;for(const pk of n.parents)close(nodes.get(pk));}
 for(const root of roots)ensure(root);
 while(cursor<queue.length&&expanded<limit&&Date.now()-started<ms){
  const key=queue[cursor++],n=nodes.get(key);if(n.status!=="PENDING")continue;
  if(n.word.every((v,i)=>v===n.word[n.word.length-1-i])){n.status="SYMMETRIC_BOUNDARY_BLOCKED";continue;}
  const inv=inverse(n.word);n.inverse=inv;n.children=[...new Set(inv.all.map(w=>w.join(",")))];n.status="EXPANDED";expanded++;
  for(const w of inv.all){const child=ensure(w);if(!child.parents.includes(key))child.parents.push(key);}
  close(n);
 }
 const all=[...nodes.values()],rootStatus=roots.map(w=>{const n=nodes.get(w.join(","));return{word:w,status:n.status,rank:n.rank??null};});
 const summary={expanded_this_batch:expanded,cursor_before:cursorStart,cursor,queued:queue.length,known:all.length,expanded_total:all.filter(n=>n.inverse).length,closed:all.filter(n=>n.status==="CLOSED").length,symmetric_blocked:all.filter(n=>n.status==="SYMMETRIC_BOUNDARY_BLOCKED").length,root_closed:rootStatus.filter(n=>n.status==="CLOSED").length,root_total:roots.length,elapsed_ms:Date.now()-started};
 return {...state,nodes:all,queue,cursor,root_status:rootStatus,batches:[...state.batches,summary],summary};
};

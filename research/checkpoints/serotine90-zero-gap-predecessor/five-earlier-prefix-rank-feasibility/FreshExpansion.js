return function(input) {
  const port=Function(input.port.body)(), key=w=>w.join(",");
  const c=(a,x)=>Math.floor((a+x)/10), d=(a,x)=>(a+x)%10;
  const anchors=new Map(input.anchors.map(a=>[key(a.word),a]));
  const saved=new Map(input.saved_rows.map(a=>[key(a.word),a]));
  const queue=input.roots.map(w=>w.slice()),seen=new Set(queue.map(key));
  const rows=[],stops=[],reach={};let head=0;
  for(const w of queue)reach[key(w)]={parent:null,word:w};
  function witness(p,s,x,y,grow,prev) {
    if(!p.length){
      if(s.length)return[];
      if(!grow)return[[[x,y]]];
      const zs=[0,1].filter(z=>c(prev,z)===y);
      return zs.length?[[[prev,x,y,...zs]]]:[];
    }
    if(!s.length)return[];
    const a=s[0],out=[];
    for(let z=0;z<2;z++){
      const hi=grow?prev:a;
      if(a<19&&c(hi,z)===y&&p[0]===d(a,x)+d(hi,z))
        for(const t of witness(p.slice(1),s.slice(1),c(a,x),z,grow,a))
          out.push([[a,x,y,z,hi,c(a,x),d(a,x),d(hi,z)],...t]);
    }
    return out;
  }
  while(head<queue.length&&rows.length<input.max_new_expansions){
    const word=queue[head++],k=key(word);
    if(anchors.has(k)){stops.push({kind:"certified_anchor",...anchors.get(k)});continue;}
    if(saved.has(k)){stops.push({kind:"existing_saved_row",...saved.get(k)});continue;}
    const result=port({targets:[{r:rows.length,word}]}),r=result.rows[0];
    const ng=r.nonOverflow.map(s=>({word:s,witnesses:witness(word,s,0,0,false,0)}));
    const gr=r.overflow.map(s=>({word:s,outer:[s[0],0,1,c(s[0],0),1+d(s[0],0)],witnesses:witness(word.slice(1),s.slice(1),c(s[0],0),1,true,s[0])}));
    if([...ng,...gr].some(e=>!e.witnesses.length))throw Error("Missing local carry witness");
    rows.push({...r,carry_states:{nonOverflow:ng,overflow:gr},port_counts:result.counts});
    for(const q of r.predecessors){const z=key(q);if(!seen.has(z)){seen.add(z);queue.push(q);reach[z]={parent:k,word:q};}}
  }
  const by=new Map(rows.map(r=>[key(r.target),r])),color=new Map(),post=[],cycles=[];
  for(const start of by.keys()){
    if(color.get(start))continue;
    const stack=[{k:start,next:0}],active=[start],pos=new Map([[start,0]]);color.set(start,1);
    while(stack.length){
      const t=stack[stack.length-1],edges=by.get(t.k).predecessors;
      if(t.next>=edges.length){color.set(t.k,2);post.push(t.k);stack.pop();pos.delete(t.k);active.pop();continue;}
      const k=key(edges[t.next++]);if(!by.has(k))continue;
      if(!color.get(k)){color.set(k,1);pos.set(k,active.length);active.push(k);stack.push({k,next:0});}
      else if(color.get(k)===1&&cycles.length<32){const cs=active.slice(pos.get(k));cs.push(k);cycles.push(cs.map(x=>by.get(x).target));}
    }
  }
  const rank=new Map([...anchors].map(([k,a])=>[k,a.rank]));
  for(const k of post){const ps=by.get(k).predecessors.map(key);if(ps.every(p=>rank.has(p)))rank.set(k,ps.length?1+Math.max(...ps.map(p=>rank.get(p))):0);}
  const cycle_records=cycles.map(cycle=>{let k=key(cycle[0]);const path=[];while(k!==null){path.push(reach[k].word);k=reach[k].parent;}return{root_path:path.reverse(),cycle};});
  const frontier=queue.slice(head);
  return{schema:"p196-five-earlier-new-inverse-result-v1",status:frontier.length?"FRONTIER_RETAINED":cycles.length?"LOCAL_CYCLES_FOUND":"QUEUE_EXHAUSTED",roots:input.roots,rows,stops,frontier,discovery:queue,reach,cycles:cycle_records,cycle_capture_limit:32,root_ranks:input.roots.map(word=>({word,rank:rank.has(key(word))?rank.get(key(word)):null})),resolved_new_ranks:rows.filter(r=>rank.has(key(r.target))).map(r=>({word:r.target,rank:rank.get(key(r.target))})),counts:{new_expansions:rows.length,distinct_discovered:seen.size,terminal_stops:stops.length,frontier:frontier.length,parent_entries:rows.reduce((n,r)=>n+r.predecessors.length,0),port_calls:rows.length,noOverflowCalls:rows.reduce((n,r)=>n+r.port_counts.noOverflowCalls,0),overflowTailCalls:rows.reduce((n,r)=>n+r.port_counts.overflowTailCalls,0)},execution:{driver_entries:1,old_word_inverse_entries:0,lean_native_entries:0},qualification:"Prefix-local overapproximation only; any cycle is not an ordinary196 realization or global counterexample. Existing anchor certificates and saved rows are not recomputed."};
};
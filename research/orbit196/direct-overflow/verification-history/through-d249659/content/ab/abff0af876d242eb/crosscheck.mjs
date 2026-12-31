export function crosscheckFwd(I,graph,pruning){
 const checks=[],need=(ok,label,detail=null)=>{checks.push({label,passed:!!ok,detail});if(!ok)throw Error(label);};
 const textKeys=[...I.data000.matchAll(/\(\.node (\d+) (\d+)/g),...I.data001.matchAll(/\(\.node (\d+) (\d+)/g),...I.tree.matchAll(/\(\.node (\d+) (\d+)/g)].map(m=>Number(m[1])).sort((a,b)=>a-b);
 need(textKeys.length===4194&&new Set(textKeys).size===4194,"independent textual node extraction4194");
 need(JSON.stringify(textKeys)===JSON.stringify(graph.words.map(x=>x.key)),"text keys equal fully parsed BST keys");
 function direct(w,e){const[x,y,z]=w,l1=Math.floor(x/10),l2=Math.floor((y+l1)/10),h2=Math.floor((z+e)/10),h1=Math.floor((y+h2)/10),outer=Math.floor((x+h1)/10),a=x%10,b=(y+l1)%10,c=(z+l2)%10,p=(x+h1)%10,q=(y+h2)%10,r=(z+e)%10;return{word:outer===0?[a+p,b+q,c+r]:[a+1,b+p,c+q],outer};}
 const key=w=>6859+361*w[0]+19*w[1]+w[2],by=new Map(graph.words.map(r=>[r.key,r.word]));
 let mismatch=0;for(const edge of graph.edges){const out=direct(by.get(edge.from),edge.innerCarry);if(key(out.word)!==edge.to||out.outer!==edge.outerCarry)mismatch++;}
 need(mismatch===0,"all8388 edges match independent explicit three-cell equations",{edges:graph.edges.length,mismatch});
 function queuePrune(seedWords){
  const all=graph.words.map(x=>x.key),incoming=new Map(all.map(k=>[k,0])),out=new Map(all.map(k=>[k,[]]));
  for(const e of graph.edges){incoming.set(e.to,incoming.get(e.to)+1);out.get(e.from).push(e.to);}
  const removed=new Set(seedWords.map(key)),queue=[...removed],initial=key(I.initial);
  for(const k of all)if(k!==initial&&!removed.has(k)&&incoming.get(k)===0){removed.add(k);queue.push(k);}
  for(let i=0;i<queue.length;i++)for(const v of out.get(queue[i])){incoming.set(v,incoming.get(v)-1);if(v!==initial&&!removed.has(v)&&incoming.get(v)===0){removed.add(v);queue.push(v);}}
  return[...removed].sort((a,b)=>a-b);
 }
 for(const[label,stage]of [["new_only",pruning.new_only],["combined",pruning.combined]])need(JSON.stringify(queuePrune(stage.seeds))===JSON.stringify(stage.removed.map(x=>x.key).sort((a,b)=>a-b)),"independent queue deletion equals synchronous rounds "+label);
 need(pruning.new_only.removed_count===3&&pruning.combined.removed_count===10,"exact3/10 deletion totals");
 need(pruning.new_only.protectedInitial.retained&&pruning.combined.protectedInitial.retained,"initial retained in both fixed points");
 const absent=graph.requests.filter(x=>x.rank===null);need(absent.length===8,"eight requested absent triples");
 const alive=graph.requests.filter(x=>x.rank!==null);need(alive.length===7,"seven requested present triples");
 for(const stage of [pruning.watch_new_only,pruning.watch_combined])need(stage.slice(0,4).every(x=>!x.removed),"both entrances and their direct predecessors survive");
 return{schema:"p196.fwdw3-independent-implementation-crosscheck.v1",checks,check_count:checks.length,failure_count:checks.filter(x=>!x.passed).length,qualification:"Two independent implementations were written/executed by the same reviewer; no separate-agent peer or Lean certificate acceptance is claimed.",native_actions:0};
}

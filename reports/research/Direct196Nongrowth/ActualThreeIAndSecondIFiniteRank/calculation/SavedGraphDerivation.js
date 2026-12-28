return function(input) {
 const key=w=>w.join(","), width=w=>w.length===5&&((w[0]!==w[4]||w[1]!==w[3]||w[2]%2!==0)&&(w[1]!==w[4]||w[2]!==w[3]));
 const rows=new Map(),ranks=new Map(),initial=new Set(),sharedDone=new Set(input.shared.targets.map(key)),sharedFront=new Set(input.shared.frontier.map(key));
 for(const r of input.oldRanks){const k=key(r.word),old=ranks.get(k);if(!old||r.rank<old.rank)ranks.set(k,{...r,existing:true});initial.add(k);}
 for(const r of input.rows){const k=key(r.target);if(rows.has(k))throw Error("Repeated saved target "+k);rows.set(k,r);}
 let changed=true;while(changed){changed=false;for(const[k,row]of rows){if(ranks.has(k)||!width(row.target)||!row.predecessors.every(w=>ranks.has(key(w))))continue;const rank=row.predecessors.length?1+Math.max(...row.predecessors.map(w=>ranks.get(key(w)).rank)):0;ranks.set(k,{word:row.target,rank,parents:row.predecessors,source:row.source,existing:false});changed=true;}}
 const newRanks=[...ranks.entries()].filter(([k])=>!initial.has(k)).map(([,v])=>v),closed=input.roots.filter(w=>ranks.has(key(w))).map(w=>({word:w,rank:ranks.get(key(w)).rank})),open=input.roots.filter(w=>!ranks.has(key(w)));
 const unique=new Map(),paths=[];
 for(const root of open){const visited=new Set(),frontier=new Map(),cycles=[],closedBranches=[],shared=[];
 function walk(w,path){const k=key(w);if(ranks.has(k)){closedBranches.push({word:w,rank:ranks.get(k).rank});return;}const at=path.findIndex(x=>key(x)===k);if(at>=0){cycles.push([...path.slice(at),w]);return;}if(visited.has(k))return;visited.add(k);if(!rows.has(k)){frontier.set(k,w);unique.set(k,w);if(sharedDone.has(k)||sharedFront.has(k))shared.push({word:w,computed:sharedDone.has(k),frontier:sharedFront.has(k)});return;}for(const q of rows.get(k).predecessors)walk(q,[...path,w]);}
 walk(root,[]);paths.push({root,visited:[...visited],frontier:[...frontier.values()],cycles,closedBranches,shared});}
 return{schema:"saved-prefix-graph-rank-and-frontier-v1",status:"COMPUTATIONAL_ONLY_NO_NATIVE",newRanks,closed,open,paths,uniqueFrontier:[...unique.values()],shortWidthConflicts:input.rows.filter(r=>!width(r.target)).map(r=>r.target),rows:rows.size,inverseExecutions:0,graphDerivations:1};
};

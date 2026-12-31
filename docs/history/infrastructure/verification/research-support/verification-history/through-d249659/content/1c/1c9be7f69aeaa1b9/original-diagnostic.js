function predecessorProfiles(target) {
 const carry=(x,c)=>Math.floor((x+c)/10), digit=(x,c)=>(x+c)%10;
 const out=[];
 for(const mode of [0,1]) {
  function walk(i,source,low,upper) {
   if(i===target.length){out.push({mode:mode===0?"NG":"G",source,low,upper});return;}
   for(let x=i===0?1:0;x<=18;x++)for(let nextUpper=0;nextUpper<=1;nextUpper++){
    if(carry(x,nextUpper)!==upper[i])continue;
    let emitted;
    if(mode===0)emitted=digit(x,low[i])+digit(x,nextUpper);
    else if(i===0)emitted=1+digit(x,0);
    else emitted=digit(x,low[i])+digit(source[i-1],upper[i]);
    if(emitted!==target[i])continue;
    walk(i+1,[...source,x],[...low,carry(x,low[i])],[...upper,nextUpper]);
   }
  }
  walk(0,[],[0],[mode]);
 }
 return {target,rows:out,unique_sources:[...new Map(out.map(x=>[x.mode+":"+x.source.join(","),{mode:x.mode,source:x.source}])).values()]};
}
const start=I.root, key=a=>a.join(","), memo=new Map(), queue=[{v:start,depth:0}], seen=new Set([key(start)]), visits=[];
let exhausted=false;
while(queue.length){
 const {v,depth}=queue.shift(), k=key(v);
 if(depth>=I.max_depth){visits.push({key:k,depth,status:"DEPTH_FRONTIER"});continue;}
 if(memo.size>=I.max_nodes){visits.push({key:k,depth,status:"NODE_FRONTIER"});exhausted=true;continue;}
 const p=predecessorProfiles(v);memo.set(k,p);visits.push({key:k,depth,status:"EXPANDED"});
 for(const s of p.unique_sources){const n=key(s.source);if(!seen.has(n)){seen.add(n);queue.push({v:s.source,depth:depth+1});}}
}
const color=new Map(), stack=[], backEdges=[];
function dfs(k){color.set(k,1);stack.push(k);for(const e of memo.get(k)?.unique_sources||[]){const n=key(e.source);if(!memo.has(n))continue;if(color.get(n)===1)backEdges.push({from:k,to:n,cycle:stack.slice(stack.indexOf(n)).concat(n)});else if(!color.has(n))dfs(n);}stack.pop();color.set(k,2);}
for(const k of memo.keys())if(!color.has(k))dfs(k);
return{schema:"p196.high1617139.bounded-original-equation-graph.v1",status:"COMPUTATIONAL_LOCAL_SUPERSET_ONLY",input:I,expanded:memo.size,discovered:seen.size,dead_ends:[...memo].filter(([k,p])=>p.rows.length===0).map(([k])=>k),frontier:visits.filter(x=>x.status!=="EXPANDED"),back_edges:backEdges,profiles:[...memo].map(([k,p])=>({key:k,...p})),no_width_symmetry:true,no_actual_occurrence_claim:true,native_actions:0};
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
const encode=p=>6859+361*p[0]+19*p[1]+p[2],allow=new Set(I.existing_keys),key=p=>p.join(",");
const M=new Map(I.cached_nodes.map(n=>[n.key,n])),queue=I.cached_nodes.filter(n=>n.status==="BOUNDARY").map(n=>({head:n.key.split(",").map(Number),depth:n.depth}));
let additional=0,pruned=0,hitLimit=false;
for(let at=0;at<queue.length;at++){
 const z=queue[at],k=key(z.head);if(M.get(k)?.status==="EXPANDED")continue;
 if(additional>=I.max_additional){hitLimit=true;break;}
 const p=predecessorProfiles(z.head),edges=[];
 for(const s of p.unique_sources){if(!allow.has(encode(s.source))){pruned++;continue;}
  const sk=key(s.source);edges.push({mode:s.mode,source:s.source,witness:p.rows.find(x=>x.mode===s.mode&&key(x.source)===sk)});
  if(!M.has(sk)){M.set(sk,{key:sk,depth:z.depth+1,status:"BOUNDARY",edges:[]});queue.push({head:s.source,depth:z.depth+1});}
 }
 M.set(k,{key:k,depth:z.depth,status:"EXPANDED",raw_profile_count:p.rows.length,edges});additional++;
}
const color=new Map(),cycles=[];
for(const n of M.values()){if(color.has(n.key))continue;const st=[{k:n.key,i:0}],path=[n.key];color.set(n.key,1);
 while(st.length){const f=st[st.length-1],a=M.get(f.k);
  if(f.i>=a.edges.length){color.set(f.k,2);st.pop();path.pop();continue;}
  const k=key(a.edges[f.i++].source);if(!M.has(k))continue;
  if(color.get(k)===1){if(cycles.length<10)cycles.push(path.slice(path.indexOf(k)).concat(k));}
  else if(!color.has(k)){color.set(k,1);st.push({k,i:0});path.push(k);}
 }
}
return{schema:"p196.high1617139.filtered-graph-continuation.v1",status:"COMPUTATIONAL_ONLY_NO_ACTUAL_EXCLUSION",cached_expanded:I.cached_nodes.filter(n=>n.status==="EXPANDED").length,additional_expanded:additional,expanded:[...M.values()].filter(n=>n.status==="EXPANDED").length,boundaries:[...M.values()].filter(n=>n.status==="BOUNDARY").length,new_pruned_edges:pruned,hit_limit:hitLimit,cycles,nodes:[...M.values()],scope:"Reuses the previous5000 local profiles without recalculation; existing4194 membership only, all pruning requires predecessor time>=100; no width symmetry imposed.",native_actions:0};
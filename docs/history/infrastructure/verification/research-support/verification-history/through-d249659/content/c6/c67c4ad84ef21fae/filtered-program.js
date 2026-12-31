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
const code3=p=>6859+361*p[0]+19*p[1]+p[2], allowed=new Set(I.existing_keys), key=p=>p.join(",");
const todo=[{head:I.root,depth:0}],seen=new Set([key(I.root)]),nodes=[],pruned=[];
for(let at=0;at<todo.length;at++){
 const z=todo[at],k=key(z.head);
 if(z.depth>=I.max_depth||nodes.length>=I.max_nodes){nodes.push({key:k,depth:z.depth,status:"BOUNDARY",edges:[]});continue;}
 const all=predecessorProfiles(z.head),edges=[];
 for(const e of all.unique_sources){
  const sk=key(e.source),member=allowed.has(code3(e.source));
  if(!member){pruned.push({from:k,mode:e.mode,source:e.source,existing_three_key:code3(e.source),qualification:"ONLY_IF_PREDECESSOR_TIME_AT_LEAST100"});continue;}
  const witness=all.rows.find(x=>x.mode===e.mode&&key(x.source)===sk);
  edges.push({...e,witness});
  if(!seen.has(sk)){seen.add(sk);todo.push({head:e.source,depth:z.depth+1});}
 }
 nodes.push({key:k,depth:z.depth,status:"EXPANDED",raw_profile_count:all.rows.length,edges});
}
const M=new Map(nodes.map(n=>[n.key,n])),color=new Map(),cycles=[];
for(const node of nodes){if(color.has(node.key))continue;
 const stack=[{key:node.key,i:0}],path=[node.key];color.set(node.key,1);
 while(stack.length){const f=stack[stack.length-1],n=M.get(f.key);
  if(f.i>=n.edges.length){color.set(f.key,2);stack.pop();path.pop();continue;}
  const k=key(n.edges[f.i++].source);if(!M.has(k))continue;
  if(color.get(k)===1){if(cycles.length<20)cycles.push(path.slice(path.indexOf(k)).concat(k));}
  else if(!color.has(k)){color.set(k,1);stack.push({key:k,i:0});path.push(k);}
 }
}
return{schema:"p196.high1617139.existing4194-filtered-diagnostic.v1",status:"COMPUTATIONAL_ONLY_NO_ACTUAL_EXCLUSION",root:I.root,limits:{max_depth:I.max_depth,max_nodes:I.max_nodes},existing_data_keys:I.existing_keys.length,expanded:nodes.filter(x=>x.status==="EXPANDED").length,boundaries:nodes.filter(x=>x.status==="BOUNDARY").length,pruned_edges:pruned,cycles,nodes,interpretation:"Existing membership prunes only predecessors at time>=100; source widths and earlier times are not established by this computation.",native_actions:0,new_4194_closure_proofs:0};
(async function resolveExactPaths(root,paths,getTree){
 const cache={},leaves={},missing=[];let queue=[{tree:root,prefix:"",paths}];
 while(queue.length){const results=await Promise.allSettled(queue.map(x=>getTree(x.tree)));const next=[];
 for(let i=0;i<results.length;i++){const r=results[i],q=queue[i];if(r.status==="rejected")throw r.reason;const node=r.value;cache[node.sha]=node;const grouped={};
  for(const path of q.paths){const rel=path.slice(q.prefix.length),parts=rel.split("/"),name=parts[0],row=node.tree.find(x=>x.path===name);if(!row){missing.push({path,missing_at:q.prefix+name,parent_tree:q.tree});continue;}if(parts.length===1){leaves[path]={...row,path};}else if(row.type!=="tree"){missing.push({path,blocked_at:q.prefix+name,entry:row,parent_tree:q.tree});}else{const key=q.prefix+name+"/";(grouped[key]??={tree:row.sha,prefix:key,paths:[]}).paths.push(path);}}
  next.push(...Object.values(grouped));
 }queue=next;
 }
 return {root,paths,leaves,missing,complete_trees:cache};
})
(async function resolvePinnedPaths(rows,root,T){
 const states=rows.map(row=>({row,tree:root,index:0,segments:row.path.split("/"),route:[]})),done=[];
 while(states.length){
  const hashes=[...new Set(states.map(s=>s.tree))],nodes={};
  const fetched=await Promise.allSettled(hashes.map(async sha=>[sha,await T.tree(sha)]));
  for(let i=0;i<fetched.length;i++){const r=fetched[i];if(r.status!=="fulfilled")throw r.reason;nodes[r.value[0]]=r.value[1];}
  for(let i=states.length-1;i>=0;i--){const s=states[i],name=s.segments[s.index],e=nodes[s.tree].tree.find(x=>x.path===name);s.route.push({tree:s.tree,name,entry:e||null});
   if(!e)throw Error("Missing inherited path "+s.row.path);
   if(s.index===s.segments.length-1){done.push({row:s.row,entry:e,route:s.route});states.splice(i,1);}
   else{if(e.type!=="tree")throw Error("Non-directory "+s.row.path);s.tree=e.sha;s.index++;}
  }
 }
 return done.sort((a,b)=>a.row.path.localeCompare(b.row.path));
})
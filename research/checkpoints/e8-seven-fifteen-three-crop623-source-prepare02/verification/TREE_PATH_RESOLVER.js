async function resolvePaths(root, paths) {
 const H=eval(load("RootRecoveryUtilitiesSource")),G=eval(load("RootGitObjectIntegrityUtilitiesSource"));
 let queue=paths.map(path=>({path,parts:path.split("/"),at:0,tree:root,chain:[]})),out={};
 while(queue.length){
  const ids=[...new Set(queue.map(x=>x.tree))],cache=load("prep3r02_Trees")??{};
  const rr=await Promise.allSettled(ids.filter(id=>!cache[id]).map(async id=>{
   const r=H.unwrap(await tools.mcp__codex_apps__github_fetch({url:"https://api.github.com/repos/taco-jpg/p196-algorithm/git/trees/"+id}));
   if(r.sha!==id||r.truncated||!Array.isArray(r.tree)||G.treeHash(r.tree)!==id)throw Error("Complete canonical tree "+id);
   return [id,r];
  }));
  for(const r of rr){if(r.status!=="fulfilled")throw r.reason;cache[r.value[0]]=r.value[1];}
  store("prep3r02_Trees",cache);
  const next=[];for(const q of queue){
   const tr=cache[q.tree],entry=tr.tree.find(e=>e.path===q.parts[q.at]),chain=[...q.chain,q.tree];
   if(!entry){out[q.path]={present:false,missing_component:q.parts.slice(0,q.at+1).join("/"),chain};continue;}
   if(q.at===q.parts.length-1){out[q.path]={present:true,entry:{mode:entry.mode,type:entry.type,sha:entry.sha,size:entry.size},chain};continue;}
   if(entry.type!=="tree")throw Error("Non-tree path component "+q.path);
   next.push({...q,at:q.at+1,tree:entry.sha,chain});
  }queue=next;
 }
 return out;
}

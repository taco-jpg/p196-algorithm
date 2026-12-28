async function resolveCompletePaths(root,paths,fresh=false){
 const tr=eval("("+load("pg_sixth03_tree_fn")+")"),nodes={},leaves={};
 const clean=e=>({path:e.path,mode:e.mode,type:e.type,sha:e.sha,...(e.size!==undefined?{size:e.size}:{})});
 let jobs=[{path:"",sha:root,remaining:paths}];
 while(jobs.length){const next=[];for(let off=0;off<jobs.length;off+=4){
  const results=await Promise.allSettled(jobs.slice(off,off+4).map(async j=>({j,tree:await tr(j.sha,fresh)})));
  for(const r of results){if(r.status!=="fulfilled")throw r.reason;const {j,tree}=r.value;
   nodes[j.path]={sha:j.sha,complete_metadata:tree};const groups={};
   for(const target of j.remaining){const rel=j.path?target.slice(j.path.length+1):target,name=rel.split("/")[0],entry=tree.tree.find(x=>x.path===name);
    if(!entry)throw Error("Unbound path "+target+" under "+j.path);
    if(!rel.includes("/"))leaves[target]={...clean(entry),path:target};
    else{if(entry.type!=="tree")throw Error("Non-tree ancestor "+target);(groups[name]??={path:j.path?j.path+"/"+name:name,sha:entry.sha,remaining:[]}).remaining.push(target);}
   }next.push(...Object.values(groups));
  }
 }jobs=next;}
 return {root,nodes,leaves};
}

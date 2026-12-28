async function predictOverlay(parent,files,getTree,G){
 const nodes=[];const rows=[...files],seen=new Set();
 for(const f of rows){if(seen.has(f.path))throw Error("duplicate overlay path");seen.add(f.path);if(!/^(?:blob|tree)$/.test(f.type||"blob"))throw Error("overlay kind");if((f.type||"blob")==="tree"&&(!f.subtree_identity_only||!f.authoritative_audit))throw Error("unaudited tree graft");}
 async function walk(path,sha,subset){
  const before=sha?(await getTree(sha)).tree:[],entries=new Map(before.map(e=>[e.path,{path:e.path,mode:e.mode,type:e.type,sha:e.sha}])),groups=new Map();
  for(const f of subset){const tail=path?f.path.slice(path.length+1):f.path,k=tail.indexOf("/");
   if(k<0){if(entries.has(tail))throw Error("not additive "+f.path);const type=f.type||"blob";entries.set(tail,{path:tail,mode:type==="tree"?"040000":"100644",type,sha:f.sha||f.git_blob});}
   else{const name=tail.slice(0,k);if(!groups.has(name))groups.set(name,[]);groups.get(name).push(f);}
  }
  for(const[name,fs]of groups){const old=entries.get(name);if(old&&old.type!=="tree")throw Error("not directory "+name);const next=await walk(path?path+"/"+name:name,old?.sha??null,fs);entries.set(name,{path:name,mode:"040000",type:"tree",sha:next});}
  const after=[...entries.values()].sort((a,b)=>a.path.localeCompare(b.path)),next=G.treeHash(after);nodes.push({path,before_sha:sha,after_sha:next,before_entries:before,after_entries:after});return next;
 }
 const tree=await walk("",parent.tree,rows);return{parent,tree,files:rows,nodes};
}

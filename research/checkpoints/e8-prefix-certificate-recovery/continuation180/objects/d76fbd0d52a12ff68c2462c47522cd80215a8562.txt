function planAdditiveCollector(parent,entries,baseNodes,G){
 const clean=e=>({path:e.path,mode:e.mode,type:e.type,sha:e.sha,...(e.type==="blob"?{size:e.size}:{})});
 const trie={children:{}};
 for(const e of entries){let q=trie;const ps=e.path.split("/");if(ps.some(x=>!x||x==="."||x===".."))throw Error("unsafe path");for(let i=0;i<ps.length;i++){const n=ps[i];if(i===ps.length-1){if(q.children[n])throw Error("duplicate or prefix leaf");q.children[n]={leaf:e};}else{q.children[n]??={children:{}};if(q.children[n].leaf)throw Error("leaf prefix");q=q.children[n];}}}
 const nodes=[];
 function descend(path,t,oldSha){
  const old=oldSha?baseNodes[oldSha]:null;if(oldSha&&(!old||old.sha!==oldSha||old.truncated!==false||G.treeHash(old.tree)!==oldSha))throw Error("missing complete base "+oldSha);
  const base=old?old.tree.map(clean):[],out=new Map(base.map(e=>[e.path,e]));
  for(const[name,child]of Object.entries(t.children)){
   const existing=out.get(name),childPath=path?path+"/"+name:name;
   if(child.leaf){if(existing)throw Error("non-additive leaf "+childPath);out.set(name,{...clean(child.leaf),path:name});}
   else{if(existing&&(existing.type!=="tree"||existing.mode!=="040000"))throw Error("non-tree parent "+childPath);const sha=descend(childPath,child,existing?.sha||null);out.set(name,{path:name,mode:"040000",type:"tree",sha});}
  }
  const es=[...out.values()].sort((a,b)=>{const x=a.path+(a.type==="tree"?"/":""),y=b.path+(b.type==="tree"?"/":"");return x<y?-1:x>y?1:0}),sha=G.treeHash(es);
  nodes.push({path,sha,entries:es,parent_sha:oldSha||null,parent_entries:base});return sha;
 }
 const root=descend("",trie,parent.tree);
 return{schema:"p196.q13-source02-first-collector-additive-tree-plan.v1",parent,entries,nodes,predicted_tree:root,additions:entries.length,overwrites:0,deletions:0,ref_actions:0,runtime_actions:0};
}
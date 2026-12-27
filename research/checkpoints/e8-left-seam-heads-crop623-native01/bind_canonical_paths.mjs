async function bindCanonicalPaths(rootTree, paths) {
 const tr=eval("("+load("pg_sixth03_tree_fn")+")");
 if(new Set(paths).size!==paths.length||paths.some(p=>p.startsWith("/")||p.split("/").some(s=>!s||s==="."||s==="..")))throw Error("invalid path list");
 const root={children:new Map()},nodes=[],results=[];
 for(const path of paths){let n=root;const bits=path.split("/");for(let i=0;i<bits.length;i++){const b=bits[i];if(!n.children.has(b))n.children.set(b,{children:new Map(),requested:[]});n=n.children.get(b);if(i===bits.length-1)n.requested.push(path);}}
 async function walk(node,path,sha,chain){
  const t=await tr(sha,true);const current={path,sha,complete_metadata:t};nodes.push(current);
  const nextChain=chain.concat([{path,tree:sha}]),entries=new Map(t.tree.map(e=>[e.path,e]));
  for(const [name,child] of node.children){const p=path?path+"/"+name:name,e=entries.get(name);
   if(!e){for(const req of collect(child))results.push({path:req,exists:false,missing_at:p,chain:nextChain});continue;}
   for(const req of child.requested)results.push({path:req,exists:true,entry:e,chain:nextChain});
   if(child.children.size){if(e.type!=="tree")throw Error("non-directory "+p);await walk(child,p,e.sha,nextChain);}
  }
 }
 function collect(n){return n.requested.concat(...[...n.children.values()].map(collect));}
 await walk(root,"",rootTree,[]);
 if(results.length!==paths.length)throw Error("incomplete resolution");
 return {schema:"p196.complete-canonical-selected-path-binding.v1",root_tree:rootTree,paths:results.sort((a,b)=>a.path.localeCompare(b.path)),nodes:nodes.sort((a,b)=>a.path.localeCompare(b.path)),path_count:paths.length,missing:results.filter(r=>!r.exists).length,opaque_body_reads:0,full_text_reads:0};
}

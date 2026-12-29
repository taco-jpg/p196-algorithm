return async function(H,R,base,operations){
 const trie={children:new Map()},raw_pairs=[],boundaries=[];
 const same=(a,b)=>a===null&&b===null||!!(a&&b&&["mode","type","sha","size"].every(k=>a[k]===b[k]));
 const tuple=e=>e?{path:e.path,mode:e.mode,type:e.type,sha:e.sha,...(e.type==="blob"?{size:e.size}:{})}:null;
 for(const op of operations){if(!op.path||op.path.startsWith("/")||op.path.split("/").some(x=>!x||x==="."||x===".."))throw Error("Unsafe path");let n=trie;for(const p of op.path.split("/")){if(n.op)throw Error("File/dir collision");if(!n.children.has(p))n.children.set(p,{children:new Map()});n=n.children.get(p);}if(n.op||n.children.size)throw Error("Duplicate op");n.op=op;}
 async function visit(sha,node,path){
  const original=sha?(await R.get("tree",sha)).parsed.tree.map(tuple):[],before=new Map(original.map(e=>[e.path,e])),after=new Map(before);
  for(const [name,child] of node.children){const old=before.get(name)||null,p=path?path+"/"+name:name;
   if(child.op){const op=child.op,expected=op.before?{path:name,mode:op.before.mode,type:"blob",sha:op.before.git_blob,size:op.before.bytes}:null;if(!same(old,expected))throw Error("Physical preimage differs "+p);if(op.kind==="ADD"&&old)throw Error("Addition collision");if(op.after)after.set(name,{path:name,mode:op.after.mode,type:"blob",sha:op.after.git_blob,size:op.after.bytes});else after.delete(name);
   }else{if(old&&old.type!=="tree")throw Error("Non-directory");const next=await visit(old?.sha||null,child,p);after.set(name,{path:name,mode:"040000",type:"tree",sha:next});}
  }
  const entries=[...after.values()],computed=R.treeHash(entries);if(sha&&R.treeHash(original)!==sha)throw Error("Before tree");for(const e of original){const a=after.get(e.path);if(a&&same(e,a))boundaries.push({path:path?path+"/"+e.path:e.path,entry:e});}
  raw_pairs.push({path,before:sha,after:computed,before_entries:original,after_entries:entries});return computed;
 }
 const result=await visit(base,trie,"");
 for(const pair of raw_pairs){if(pair.before&&R.treeHash(pair.before_entries)!==pair.before)throw Error("Inverse preimage");if(R.treeHash(pair.after_entries)!==pair.after)throw Error("After hash");}
 return {schema:"p196-finite-typed-overlay-v1",before_tree:base,after_tree:result,operations,raw_pairs,unchanged_boundaries:boundaries,inverse:{restores_tree:base,operations:operations.slice().reverse().map(x=>({path:x.path,kind:x.kind==="ADD"?"DELETE":x.kind==="DELETE"?"ADD":"MODIFY",before:x.after,after:x.before})),raw_pairs:raw_pairs.slice().reverse().map(x=>({path:x.path,before:x.after,after:x.before,before_entries:x.after_entries,after_entries:x.before_entries}))},actual_commit:null,actual_trees_created:false};
}
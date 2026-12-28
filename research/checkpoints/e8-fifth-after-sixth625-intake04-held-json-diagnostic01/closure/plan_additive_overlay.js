(async function planAdditiveOverlay(baseTree,additions,fetchTree,G){
 const root={children:new Map()};
 for(const a of additions){const parts=a.path.split("/");if(!parts.length||parts.some(p=>!p||p==="."||p===".."))throw Error("unsafe path");let node=root;for(let i=0;i<parts.length;i++){if(node.entry)throw Error("ancestor entry");if(!node.children.has(parts[i]))node.children.set(parts[i],{children:new Map()});node=node.children.get(parts[i]);if(i===parts.length-1){if(node.entry||node.children.size)throw Error("path collision");node.entry=a;}}}
 const nodes=[];
 async function build(prefix,oldSha,trie){
  const old=oldSha?(await fetchTree(oldSha)).tree.map(e=>({path:e.path,mode:e.mode,type:e.type,sha:e.sha})):[];const entries=old.map(x=>({...x}));
  for(const[name,child]of trie.children){const previous=entries.find(e=>e.path===name);if(child.entry){if(previous)throw Error("not additive "+prefix+"/"+name);const a=child.entry;entries.push({path:name,mode:a.mode,type:a.type,sha:a.sha});}else{if(previous&&previous.type!=="tree")throw Error("non-tree ancestor");const sha=await build(prefix?prefix+"/"+name:name,previous?.sha??null,child);if(previous)previous.sha=sha;else entries.push({path:name,mode:"040000",type:"tree",sha});}}
  entries.sort((a,b)=>(a.path+(a.type==="tree"?"/":"")).localeCompare(b.path+(b.type==="tree"?"/":""),"en",{sensitivity:"variant"}));
  const expected=G.treeHash(entries);if(expected===oldSha)throw Error("unchanged planned node");nodes.push({prefix,old_tree:oldSha,old_entries:old,entries,expected_tree:expected});return expected;
 }
 const tree=await build("",baseTree,root);return{schema:"p196.additive-full-canonical-plan.v1",base_tree:baseTree,expected_tree:tree,additions,nodes};
})
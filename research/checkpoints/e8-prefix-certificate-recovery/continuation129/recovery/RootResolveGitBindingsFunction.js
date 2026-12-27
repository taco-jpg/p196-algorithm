async function resolve(root, wanted, key) {
  const H=eval(load("RootRecoveryUtilitiesSource")),G=eval(load("RootGitObjectIntegrityUtilitiesSource"));
  const nodes={},bindings=[];let count=0;
  async function node(sha){
    if(nodes[sha])return nodes[sha];
    const raw=await tools.mcp__codex_apps__github_fetch({url:"https://api.github.com/repos/taco-jpg/p196-algorithm/git/trees/"+sha});
    const n=H.unwrap(raw);
    if(n.sha!==sha||n.truncated||G.treeHash(n.tree)!==sha)throw Error("noncanonical tree "+sha);
    nodes[sha]=n;count++;store(key+"PartialNodes",nodes);return n;
  }
  for(const w of wanted){
    const parts=w.path.split("/");let sha=root;const chain=[];let found;
    for(let i=0;i<parts.length;i++){
      const n=await node(sha);found=n.tree.find(e=>e.path===parts[i]);
      if(!found)throw Error("missing binding "+w.path);
      chain.push({tree:sha,component:parts[i],sha:found.sha,type:found.type,mode:found.mode});
      if(i+1<parts.length){if(found.type!=="tree"||found.mode!=="040000")throw Error("non-tree prefix "+w.path);sha=found.sha;}
    }
    if(w.git_blob&&found.sha!==w.git_blob)throw Error("blob binding "+w.path);
    if(w.bytes!==undefined&&found.size!==w.bytes)throw Error("byte binding "+w.path);
    if(w.type&&found.type!==w.type)throw Error("type binding "+w.path);
    if(w.mode&&found.mode!==w.mode)throw Error("mode binding "+w.path);
    if(w.git_blob&&(found.type!=="blob"||found.mode!=="100644"))throw Error("ordinary blob binding "+w.path);
    bindings.push({path:w.path,git_blob:found.sha,bytes:found.size,type:found.type,mode:found.mode,chain});count++;
  }
  const result={root,bindings,nodes,check_count:count};store(key,result);return result;
}
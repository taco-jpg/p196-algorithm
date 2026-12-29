async function read627CanonicalTree(role,sha){
 const F=eval(load("F627_helperSource")),policy=load("F627_ordinary_access_policy"),all=load("F627_parent_nodes")??{};
 if(all[sha]){F.assert(all[sha].sha===sha&&all[sha].truncated===false&&F.G.treeHash(all[sha].tree)===sha,"Cached complete tree mismatch");return all[sha];}
 F.assert(!policy.github_access_held&&!policy.prohibited_local_objects.includes(sha)&&!policy.unrelated_unknown_writes_no_get_no_recreate.includes(sha),"Ordinary tree access prohibited");
 const raw=await tools.mcp__codex_apps__github_fetch({url:"https://api.github.com/repos/taco-jpg/p196-algorithm/git/trees/"+sha});
 store("F627_tree_attempt_"+role,raw);
 const d=F.H.unwrap(raw);F.assert(d.sha===sha&&d.truncated===false&&F.G.treeHash(d.tree)===sha,"Complete tree mismatch: "+role);
 const latest=load("F627_parent_nodes")??{};latest[sha]=d;store("F627_parent_nodes",latest);return d;
}
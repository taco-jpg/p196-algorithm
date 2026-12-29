async function incremental(tools,store,load,U,put,H,J){
 const rk="R290",entries=load(rk+":entries");if(load(rk+":published"))throw Error("Already published");
 let p=load(rk+":treeProgress");while(p.completed<entries.length){
 const start=p.completed,end=Math.min(start+48,entries.length);
 const tree=U(await tools.mcp__codex_apps__github_create_tree({repository_full_name:"taco-jpg/p196-algorithm",base_tree_sha:p.tree,tree_elements:entries.slice(start,end)}));
 p={completed:end,tree:tree.sha,total:entries.length,batches:[...p.batches,{start,end,tree:tree.sha}]};store(rk+":treeProgress",p);notify({root290TreeEntries:end,total:entries.length,tree:tree.sha});
 }
 store(rk+":tree",{sha:p.tree});await put(rk+":treeProgressSeal",p,false,tools,store,load,H,J,U);
 const parent=load("N720:commit").sha,commit=U(await tools.mcp__codex_apps__github_create_commit({repository_full_name:"taco-jpg/p196-algorithm",parent_sha:parent,tree_sha:p.tree,message:"P196: Root290 publishes complete carry refinement and exact upper-origin graph"}));store(rk+":commit",commit);
 const ref=U(await tools.mcp__codex_apps__github_update_ref({repository_full_name:"taco-jpg/p196-algorithm",branch_name:"research/ffba-head7-current627-20261223",expected_sha:parent,sha:commit.sha,force:false}));store(rk+":published",ref);
 return {commit:commit.sha,tree:p.tree,files:entries.length,state:load(rk+":stateBlob"),index:load(rk+":indexBlob"),tree_batches:p.batches.length};
}
async function(key,entries,replacements,message,reviewKey,grafts){
 const review=load(reviewKey);if(!review||!/^ROOT_ADOPTED_/.test(review.status)||!review.checks.every(x=>x.pass===true))throw Error("closed Root control review required");
 const A=eval("("+load("Root190ExactChangeTreeAuditWithGraftsFunction")+")"),J=eval("("+load("Root188MetadataJSONFunction")+")"),parent=load("Root190CurrentBranchHead");
 const pred=await A({key,base_tree:load("Root190CurrentBranchTree"),entries,exact_replacements:replacements,exact_grafts:grafts});store(key+"Entries",entries);
 if(load(key+"TreeCreateRequested"))throw Error("activation already requested");store(key+"TreeCreateRequested",true);
 const tr=await tools.mcp__codex_apps__github_create_tree({repository_full_name:"taco-jpg/p196-algorithm",base_tree_sha:pred.base_tree,tree_elements:entries});store(key+"TreeCreateRaw",tr);
 const tree=J(tr).sha;if(tree!==pred.predicted_tree)throw Error("activation tree identity");store(key+"Tree",tree);
 const cache=load("Root190TreeMetadataCache")||{};for(const n of pred.nodes)cache[n.expected]=n.entries;store("Root190TreeMetadataCache",cache);
 store(key+"CommitCreateRequested",true);
 const cr=await tools.mcp__codex_apps__github_create_commit({repository_full_name:"taco-jpg/p196-algorithm",message,parent_sha:parent,tree_sha:tree});store(key+"CommitCreateRaw",cr);
 const commit=J(cr).sha;store(key+"Commit",commit);
 const check=J(await tools.mcp__codex_apps__github_fetch({url:"https://api.github.com/repos/taco-jpg/p196-algorithm/git/commits/"+commit}));
 if(check.tree.sha!==tree||check.parents.length!==1||check.parents[0].sha!==parent)throw Error("activation commit readback");store(key+"CommitReadbackVerified",true);store(key+"Parent",parent);
 store(key+"RefUpdateRequested",true);
 const rr=await tools.mcp__codex_apps__github_update_ref({repository_full_name:"taco-jpg/p196-algorithm",branch_name:"research/e8-prefix-certificate-recovery-continuation86",expected_sha:parent,force:false,sha:commit});store(key+"RefUpdateRaw",rr);J(rr);
 const ref=J(await tools.mcp__codex_apps__github_fetch({url:"https://api.github.com/repos/taco-jpg/p196-algorithm/git/ref/heads/research/e8-prefix-certificate-recovery-continuation86"}));
 if(ref.object.sha!==commit)throw Error("activation branch readback");store(key+"RefVerified",true);store("Root190CurrentBranchHead",commit);store("Root190CurrentBranchTree",tree);
 return{activation:commit,tree,parent,entries:entries.length,authorized_branch_readback:true};
}

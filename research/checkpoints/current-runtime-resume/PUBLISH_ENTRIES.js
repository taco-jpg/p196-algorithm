async function publishEntries(U,entries,message,key){
 const repo="taco-jpg/p196-algorithm",read=async url=>{const r=U(await tools.mcp__codex_apps__github_fetch({url}));return typeof r.content==="string"?JSON.parse(r.content):r;};
 const ref=await read("https://api.github.com/repos/"+repo+"/git/ref/heads/main"),parent=ref.object.sha,pc=await read("https://api.github.com/repos/"+repo+"/git/commits/"+parent);
 const t=U(await tools.mcp__codex_apps__github_create_tree({repository_full_name:repo,base_tree_sha:pc.tree.sha,tree_elements:entries}));
 const c=U(await tools.mcp__codex_apps__github_create_commit({repository_full_name:repo,parent_sha:parent,tree_sha:t.sha,message}));
 store(key,{parent,tree:t.sha,commit:c.sha,status:"COMMIT_CREATED_REF_NOT_YET_UPDATED",files:entries.length});
 const u=U(await tools.mcp__codex_apps__github_update_ref({repository_full_name:repo,branch_name:"main",expected_sha:parent,sha:c.sha,force:false}));
 const record={parent,tree:t.sha,commit:c.sha,status:u.success?"PUBLISHED":"REF_REJECTED_INSPECT_BEFORE_RETRY",files:entries.length};store(key,record);return record;
}

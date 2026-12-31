async function publishEntries(U,entries,message,key){
 const repo="taco-jpg/p196-algorithm",api="https://api.github.com/repos/"+repo,decode=r=>{r=U(r);return typeof r.content==="string"?JSON.parse(r.content):r;};
 const ref=decode(await tools.mcp__codex_apps__github_fetch({url:api+"/git/ref/heads/main"})),parent=ref.object.sha,commit=decode(await tools.mcp__codex_apps__github_fetch({url:api+"/git/commits/"+parent}));
 const tree=U(await tools.mcp__codex_apps__github_create_tree({repository_full_name:repo,base_tree_sha:commit.tree.sha,tree_elements:entries}));
 const child=U(await tools.mcp__codex_apps__github_create_commit({repository_full_name:repo,parent_sha:parent,tree_sha:tree.sha,message}));
 const result={parent,tree:tree.sha,commit:child.sha,status:"CANDIDATE_NOT_YET_PUBLISHED",files:entries.length};store(key,result);
 try{const move=U(await tools.mcp__codex_apps__github_update_ref({repository_full_name:repo,branch_name:"main",expected_sha:parent,sha:child.sha,force:false}));result.status=move.success?"PUBLISHED":"REF_REJECTED";}catch(e){result.status="REF_REJECTED_OR_UNCONFIRMED";result.error=String(e);}
 store(key,result);return result;
}
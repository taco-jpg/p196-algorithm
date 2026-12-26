async function activate(c){
 const H=eval(load("RootRecoveryUtilitiesSource")),repo="taco-jpg/p196-algorithm",t=JSON.stringify(c.report,null,2)+"\n";
 const b=H.unwrap(await tools.mcp__codex_apps__github_create_blob({repository_full_name:repo,content:t,encoding:"utf-8"})),pin={git_blob:b.sha,sha256:H.sha256(t),bytes:H.utf8(t).length};
 store(c.key+"RootReviewPin",pin);store(c.key+"RootReview",c.report);
 const br=await tools.mcp__codex_apps__github_fetch_blob({repository_full_name:repo,blob_sha:b.sha});if(br.structuredContent.content!==t)throw Error("root Git readback");
 const pg=await tools.mcp__codex_apps__chatgpt_space_create_page({title:c.title,idempotency_key:"p196-"+c.key+"-"+b.sha,initial_blocks:["# "+c.title,"```json\n"+JSON.stringify({path:"ROOT_REVIEW.json",text:t})+"\n```"]}),id=pg.structuredContent?.metadata?.page_id;if(!id)throw Error("Page identity");
 store(c.key+"RootLibraryPageId",id);
 const pr=await tools.mcp__codex_apps__chatgpt_space_read_page({page_id:id,view:"editing",include_content:true});let exact=false;
 for(const x of pr.structuredContent.content.blocks)for(const m of(x.markdown||"").matchAll(/```json\s*\n([\s\S]*?)\n```/g)){const v=JSON.parse(m[1]);if(v.path==="ROOT_REVIEW.json"&&v.text===t)exact=true;}
 if(!exact)throw Error("root Library readback");store(c.key+"RootLibraryExact",true);
 const rt=JSON.stringify({schema:"e8-root-review-library-custody-v1",page_id:id,root:pin,complete_readback_exact:true,sharing_changes:false},null,2)+"\n",rb=H.unwrap(await tools.mcp__codex_apps__github_create_blob({repository_full_name:repo,content:rt,encoding:"utf-8"}));
 store(c.key+"RootLibraryReceiptPin",{git_blob:rb.sha,sha256:H.sha256(rt),bytes:H.utf8(rt).length});
 const tr=H.unwrap(await tools.mcp__codex_apps__github_create_tree({repository_full_name:repo,base_tree_sha:c.candidate_tree,tree_elements:[{path:c.cp+"/ROOT_REVIEW.json",mode:"100644",type:"blob",sha:b.sha},{path:c.cp+"/ROOT_LIBRARY_CUSTODY.json",mode:"100644",type:"blob",sha:rb.sha},...(c.attachments||[])]}));store(c.key+"ExecutionTree",tr.sha);
 const verifiedTreeRaw=await tools.mcp__codex_apps__github_fetch({url:"https://api.github.com/repos/"+repo+"/git/trees/"+tr.sha});store(c.key+"ExecutionTreeReadbackRaw",verifiedTreeRaw);const verifiedTree=H.unwrap(verifiedTreeRaw);const G=eval(load("RootGitObjectIntegrityUtilitiesSource"));if(verifiedTree.sha!==tr.sha||verifiedTree.truncated||G.treeHash(verifiedTree.tree)!==tr.sha)throw Error("execution tree canonical readback");
 const rawCommit=await tools.mcp__codex_apps__github_create_commit({repository_full_name:repo,parent_sha:c.candidate,tree_sha:tr.sha,message:c.message});store(c.key+"ExecutionCommitRaw",rawCommit);const co=H.unwrap(rawCommit);store(c.key+"ExecutionCommit",co.sha);store(c.key+"ExecutionBranch",c.branch);
 let old;try{old=await tools.mcp__codex_apps__github_fetch({url:"https://api.github.com/repos/"+repo+"/git/ref/heads/"+c.branch});}catch(e){const message=String(e);if(!message.startsWith("Error: GitHub API error 404:"))throw e;old={isError:true,error:message};store(c.key+"FreshBranch404Observation",message);}if(!old.isError||!JSON.stringify(old).includes("404"))throw Error("fresh branch required");
 store(c.key+"BranchFreshBeforeActivation",true);
 const rawRef=await tools.mcp__codex_apps__github_create_branch({repository_full_name:repo,branch_name:c.branch,sha:co.sha});store(c.key+"ExecutionRefRaw",rawRef);const ref=H.unwrap(rawRef);store(c.key+"ExecutionRef",ref);
 return{head:co.sha,tree:tr.sha,branch:c.branch,root:pin,library:id};
}


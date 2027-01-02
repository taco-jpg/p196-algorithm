async function publishReviewedTreeAddition(label, entries, message, expectedHead) {
 const repo="taco-jpg/p196-algorithm", base="https://api.github.com/repos/"+repo;
 if(load(label+"_publication"))throw Error("Publication already completed");
 const cache=load("publication_tree_cache")||{};
 async function get(path){const response=await tools.mcp__codex_apps__github_fetch({url:base+path});if(response.isError)throw Error("Read failed "+path);return {response,data:JSON.parse(response.structuredContent.content)};}
 async function tree(sha){if(sha===null)return [];if(!cache[sha]){const r=await get("/git/trees/"+sha);if(r.data.truncated)throw Error("Truncated tree");cache[sha]=r.data;store("publication_tree_cache",cache);}return cache[sha].tree;}
 async function lookup(root,path){let s=root;const a=path.split("/");for(let i=0;i<a.length;i++){const e=(await tree(s)).find(x=>x.path===a[i]);if(!e)return null;if(i===a.length-1)return e;if(e.type!=="tree")throw Error("Non-tree ancestor");s=e.sha;}}
 const wanted=new Map(entries.map(e=>[e.path,e]));
 if(wanted.size!==entries.length||entries.length===0||entries.some(e=>e.mode!=="100644"||e.type!=="blob"||!/^[0-9a-f]{40}$/.test(e.sha)||e.path.startsWith("/")||e.path.split("/").some(y=>!y||y==="."||y==="..")))throw Error("Invalid additive entries");
 const ref=await get("/git/ref/heads/main"), parent=ref.data.object.sha, c=await get("/git/commits/"+parent);
 if(expectedHead&&parent!==expectedHead)throw Error("Expected head moved");
 for(const e of entries)if(await lookup(c.data.tree.sha,e.path))throw Error("Additive path exists "+e.path);
 const tr=await tools.mcp__codex_apps__github_create_tree({repository_full_name:repo,base_tree_sha:c.data.tree.sha,tree_elements:entries});store(label+"_tree_response",tr);
 if(tr.isError||!tr.structuredContent?.sha)throw Error("Tree creation failed");
 const seen=new Set();
 async function verify(oldSha,newSha,prefix){const old=await tree(oldSha),fresh=await tree(newSha),om=new Map(old.map(e=>[e.path,e])),nm=new Map(fresh.map(e=>[e.path,e]));for(const [name,o]of om)if(!nm.has(name))throw Error("Unexpected deletion "+prefix+name);
  for(const [name,n]of nm){const path=prefix+name,o=om.get(name);if(o&&o.sha===n.sha&&o.mode===n.mode&&o.type===n.type)continue;
   if(n.type==="tree"&&(!o||o.type==="tree")){if(n.mode!=="040000"||(o&&o.mode!==n.mode))throw Error("Tree mode changed");await verify(o?o.sha:null,n.sha,path+"/");}
   else {const w=wanted.get(path);if(o||!w||n.sha!==w.sha||n.type!==w.type||n.mode!==w.mode)throw Error("Unexpected leaf mutation "+path);seen.add(path);}
  }}
 await verify(c.data.tree.sha,tr.structuredContent.sha,"");
 if(seen.size!==entries.length||entries.some(e=>!seen.has(e.path)))throw Error("Incomplete exact additive diff");
 const cr=await tools.mcp__codex_apps__github_create_commit({repository_full_name:repo,parent_sha:parent,tree_sha:tr.structuredContent.sha,message});store(label+"_commit_response",cr);
 if(cr.isError||!cr.structuredContent?.sha)throw Error("Commit creation failed");
 const head=cr.structuredContent.sha, checked=await get("/git/commits/"+head);
 if(checked.data.sha!==head||checked.data.tree.sha!==tr.structuredContent.sha||checked.data.parents.length!==1||checked.data.parents[0].sha!==parent||checked.data.message!==message)throw Error("Commit differs");
 const args={repository_full_name:repo,branch_name:"main",sha:head,expected_sha:parent,force:false};store(label+"_ref_attempt",{arguments:args,entries,full_git_commit:checked.response});
 const response=await tools.mcp__codex_apps__github_update_ref(args);store(label+"_ref_response",response);
 if(response.isError||response.structuredContent?.success!==true)throw Error("Reference mutation not confirmed; inspect actual head before any new attempt");
 const result={head,parent,tree:tr.structuredContent.sha,entries,reference_arguments:args,original_ref_success:response,full_git_commit:checked.response,complete_recursive_tree_diff_verified:true};store(label+"_publication",result);return result;
}
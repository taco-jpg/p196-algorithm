async function publishReviewedAddition(label, entries, message, expectedHead) {
 const repo="taco-jpg/p196-algorithm",base="https://api.github.com/repos/"+repo;
 if(load(label+"_publication"))throw Error("Publication already completed");
 const cache=load("publication_tree_cache")||{};
 async function get(path){const response=await tools.mcp__codex_apps__github_fetch({url:base+path});if(response.isError)throw Error("GET failed "+path);return {response,data:JSON.parse(response.structuredContent.content)};}
 async function tree(sha){if(sha===null)return [];if(!cache[sha]){const r=await get("/git/trees/"+sha);if(r.data.truncated)throw Error("Truncated tree");cache[sha]=r.data;store("publication_tree_cache",cache);}return cache[sha].tree;}
 async function lookup(root,path){let s=root;const parts=path.split("/");for(let i=0;i<parts.length;i++){const e=(await tree(s)).find(x=>x.path===parts[i]);if(!e)return null;if(i===parts.length-1)return e;if(e.type!=="tree")throw Error("Non-tree ancestor");s=e.sha;}}
 const wanted=new Map(entries.map(x=>[x.path,x]));
 if(wanted.size!==entries.length||entries.some(x=>x.mode!=="100644"||x.type!=="blob"||!/^[0-9a-f]{40}$/.test(x.sha)||x.path.startsWith("/")||x.path.split("/").some(y=>!y||y==="."||y==="..")))throw Error("Invalid entries");
 const ref=await get("/git/ref/heads/main"),parent=ref.data.object.sha;
 if(expectedHead&&parent!==expectedHead)throw Error("Expected head moved before publication");
 const c=await get("/git/commits/"+parent);
 for(const e of entries)if(await lookup(c.data.tree.sha,e.path))throw Error("Existing additive path "+e.path);
 const tr=await tools.mcp__codex_apps__github_create_tree({repository_full_name:repo,base_tree_sha:c.data.tree.sha,tree_elements:entries});
 store(label+"_tree_response",tr);if(tr.isError||!tr.structuredContent?.sha)throw Error("Tree create failed");
 async function verify(oldSha,newSha,prefix){const old=await tree(oldSha),fresh=await tree(newSha),fm=new Map(fresh.map(x=>[x.path,x]));
 for(const e of old){const n=fm.get(e.path);if(!n)throw Error("Deleted sibling "+prefix+e.path);if(n.sha===e.sha&&n.mode===e.mode&&n.type===e.type){fm.delete(e.path);continue;}const p=prefix+e.path;if(e.type!=="tree"||n.type!=="tree"||!entries.some(x=>x.path.startsWith(p+"/")))throw Error("Changed sibling "+p);await verify(e.sha,n.sha,p+"/");fm.delete(e.path);}
 for(const n of fm.values()){const p=prefix+n.path;if(n.type==="tree"){if(!entries.some(x=>x.path.startsWith(p+"/")))throw Error("Unexpected tree");await verify(null,n.sha,p+"/");}else{const e=wanted.get(p);if(!e||n.sha!==e.sha||n.mode!==e.mode||n.type!==e.type)throw Error("Unexpected leaf "+p);}}}
 await verify(c.data.tree.sha,tr.structuredContent.sha,"");
 const cr=await tools.mcp__codex_apps__github_create_commit({repository_full_name:repo,message,parent_sha:parent,tree_sha:tr.structuredContent.sha});
 store(label+"_commit_response",cr);if(cr.isError||!cr.structuredContent?.sha)throw Error("Commit create failed");
 const head=cr.structuredContent.sha,full=await get("/commits/"+head);
 if(full.data.parents.length!==1||full.data.parents[0].sha!==parent||full.data.commit.tree.sha!==tr.structuredContent.sha||full.data.files.length!==entries.length||full.data.files.some(x=>x.status!=="added"||wanted.get(x.filename)?.sha!==x.sha))throw Error("Full commit validation failed");
 const args={repository_full_name:repo,branch_name:"main",sha:head,expected_sha:parent,force:false};
 store(label+"_ref_attempt",args);
 const ur=await tools.mcp__codex_apps__github_update_ref(args);store(label+"_ref_response",ur);
 if(ur.isError||ur.structuredContent?.success!==true)throw Error("CAS rejected or uncertain; inspect before retry");
 const p={head,parent,tree:tr.structuredContent.sha,entries,reference_arguments:args,original_ref_success:ur,full_commit:full.response};
 store(label+"_publication",p);return p;
}
async function publishReviewedTreeAddition(label, entries, message, expectedHead, prepareAtParent) {
 const repo="taco-jpg/p196-algorithm",base="https://api.github.com/repos/"+repo;
 if(load(label+"_publication"))throw Error("Publication already completed");
 if(load(label+"_ref_attempt"))throw Error("Prior ref attempt requires read-only reconciliation before retry");
 async function get(path){const r=await tools.mcp__codex_apps__github_fetch({url:base+path});if(r.isError)throw Error("Git read failed: "+path);return JSON.parse(r.structuredContent.content);}
 const cache=load("publication_tree_cache")||{};
 async function tree(sha){if(!sha)return [];if(!cache[sha]){const t=await get("/git/trees/"+sha);if(t.truncated||!Array.isArray(t.tree))throw Error("Incomplete Git tree");cache[sha]=t.tree;store("publication_tree_cache",cache);}return cache[sha];}
 async function lookup(root,path){let sha=root;const a=path.split("/");for(let i=0;i<a.length;i++){const e=(await tree(sha)).find(e=>e.path===a[i]);if(!e)return null;if(i===a.length-1)return e;if(e.type!=="tree")throw Error("Intermediate path is not a tree");sha=e.sha;}throw Error("Empty path");}
 function validate(es){const paths=new Set();for(const e of es){if(!e||e.type!=="blob"||e.mode!=="100644"||typeof e.path!=="string"||!e.path||e.path.startsWith("/")||e.path.split("/").some(p=>!p||p==="."||p==="..")||!/^[0-9a-f]{40}$/.test(e.sha)||paths.has(e.path))throw Error("Invalid or duplicate additive leaf");paths.add(e.path);}if(!es.length)throw Error("Empty publication");}
 validate(entries);
 const ref=await get("/git/ref/heads/main"),parent=ref.object.sha;
 if(expectedHead&&parent!==expectedHead)throw Error("Requested parent differs");
 const parentCommit=await get("/git/commits/"+parent),oldTree=parentCommit.tree.sha;
 for(const e of entries)if(await lookup(oldTree,e.path))throw Error("Destination already exists: "+e.path);
 if(prepareAtParent)await prepareAtParent(parent,entries);
 validate(entries);
 for(const e of entries)if(await lookup(oldTree,e.path))throw Error("Prepared destination already exists: "+e.path);
 const madeTree=await tools.mcp__codex_apps__github_create_tree({repository_full_name:repo,base_tree_sha:oldTree,tree_elements:entries});
 if(madeTree.isError||!/^[0-9a-f]{40}$/.test(madeTree.structuredContent?.sha||""))throw Error("Tree creation did not return a Git identity");
 const newTree=madeTree.structuredContent.sha,changes=[];
 async function diff(a,b,prefix){if(a===b)return;const at=await tree(a),bt=await tree(b),bm=new Map(bt.map(e=>[e.path,e]));for(const x of at){const y=bm.get(x.path);if(!y)throw Error("Publication would delete "+prefix+x.path);bm.delete(x.path);if(x.mode!==y.mode||x.type!==y.type)throw Error("Publication would change an existing type or mode");if(x.sha===y.sha)continue;if(x.type!=="tree")throw Error("Publication would replace "+prefix+x.path);await diff(x.sha,y.sha,prefix+x.path+"/");}for(const y of bm.values()){if(y.type==="tree")await diff(null,y.sha,prefix+y.path+"/");else if(y.type==="blob")changes.push({path:prefix+y.path,mode:y.mode,type:y.type,sha:y.sha});else throw Error("Unexpected added Git entry type");}}
 await diff(oldTree,newTree,"");
 const canon=es=>JSON.stringify(es.map(e=>({path:e.path,mode:e.mode,type:e.type,sha:e.sha})).sort((a,b)=>a.path.localeCompare(b.path)));
 if(canon(changes)!==canon(entries))throw Error("Complete recursive Git diff differs from reviewed additions");
 const madeCommit=await tools.mcp__codex_apps__github_create_commit({repository_full_name:repo,parent_sha:parent,tree_sha:newTree,message});
 if(madeCommit.isError||!/^[0-9a-f]{40}$/.test(madeCommit.structuredContent?.sha||""))throw Error("Commit creation failed");
 const head=madeCommit.structuredContent.sha,commit=await get("/git/commits/"+head);
 if(commit.sha!==head||commit.tree.sha!==newTree||commit.parents.length!==1||commit.parents[0].sha!==parent||commit.message!==message)throw Error("Full creation commit readback differs");
 const args={repository_full_name:repo,branch_name:"main",sha:head,expected_sha:parent,force:false};
 store(label+"_ref_attempt",{head,parent,tree:newTree,entries,arguments:args,complete_recursive_tree_diff_verified:true});
 const response=await tools.mcp__codex_apps__github_update_ref(args);store(label+"_ref_response",response);
 if(response.isError||response.structuredContent?.success!==true)throw Error("Ref update not confirmed; inspect current ref and attempted commit before any retry");
 const live=(await get("/git/ref/heads/main")).object.sha;
 if(live!==head){const relation=await get("/compare/"+head+"..."+live);if(!["ahead","identical"].includes(relation.status)||relation.behind_by!==0)throw Error("Published commit reachability not confirmed");}
 const result={head,parent,tree:newTree,entries,complete_recursive_tree_diff_verified:true,original_ref_success:response,live_ref_verified:live};
 store(label+"_publication",result);return{head,parent,files:entries.length,complete_recursive_tree_diff_verified:true};
}
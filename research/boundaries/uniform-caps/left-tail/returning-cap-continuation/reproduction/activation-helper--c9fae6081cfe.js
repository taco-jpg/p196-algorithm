async function activateNext3Repair01(){
 const repo="taco-jpg/p196-algorithm",base="https://api.github.com/repos/"+repo,cache=load("publish_tree_cache")||{};
 const H=new Function(load("identity_helper").raw+";return {fileIdentity,gitBlobSha};")(),save=new Function("tools","store","H","repo",load("save_code")+";return save;")(tools,store,H,repo);
 async function get(s){const r=await tools.mcp__codex_apps__github_fetch({url:base+s});if(r.isError)throw Error(JSON.stringify(r));return{response:r,data:JSON.parse(r.structuredContent.content)};}
 async function tree(sha){if(cache[sha])return cache[sha];const q=(await get("/git/trees/"+sha)).data;if(q.truncated)throw Error("Truncated tree");cache[sha]=q;store("publish_tree_cache",cache);return q;}
 const expected=load("cp131_entries"),trie={};for(const e of expected){let n=trie;const parts=e.path.split("/");for(let i=0;i<parts.length;i++)if(i===parts.length-1)n[parts[i]]={$leaf:e};else n=n[parts[i]]??(n[parts[i]]={});}
 async function verify(sha,tr){let count=0;const d=await tree(sha);for(const[k,v]of Object.entries(tr)){const e=d.tree.find(x=>x.path===k);if(v.$leaf){if(!e||e.sha!==v.$leaf.sha||e.type!=="blob"||e.mode!=="100644")throw Error("Static stage mismatch "+v.$leaf.path);count++;}else{if(!e||e.type!=="tree")throw Error("Missing stage parent");count+=await verify(e.sha,v);}}return count;}
 const path=load("next3r_final_index").data.prefix+"/ACTIVATE.json";
 for(let attempt=1;attempt<=3;attempt++){
 const head=(await get("/git/ref/heads/main")).data.object.sha,pc=(await get("/git/commits/"+head)).data;
 const count=await verify(pc.tree.sha,trie);if(count!==expected.length)throw Error("Static count mismatch");
 let sub=pc.tree.sha;for(const k of path.split("/").slice(0,-1)){const e=(await tree(sub)).tree.find(x=>x.path===k);if(!e||e.type!=="tree")throw Error("Missing activation parent");sub=e.sha;}if((await tree(sub)).tree.some(x=>x.path==="ACTIVATE.json"))throw Error("ACTIVATE already exists; inspect original outcome");
 const data=JSON.parse(load("next3r_leaf_ACTIVATE.template.json").raw);data.manifest=load("next3r_frozen").identity;data.staging_commit=head;data.qualification="Root exact once-only activation after distinct control; frozen3 sources and unchanged original histories.";
 const blob=await save("next3r_activate_candidate_"+attempt,data),entry={path,mode:"100644",type:"blob",sha:blob.identity.git_blob};
 const tr=await tools.mcp__codex_apps__github_create_tree({repository_full_name:repo,base_tree_sha:pc.tree.sha,tree_elements:[entry]});if(tr.isError)throw Error(JSON.stringify(tr));
 const cr=await tools.mcp__codex_apps__github_create_commit({repository_full_name:repo,parent_sha:head,tree_sha:tr.structuredContent.sha,message:"P196: activate preflight repair01 with exact full-hash three-source reservation once"});if(cr.isError)throw Error(JSON.stringify(cr));const sha=cr.structuredContent.sha;
 const full=await get("/commits/"+sha),d=full.data;if(d.parents.length!==1||d.parents[0].sha!==head||d.files.length!==1||d.files[0].filename!==path||d.files[0].status!=="added"||d.files[0].sha!==blob.identity.git_blob)throw Error("Not sole ACTIVATE child");
 const pending={head:sha,parent:head,path,raw:blob.raw,identity:blob.identity,data,full_commit_response:full.response,attempt};store("next3r_activation_pending",pending);
 const owner=await get("/issues/comments/8211901373"),frozen=load("next3r_frozen");if(!owner.data.body.includes(frozen.data.claim_marker)||!owner.data.body.includes(frozen.identity.git_blob))throw Error("Exact live full-hash reservation absent before ACTIVATE");pending.pre_activation_owner=owner;store("next3r_activation_pending",pending);
 const request={repository_full_name:repo,branch_name:"main",expected_sha:head,sha,force:false},response=await tools.mcp__codex_apps__github_update_ref(request);store("next3r_activation_ref_"+attempt,{request,response});
 if(response.isError||response.structuredContent?.success!==true){const message=JSON.stringify(response);if(/401|403|429|permission|forbidden|rate limit/i.test(message))throw Error("Activation denied "+message);const now=(await get("/git/ref/heads/main")).data.object.sha;if(now===head||now===sha)throw Error("Ambiguous original activation result");continue;}
 pending.original_ref_success={request,response};store("next3r_activation",pending);return{head:sha,parent:head,identity:blob.identity,attempt,staged_files_verified:count};
 }throw Error("Concurrent main races; no ACTIVATE publication succeeded");
}
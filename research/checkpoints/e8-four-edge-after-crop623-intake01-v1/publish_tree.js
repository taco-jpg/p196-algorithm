async function publishFour(files,alias,parent,baseTree,message,key){
 const H=eval(load("RootRecoveryUtilitiesSource")),G=eval(load("RootGitObjectIntegrityUtilitiesSource")),tr=eval("("+load("pg_sixth03_tree_fn")+")");
 const entries=a=>a.map(({path,mode,type,sha})=>({path,mode,type,sha})).sort((x,y)=>{const a=x.path+(x.type==="tree"?"/":""),b=y.path+(y.type==="tree"?"/":"");return a<b?-1:a>b?1:0;});
 const trie={children:{}};for(const f of [...files,...(alias?[alias]:[])]){let n=trie;for(const p of f.path.split("/")){n.children[p]??={children:{}};n=n.children[p];}if(n.leaf)throw Error("duplicate");n.leaf=f;}
 const nodes=[];async function walk(n,oldSha,path){const old=oldSha?await tr(oldSha):null,em=new Map((old?.tree||[]).map(x=>[x.path,x]));
 for(const[name,ch]of Object.entries(n.children)){const prev=em.get(name);if(ch.leaf){if(prev)throw Error("overwrite "+ch.leaf.path);em.set(name,{path:name,mode:ch.leaf.type==="tree"?"040000":"100644",type:ch.leaf.type==="tree"?"tree":"blob",sha:ch.leaf.type==="tree"?ch.leaf.sha:ch.leaf.pin.git_blob});}else{if(prev&&prev.type!=="tree")throw Error("collision");const next=await walk(ch,prev?.sha||null,path?path+"/"+name:name);em.set(name,{path:name,mode:"040000",type:"tree",sha:next});}}
 const expected=entries([...em.values()]),sha=G.treeHash(expected);store(key+"_pending_node_"+nodes.length,{path,sha,expected});
 const c=H.unwrap(await tools.mcp__codex_apps__github_create_tree({repository_full_name:"taco-jpg/p196-algorithm",tree_elements:expected}));if(c.sha!==sha)throw Error("createTree");
 const fresh=await tr(sha,true);if(JSON.stringify(entries(fresh.tree))!==JSON.stringify(expected))throw Error("freshTree");
 nodes.push({path,before_sha:oldSha,before_entries:entries(old?.tree||[]),sha,expected_entries:expected,fresh_complete_metadata:fresh});store(key+"_nodes",nodes);return sha;}
 const root=await walk(trie,baseTree,"");store(key+"_tree_complete",{tree:root,parent,parent_tree:baseTree,nodes});
 const made=H.unwrap(await tools.mcp__codex_apps__github_create_commit({repository_full_name:"taco-jpg/p196-algorithm",parent_sha:parent,tree_sha:root,message}));store(key+"_created",made);
 const commit=H.unwrap(await tools.mcp__codex_apps__github_fetch({url:"https://api.github.com/repos/taco-jpg/p196-algorithm/git/commits/"+made.sha}));
 if(commit.tree.sha!==root||commit.parents.length!==1||commit.parents[0].sha!==parent)throw Error("commit");
 const out={commit:made.sha,tree:root,sole_parent:parent,parent_tree:baseTree,ordinary_additions:files.length,subtree_alias:alias||null,files:files.map(({path,pin})=>({path,pin})),complete_changed_nodes:nodes.length,nodes,full_commit:commit,overwrites:0,deletions:0,unlisted_changes:0,ref_mutations:0};store(key,out);return out;
}

function gitTreeIdentity(entries,H){
 const normalized=entries.map(e=>{if(!e||typeof e.path!=="string"||e.path.includes("/")||e.path.includes("\0")||!e.path||!/^[0-9a-f]{40}$/.test(e.sha)||!["blob","tree","commit"].includes(e.type))throw Error("Invalid complete tree entry");const mode=e.type==="tree"?"40000":e.mode;if(!/^(40000|100644|100755|120000|160000)$/.test(mode))throw Error("Unsupported Git mode");return{...e,mode,sort:H.utf8Bytes(e.path+(e.type==="tree"?"/":""))};});
 normalized.sort((a,b)=>{for(let i=0;i<Math.min(a.sort.length,b.sort.length);i++)if(a.sort[i]!==b.sort[i])return a.sort[i]-b.sort[i];return a.sort.length-b.sort.length;});
 const bytes=[];for(const e of normalized){bytes.push(...H.utf8Bytes(e.mode+" "+e.path+"\0"));for(let i=0;i<40;i+=2)bytes.push(parseInt(e.sha.slice(i,i+2),16));}
 return H.sha1Bytes(H.utf8Bytes("tree "+bytes.length+"\0").concat(bytes));
}
async function exactAdditiveTreeRoot(root,leaves,getTree,H){
 const trie={children:new Map(),leaf:null};
 for(const leaf of leaves){let n=trie;for(const part of leaf.path.split("/")){if(n.leaf)throw Error("Leaf/directory conflict");if(!n.children.has(part))n.children.set(part,{children:new Map(),leaf:null});n=n.children.get(part);}if(n.leaf||n.children.size)throw Error("Duplicate or conflicting leaf");n.leaf=leaf;}
 async function add(sha,node){
  const original=sha?await getTree(sha):[];
  if(sha&&gitTreeIdentity(original,H)!==sha)throw Error("Original full Git tree identity differs");
  const next=original.map(e=>({...e}));
  for(const [name,child] of node.children){
   const i=next.findIndex(e=>e.path===name);
   if(child.leaf){if(i>=0)throw Error("Leaf destination exists");next.push({path:name,mode:child.leaf.mode,type:"blob",sha:child.leaf.sha});}
   else{if(i>=0&&next[i].type!=="tree")throw Error("Intermediate path is not a tree");const hash=await add(i>=0?next[i].sha:null,child);const e={path:name,mode:"040000",type:"tree",sha:hash};if(i>=0)next[i]=e;else next.push(e);}
  }
  const hash=gitTreeIdentity(next,H);getTree.save(hash,next);return hash;
 }
 return add(root,trie);
}

async function publishMerkleIdentityAddition(label, entries, message, expectedHead, prepareAtParent) {
 const repo="taco-jpg/p196-algorithm",branch="main",api="https://api.github.com/repos/"+repo;
 const hash=Function(load("low_memory_identity_code")+";return {lowMemoryTextIdentity,utf8Bytes,sha1Bytes};")();
 async function get(url){
   const r=await tools.mcp__codex_apps__github_fetch({url});
   if(r.isError||typeof r.structuredContent?.content!=="string")throw Error("Complete GitHub GET failed: "+url);
   return JSON.parse(r.structuredContent.content);
 }
 const ref=await get(api+"/git/ref/heads/"+branch),parent=ref.object.sha;
 if(expectedHead&&parent!==expectedHead)throw Error("Expected main parent changed before preparation");
 let leaves=entries.map(x=>({...x}));
 if(prepareAtParent)leaves=await prepareAtParent(parent,leaves);
 for(const e of leaves)if(e.type!=="blob"||!["100644","100755"].includes(e.mode)||!e.path||e.path.split("/").some(x=>!x||x==="."||x==="..")||!/^[0-9a-f]{40}$/.test(e.sha))throw Error("Invalid additive leaf");
 const commit=await get(api+"/git/commits/"+parent),oldTree=commit.tree.sha,cache=new Map(),generated=new Map();
 async function getTree(sha){
   if(cache.has(sha))return cache.get(sha);
   const d=await get(api+"/git/trees/"+sha);
   if(d.sha!==sha||d.truncated!==false||!Array.isArray(d.tree))throw Error("Incomplete immutable tree");
   const rows=d.tree.map(({path,mode,type,sha})=>({path,mode,type,sha}));
   if(gitTreeIdentity(rows,hash)!==sha)throw Error("Full original tree identity mismatch");
   cache.set(sha,rows);return rows;
 }
 getTree.save=(sha,rows)=>generated.set(sha,rows);
 const expectedTree=await exactAdditiveTreeRoot(oldTree,leaves,getTree,hash);
 const treeArgs={repository_full_name:repo,base_tree_sha:oldTree,tree_elements:leaves};
 store(label+"_tree_attempt",treeArgs);
 const made=await tools.mcp__codex_apps__github_create_tree(treeArgs);store(label+"_tree_response",made);
 if(made.isError||made.structuredContent?.sha!==expectedTree)throw Error("Created additive tree differs");
 const actualTree=await get(api+"/git/trees/"+expectedTree);
 if(actualTree.sha!==expectedTree||actualTree.truncated!==false||gitTreeIdentity(actualTree.tree,hash)!==expectedTree)throw Error("Created root tree readback differs");
 const commitArgs={repository_full_name:repo,parent_sha:parent,tree_sha:expectedTree,message};
 store(label+"_commit_attempt",commitArgs);
 const madeCommit=await tools.mcp__codex_apps__github_create_commit(commitArgs);store(label+"_commit_response",madeCommit);
 if(madeCommit.isError||!madeCommit.structuredContent?.sha)throw Error("Commit creation unavailable");
 const newHead=madeCommit.structuredContent.sha,actualCommit=await get(api+"/git/commits/"+newHead);
 if(actualCommit.sha!==newHead||actualCommit.tree.sha!==expectedTree||actualCommit.parents.length!==1||actualCommit.parents[0].sha!==parent||actualCommit.message!==message)throw Error("Complete commit readback differs");
 const refArgs={repository_full_name:repo,branch_name:branch,sha:newHead,expected_sha:parent,force:false};
 store(label+"_ref_attempt",refArgs);
 const changed=await tools.mcp__codex_apps__github_update_ref(refArgs);store(label+"_ref_response",changed);
 if(changed.isError||changed.structuredContent?.success!==true)throw Error("Main compare-and-swap did not return success; read-only reconciliation required");
 const final=await get(api+"/git/ref/heads/"+branch);
 const result={schema:"P196_ROOT_EXACT_ADDITIVE_PUBLICATION_V1",repository:repo,branch,parent,commit:newHead,tree:expectedTree,leaf_count:leaves.length,entries:leaves,expected_tree_verified:true,force:false,compare_and_swap_success:true,observed_head_after:final.object.sha};
 store(label+"_publication",result);return result;
}
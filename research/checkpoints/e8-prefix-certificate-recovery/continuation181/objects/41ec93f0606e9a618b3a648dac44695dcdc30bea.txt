(async function publishBatch(limit=8){
 const plan=load("Q13Prepare02_CanonicalPlan"),H=eval(load("n2_HSource")),G=eval(load("n2_GSource"));
 const receipts=load("Q13Prepare02_TreeReceipts")||[];
 if(load("Q13Prepare02_PublicationPending"))throw Error("Pending write must be recovered before resuming");
 const end=Math.min(plan.nodes.length,receipts.length+limit);
 for(let i=receipts.length;i<end;i++){
  const n=plan.nodes[i],args={repository_full_name:"taco-jpg/p196-algorithm",base_tree_sha:n.before_sha,tree_elements:n.updates};
  store("Q13Prepare02_PublicationPending",{kind:"tree",index:i,expected:n.after_sha,args});
  const raw=await tools.mcp__codex_apps__github_create_tree(args);store("Q13Prepare02_LastTreeCreate",{index:i,response:raw});
  const created=H.unwrap(raw);if(raw.isError||created.sha!==n.after_sha)throw Error("Tree create mismatch "+i+" "+JSON.stringify(raw));
  store("Q13Prepare02_PublicationPending",{kind:"tree_readback",index:i,expected:n.after_sha,create_response:raw,args});
  const read=await tools.mcp__codex_apps__github_fetch({url:"https://api.github.com/repos/taco-jpg/p196-algorithm/git/trees/"+n.after_sha});
  store("Q13Prepare02_LastTreeRead",{index:i,response:read});const actual=H.unwrap(read);
  const canon=t=>t.map(({path,mode,type,sha})=>({path,mode,type,sha})).sort((a,b)=>a.path.localeCompare(b.path));
  if(read.isError||actual.sha!==n.after_sha||actual.truncated||G.treeHash(actual.tree)!==n.after_sha||JSON.stringify(canon(actual.tree))!==JSON.stringify(canon(n.after_entries)))throw Error("Tree readback mismatch "+i);
  store("n2_Tree:"+n.after_sha,actual);
  receipts.push({index:i,path:n.path,expected:n.after_sha,args,create_response:raw,readback_response:read,complete_canonical_verified:true});
  store("Q13Prepare02_TreeReceipts",receipts);store("Q13Prepare02_PublicationPending",null);
  notify({canonical_tree_verified:i+1,total:plan.nodes.length,path:n.path,sha:n.after_sha});
 }
 return{complete:receipts.length===plan.nodes.length,verified:receipts.length,total:plan.nodes.length,root:plan.root_after};
})

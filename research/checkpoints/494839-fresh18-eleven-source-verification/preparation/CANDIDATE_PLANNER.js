function planNativeCandidate(files, actualWorkflow, base, stage, H, stagePlanner, treeIdentity) {
  const plan = stagePlanner(files, "494839-fresh18-eleven-source-verification",
    {root:base.root,research:base.research,checkpoints:base.checkpoints}, H, treeIdentity);
  const workflowName = "p196_fresh18_eleven_source_verification.yml";
  if(base.workflows.tree.some(e=>e.path===workflowName))throw Error("unexpected baseline workflow");
  const workflows = treeIdentity(base.workflows.tree.concat([{path:workflowName,mode:"100644",type:"blob",sha:actualWorkflow.git_blob,size:actualWorkflow.bytes}]),H);
  const githubEntries=base.github.tree.map(e=>e.path==="workflows"?{path:e.path,mode:e.mode,type:e.type,sha:workflows.sha}:e);
  if(githubEntries.filter(e=>e.path==="workflows").length!==1)throw Error("workflows ancestor");
  const github=treeIdentity(githubEntries,H);
  const rootAncestor=plan.ancestors.find(e=>e.path==="");
  const root=treeIdentity(rootAncestor.entries.map(e=>e.path===".github"?{path:e.path,mode:e.mode,type:e.type,sha:github.sha}:e),H);
  const stages=new Map(stage.ancestors.map(e=>[e.path,e.after]));
  const ancestors=plan.ancestors.map(e=>({...e,before:stages.get(e.path),after:e.path===""?root.sha:e.after,entries:e.path===""?root.entries:e.entries}));
  ancestors.unshift({path:".github/workflows",before:base.workflows.sha,after:workflows.sha,entries:workflows.entries},
    {path:".github",before:base.github.sha,after:github.sha,entries:github.entries});
  const before=new Map(stage.files.map(f=>[f.path,f]));
  const delta=files.filter(f=>!before.has(f.path)||before.get(f.path).git_blob!==f.git_blob)
    .map(f=>({path:"research/checkpoints/494839-fresh18-eleven-source-verification/"+f.path,
      before:before.get(f.path)||null,after:f,change:before.has(f.path)?"modified":"added"}));
  delta.push({path:".github/workflows/"+workflowName,before:null,after:actualWorkflow,change:"added"});
  for(const f of stage.files)if(!files.some(g=>g.path===f.path))throw Error("deleted prior leaf");
  return {...plan,root_tree:root.sha,ancestors,actual_workflow:{path:".github/workflows/"+workflowName,...actualWorkflow},delta,
    counts:{owned_leaves:files.length,added:delta.filter(x=>x.change==="added").length,modified:delta.filter(x=>x.change==="modified").length,
      preserved_prior_leaves:stage.files.filter(f=>files.find(g=>g.path===f.path)?.git_blob===f.git_blob).length}};
}

function planNativeSuccessor(files, actualWorkflow, base, previous, H, planner, stagePlanner, treeIdentity) {
  const planned=planner(files,actualWorkflow,base,previous,H,stagePlanner,treeIdentity);
  const parentTrees=new Map(previous.ancestors.map(x=>[x.path,x.after]));
  const ancestors=planned.ancestors.map(x=>({...x,before:parentTrees.get(x.path)}));
  if(ancestors.some(x=>!x.before))throw Error("missing current parent ancestor");
  const prior=new Map(previous.files.map(x=>[x.path,x]));
  const prefix="research/checkpoints/494839-fresh18-eleven-source-verification/";
  const delta=files.filter(x=>!prior.has(x.path)||prior.get(x.path).git_blob!==x.git_blob)
    .map(x=>({path:prefix+x.path,before:prior.get(x.path)||null,after:x,change:prior.has(x.path)?"modified":"added"}));
  for(const x of previous.files)if(!files.some(y=>y.path===x.path))throw Error("prior leaf deleted");
  if(actualWorkflow.git_blob!==previous.actual_workflow.git_blob)
    delta.push({path:previous.actual_workflow.path,before:previous.actual_workflow,after:actualWorkflow,change:"modified"});
  return {...planned,ancestors,delta,counts:{owned_leaves:files.length,
    added:delta.filter(x=>x.change==="added").length,modified:delta.filter(x=>x.change==="modified").length,
    preserved_prior_leaves:previous.files.filter(x=>files.find(y=>y.path===x.path)?.git_blob===x.git_blob).length}};
}

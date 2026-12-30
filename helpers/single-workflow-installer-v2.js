return async function installSingleWorkflow(H,IO,G,tools,store,load,config){
 const repo="taco-jpg/p196-algorithm",label=config.label,refUrl="https://api.github.com/repos/"+repo+"/git/ref/heads/main";
 const save=(key,value)=>{store(label+":"+key,value);return value;};
 const ref=save("initial_ref",await tools.mcp__codex_apps__github_fetch({url:refUrl}));if(ref.isError)throw Error("Fresh main provider");
 const baseCommit=JSON.parse(ref.structuredContent.content).object.sha;
 const commit=await G.get("commit",baseCommit),root=await G.get("tree",commit.parsed.tree.sha),gh=await G.get("tree",root.parsed.tree.find(e=>e.path===".github").sha),wf=await G.get("tree",gh.parsed.tree.find(e=>e.path==="workflows").sha);
 const before=save("before",{ref,commit,root,gh,wf});
 if(wf.parsed.sha!==config.reviewedWorkflowTree)return {status:"REVIEW_NEW_WORKFLOW_BOUNDARY",before:config.reviewedWorkflowTree,current:wf.parsed.sha,main:baseCommit};
 const base={commit:baseCommit,tree:commit.parsed.tree.sha},rendered=await config.render(base);save("render",rendered);
 const workflow=await IO.host(rendered.workflow,label+"-workflow");save("workflow",workflow);
 const name=config.path.split("/").at(-1),old=wf.parsed.tree.find(e=>e.path===name);
 const operation={path:config.path,type:"blob",mode:old?.mode||"100644",before:old?.sha||null,after:workflow.identity.git_blob};
 const plan=save("plan",await new Function(load("Root879-physical-delta-planner").body)()(G,base,[operation]));
 if(plan.records.length!==3||plan.operations.length!==1)throw Error("One workflow and three complete directories required");
 const actual=[];
 for(const record of plan.records){
  const reply=await tools.mcp__codex_apps__github_create_tree({repository_full_name:repo,tree_elements:record.after_entries});
  save("tree_reply:"+record.path,reply);
  if(reply.isError||reply.structuredContent?.sha!==record.after_sha)throw Error("Tree materialization "+record.path);
  actual.push({path:record.path,reply,readback:await G.get("tree",record.after_sha)});
 }
 const cr=save("commit_reply",await tools.mcp__codex_apps__github_create_commit({repository_full_name:repo,parent_sha:baseCommit,tree_sha:plan.tree,message:config.message}));
 if(cr.isError||!cr.structuredContent?.sha)throw Error("Commit materialization");
 const ac=save("actual_commit",await G.get("commit",cr.structuredContent.sha));
 if(ac.parsed.tree.sha!==plan.tree||JSON.stringify(ac.parsed.parents.map(x=>x.sha))!==JSON.stringify([baseCommit]))throw Error("Actual sole-parent binding");
 const packet={schema:"p196.single-workflow.actual.v1",label,source:config.source,review:config.review,render:rendered,plan,directories:actual,commit_reply:cr,actual_commit:ac,execution:null,ref_update:null,qualification:"Root verified exact full directories, boundary identities and inverse to the sole parent. This controller is not canonical mathematical acceptance."};
 save("actual_data",packet); const actualRaw=JSON.stringify(packet,null,2)+"\n"; let held=null; async function preserveActual(){if(held===null){held=await IO.host(actualRaw,label+"-actual");save("actual",held);}return held;}
 const fresh=save("preCAS",await tools.mcp__codex_apps__github_fetch({url:refUrl}));
 if(fresh.isError)throw Error("Pre-CAS provider");
 const observed=JSON.parse(fresh.structuredContent.content).object.sha;
 if(observed!==baseCommit){await preserveActual();return {status:"STALE_NO_REF_CHANGE",expected:baseCommit,observed,candidate:ac.parsed.sha,actual:held.identity};}
 if(config.admit)await config.admit(rendered,base,ac);
 const request=save("publication_request",{repository_full_name:repo,branch_name:"main",expected_sha:baseCommit,sha:ac.parsed.sha,force:false});
 const reply=save("publication_reply",await tools.mcp__codex_apps__github_update_ref(request));
 await preserveActual(); if(reply.isError||reply.structuredContent?.success!==true)return {status:"PUBLICATION_NOT_CONFIRMED",reply,candidate:ac.parsed.sha,actual:held.identity};
 const readback=save("publication_readback",await tools.mcp__codex_apps__github_fetch({url:refUrl}));
 const publication={schema:"p196.single-workflow.publication.v1",label,request,reply,readback,actual:held.identity,source:config.source,tree:plan.tree,actual_runtime:null};
 const published=await IO.host(JSON.stringify(publication,null,2)+"\n",label+"-publication");save("publication",published);
 return {status:"PUBLISHED_CONTROLLER",commit:ac.parsed.sha,tree:plan.tree,parent:baseCommit,delta:plan.delta,actual:held.identity,publication:published.identity,workflow:workflow.identity,readback:JSON.parse(readback.structuredContent.content).object.sha};
};
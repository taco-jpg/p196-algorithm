return async function(H,IO,G,tools,store,load,label,reviewedWorkflowTree){
 const S=JSON.parse(load("strong-durable:source").body),record=role=>S.records.find(r=>r.role===role);
 const B=load("strong-durable:current-binding"),W=JSON.parse(B.body),meta=W.binding_metadata;
 const source=load("strong-durable:Root-source-adoption").identity,input=load("strong-durable:Root-input-adoption").identity,ownershipReceipt=load("strong-durable:ownership").identity;
 const controller=JSON.parse(load("strong-durable:controller-actual").body).actual;
 const renderer=new Function(record("current/render.js").complete_utf8)();
 const installer=new Function(load("installer-source"))();
 if(load(label+":publication_request"))throw Error("ACTIVATION_LABEL_ALREADY_CONSUMED");
 return await installer(H,IO,G,tools,store,load,{
  label,path:".github/workflows/verify-final-integrated-migration.yml",reviewedWorkflowTree,
  message:"ci: run fresh strict full migration verification with durable build preservation",
  source,review:load("strong-durable:independent-review").identity,
  async render(base){
   const clock=await tools.clock__curr_time({});store(label+":clock",clock);
   const t=Date.parse(clock.current_time.replace(" UTC","Z").replace(" ","T"));
   if(!Number.isFinite(t))throw Error("CURRENT_UTC_REQUIRED");
   const own=load("root-latest-renewed-ownership"),roles=["assembly","transport","organization"];
   for(const k of roles)if(own[k].agentNumber!==879||own[k].status!=="active"||own[k].expiresAt<=t)throw Error("CURRENT_OWNER_"+k);
   const grant=JSON.parse(record("current/grant.template.json").complete_utf8);grant.source_adoption=source;
   const auth={schema:"p196.full-fresh.main-execution-authorization.v1",status:"ROOT_AUTHORIZED_SINGLE_FRESH_POLICY_FULL_ATTEMPT",executor:"879",repository:"taco-jpg/p196-algorithm",mode:"fresh-project-cache",
    binding:B.identity,candidate:{commit:meta.candidate_commit,tree:meta.candidate_tree},source_state_sha256:meta.compiler_policy_execution.source_state_sha256,expected_counts:W.source_metadata.counts,compiler_policy:meta.runtime_contract.compiler_policy,
    single_run:true,attempt:1,native_acceptance:false,cache_restore_allowed:false,cache_fallback_allowed:false,prior_probe_success_required:false,workflow_path:".github/workflows/verify-final-integrated-migration.yml",branch:"refs/heads/main",
    root_source_approval:source,root_input_approval:input,ownership_receipt:ownershipReceipt,
    ownership:Object.fromEntries(roles.map(k=>[k,{task_id:own[k].taskId,owner:"879",fence:own[k].fence}])),
    controller,main_before:base,provider:load("strong-durable:prior-authority").provider,
    not_before_utc:new Date(t).toISOString(),execution_expires_at_utc:new Date(t+7*3600000).toISOString(),lease_receipts_are_separate:true,
    durable_progress_transport:grant
   };
   const authorityRaw=JSON.stringify(auth,null,2)+"\n",authority=await IO.host(authorityRaw,label+"-authority");store(label+":authority",authority);
   const memoH={...H,pin:raw=>raw===B.body?B.identity:H.pin(raw)};
   const rendered=renderer(memoH,record("prior/workflow.yml.in").complete_utf8,record("current/durable_build_progress.py").complete_utf8,record("current/test_durable_build_progress.py").complete_utf8,B.body,authorityRaw,"render");
   if(rendered.required_actual_cases!==92||rendered.native_acceptance!==false||rendered.cache_restore!==false)throw Error("CURRENT_RENDER_BOUNDARY");
   return {...rendered,authority:authority.identity,authority_record:auth,controller,source_adoption:source,input_adoption:input};
  },
  async admit(rendered,base,actual){
   const a=rendered.authority_record;
   if(JSON.stringify(a.main_before)!==JSON.stringify(base)||actual.parsed.parents.length!==1||actual.parsed.parents[0].sha!==base.commit||a.binding.git_blob!==B.identity.git_blob||a.durable_progress_transport.source_adoption.git_blob!==source.git_blob||a.cache_restore_allowed!==false)throw Error("FINAL_ACTIVATION_ADMISSION");
  }
 });
};
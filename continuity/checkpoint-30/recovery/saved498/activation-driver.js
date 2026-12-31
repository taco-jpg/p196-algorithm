return async function(H,IO,G,tools,store,load,label,boundary){
 if(load(label+":publication_request")||load("saved498:acquisition-activation"))throw Error("SAVED_RECOVERY_ALREADY_ACTIVATED");
 const inl=load("saved498:inline"),review=load("saved498:Root-source-adoption");
 const historical={"prior-recovery-failure.json":load("saved498:external:prior/failure").body,"prior-recovery.LOG":load("saved498:external:prior/LOG").body};
 const config={label,path:".github/workflows/recover-ledger-hydration-data.yml",reviewedWorkflowTree:boundary,message:"Preserve exact saved ledger evidence with complete original and saved archive accounting",source:load("saved498:source").identity,review:review.identity,
 async render(base){
  const r=new Function(inl["current/renderer"])()(H,inl["current/selection"],inl["current/helper"],inl["current/tests"],historical,review.identity,base);
  const selected=await IO.host(r.selection,label+"-selection"),{workflow,selection,...report}=r,rep=await IO.host(JSON.stringify(report,null,2)+"\n",label+"-render-report");store(label+":selected",selected);
  return{workflow,selection:selected.identity,report:rep.identity};
 },
 async admit(rendered,base,actual){
  const s=JSON.parse(load(label+":selected").body),a=JSON.parse(review.body);
  if(s.main_before.commit!==base.commit||s.main_before.tree!==base.tree||s.fixed.saved.artifact_id!==18294542563||s.fixed.original.artifact_id!==18291888480||s.fixed.status.historical_original_ZIP_requests!==1||s.permissions.refs!==false||s.permissions.payload_execution!==false||s.source_review.git_blob!==review.identity.git_blob||a.required_actual_cases!==46)throw Error("EXACT_SAVED_RECOVERY_ADMISSION");
  store(label+":acquisition-intent",{saved_artifact:18294542563,saved_ZIP_requests_observed:0,saved_ZIP_requests_authorized:1,original_artifact:18291888480,original_ZIP_requests_historical:1,original_ZIP_requests_authorized:0,LOG_requests_authorized:0,required_actual_cases:46,candidate:actual.parsed.sha,source_review:review.identity});
 }};
 const r=await new Function(load("installer-source"))()(H,IO,G,tools,store,load,config);store(label+":result",r);
 if(r.status==="PUBLISHED_CONTROLLER")store("saved498:acquisition-activation",{label,result:r,saved_ZIP_requests_observed:0,original_ZIP_requests_historical:1});
 return r;
};
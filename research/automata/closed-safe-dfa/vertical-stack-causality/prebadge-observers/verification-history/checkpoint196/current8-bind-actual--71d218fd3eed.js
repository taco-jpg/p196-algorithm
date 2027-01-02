async function bindCorr8RepairActual(){
const run=load("corr8_repair_run"),jobs=load("corr8_repair_jobs"),arts=load("corr8_repair_artifacts"),m=load("corr8_repair_frozen_manifest").data;
const ensure=(b,s)=>{if(!b)throw Error(s);};
ensure(run.head_sha===load("corr8_repair_native_activation_publication").head,"Actual activation head");
const slug=m.workflow_path.split("/").pop().replace(/\.yml$/,"");
const pick=s=>{const a=arts.artifacts.filter(v=>v.name===slug+"-"+run.id+"-"+s);ensure(a.length===1,"Unique pre-entry artifact "+s);return a[0];};
const H0=new Function(load("identity_helper").raw+";return{fileIdentity,gitBlobSha};")(),ident=s=>({...H0.fileIdentity(s),git_blob:H0.gitBlobSha(s)}),R=new Function(load("corr8_repair_renderer").raw+";return renderOriginal196PrebadgeGeometryObservationCurrent8Authority;")();
const input={prepared_manifest:load("corr8_repair_manifest").data,manifest:m,manifest_utf8:load("corr8_repair_frozen_manifest").raw,manifest_identity:load("corr8_repair_frozen_manifest").identity,catalog:load("corr8_source_catalog").data,catalog_utf8:load("corr8_source_catalog").raw,providers:load("corr8_providers").data,provider_catalog_utf8:load("corr8_providers").raw,run,jobs,probe:pick("audit-probe"),context:pick("initial-context-metadata")};
const first=R(input,ident);store("corr8_repair_rendered_first",first);
const save=new Function("tools","store","H","repo",load("save_code")+";return save;")(tools,store,H0,m.repository);
await save("corr8_repair_actual_preentry_metadata",{run,jobs,artifacts:arts,manifest:load("corr8_repair_frozen_manifest").identity,catalog:load("corr8_source_catalog").identity,providers:load("corr8_providers").identity,renderer:load("corr8_repair_renderer").identity,rendered:first});
const create=new Function("tools","store","load",load("source_binding_code")+";return createOriginalReviewedBinding;")(tools,store,load),successes=[];
for(let i=0;i<first.files.length;i++)successes.push(await create("corr8_repair_actual",i+1,first.files[i]));
const final=R({...input,original_successes:successes},ident);store("corr8_repair_rendered_final",final);
const authority=await save("corr8_repair_actual_authority",{schema:"P196_ROOT_CURRENT8_REPAIR_ACTUAL_AUTHORITY_V1",run,jobs,probe:input.probe,context:input.context,manifest:load("corr8_repair_frozen_manifest").identity,controller:m.controller_identity,catalog:load("corr8_source_catalog").identity,providers:load("corr8_providers").identity,renderer:load("corr8_repair_renderer").identity,original_successes:successes,rendered:final,old_original_Observation_authority:load("corr8_zero_helper_expected").identity,previous_environment_zero_result:load("corr8_zero_entry_adoption").identity});
const rr=await tools.mcp__codex_apps__github_fetch({url:"https://api.github.com/repos/"+m.repository+"/issues/comments/"+m.owner_anchor});ensure(!rr.isError,"Actual owner read");const body=JSON.parse(rr.structuredContent.content).body;
ensure(body.includes(m.claim_marker)&&body.includes(load("corr8_repair_frozen_manifest").identity.git_blob),"Frozen lease");
ensure(!body.includes("<!-- FFBA_ROOT_PREBADGE_CURRENT8_ENVIRONMENT_REPAIR01_ADMISSIONS_V1 -->"),"Duplicate admission");
const appended=body+"\n"+final.raw_admission+"\n";await save("corr8_repair_actual_owner_admission_body",appended);
const u=await tools.mcp__codex_apps__github_update_issue_comment({repo_full_name:m.repository,comment_id:m.owner_anchor,comment:appended});store("corr8_repair_actual_owner_admission_response",u);ensure(!u.isError,"Original owner admission update");store("comment_current_8297535583",appended);
return{run:run.id,job:jobs.jobs[0].id,authority:authority.identity,bindings:final.files.map((f,i)=>({source:f.binding.source.git_blob,path:f.path,identity:f.content_identity,commit:successes[i].original_response.structuredContent.commit_sha})),owner_chars:appended.length};
}
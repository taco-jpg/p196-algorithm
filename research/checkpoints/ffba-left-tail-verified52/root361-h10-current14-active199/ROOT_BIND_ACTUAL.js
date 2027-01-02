async function bindH10Current14Actual(){
 const m=load("h10_live_frozen_manifest").data,run=load("h10_live_run"),jobs=load("h10_live_jobs"),arts=load("h10_live_artifacts");
 const ensure=(b,s)=>{if(!b)throw Error(s);};
 ensure(run.head_sha===load("h10_live_native_activation_publication").head,"Actual activated head");
 const slug=m.workflow_path.split("/").pop().replace(/\.yml$/,"");
 const one=s=>{const a=arts.artifacts.filter(x=>x.name===slug+"-"+run.id+"-"+s);ensure(a.length===1,"One pre-entry artifact "+s);return a[0];};
 const H=new Function(load("identity_helper").raw+";return{fileIdentity,gitBlobSha};")(),ident=s=>({...H.fileIdentity(s),git_blob:H.gitBlobSha(s)}),save=new Function("tools","store","H","repo",load("save_code")+";return save;")(tools,store,H,m.repository);
 const render=new Function(load("h10_live_renderer").raw+";return renderH10Current14Authority;")();
 const input={prepared_manifest:load("h10_fix_current_manifest").data,manifest:m,manifest_utf8:load("h10_live_frozen_manifest").raw,manifest_identity:load("h10_live_frozen_manifest").identity,catalog:load("h10_live_current_catalog").data,catalog_utf8:load("h10_live_current_catalog").raw,providers:load("h10_live_current_providers").data,provider_catalog_utf8:load("h10_live_current_providers").raw,run,jobs,probe:one("audit-probe"),context:one("initial-context-metadata")};
 const first=render(input,ident);store("h10_live_actual_render_input",input);store("h10_live_actual_rendered",first);
 await save("h10_live_actual_preentry_metadata",{run,jobs,artifacts:arts,input,rendered:first,renderer:load("h10_live_renderer").identity});
 const create=new Function("tools","store","load",load("source_binding_code")+";return createOriginalReviewedBinding;")(tools,store,load),successes=[];
 for(let i=0;i<first.files.length;i++){const old=load("h10_live_actual_creation"+(i+1));if(old){ensure(old.arguments.path===first.files[i].path&&old.arguments.content===first.files[i].content_utf8,"Exact saved original creation");successes.push(old);}else successes.push(await create("h10_live_actual",i+1,first.files[i]));}
 const final=render({...input,original_successes:successes},ident);
 const authority=await save("h10_live_actual_authority",{schema:"P196_ROOT_H10_CURRENT14_ACTUAL_AUTHORITY_V1",run,jobs,artifacts:arts,manifest:load("h10_live_frozen_manifest").identity,controller:m.controller_identity,renderer:load("h10_live_renderer").identity,render_input:input,original_successes:successes,rendered:final});
 const r=await tools.mcp__codex_apps__github_fetch({url:"https://api.github.com/repos/"+m.repository+"/issues/comments/"+m.owner_anchor});ensure(!r.isError,"Fresh owner read");
 const body=JSON.parse(r.structuredContent.content).body;
 ensure(body.includes(m.claim_marker)&&body.includes(load("h10_live_frozen_manifest").identity.git_blob),"Exact frozen lease exists");
 ensure(!body.includes("<!-- FFBA_ROOT_H10_PART02_REPAIR_PART03_CURRENT14_ADMISSIONS_V1 -->"),"No duplicate H10 admission");
 const appended=body+"\n"+final.raw_admission+"\n";await save("h10_live_actual_owner_admission_body",appended);
 const u=await tools.mcp__codex_apps__github_update_issue_comment({repo_full_name:m.repository,comment_id:m.owner_anchor,comment:appended});store("h10_live_actual_owner_admission_response",u);ensure(!u.isError,"Actual H10 source admission");store("comment_current_8297535583",appended);
 return{run:run.id,job:jobs.jobs[0].id,authority:authority.identity,bindings:first.files.map(x=>x.content_identity),creation_commits:successes.map(s=>s.original_response.structuredContent.commit_sha),owner_chars:appended.length};
}

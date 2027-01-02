async function bindLiteralEntryActual(){
 const run=load("literal_entry_run"),jobs=load("literal_entry_jobs"),arts=load("literal_entry_artifacts"),m=load("literal_entry_frozen_manifest").data;
 const ensure=(b,s)=>{if(!b)throw Error(s);};
 ensure(run.run_attempt===1&&run.status==="in_progress"&&run.event==="push"&&run.head_branch==="main"&&run.repository.full_name===m.repository&&run.path===m.workflow_path&&run.head_sha===load("literal_entry_native_activation_publication").head,"Actual active original run");
 ensure(jobs.total_count===1&&jobs.jobs.length===1,"One original job");
 const job=jobs.jobs[0];ensure(job.run_id===run.id&&job.status==="in_progress"&&job.name===m.workflow_job_name&&job.head_sha===run.head_sha,"Actual original job");
 const slug=m.workflow_path.split("/").pop().replace(/\.yml$/,"");
 const one=s=>{const x=arts.artifacts.filter(a=>a.name===slug+"-"+run.id+"-"+s);ensure(x.length===1&&!x[0].expired&&x[0].workflow_run.id===run.id&&x[0].workflow_run.head_sha===run.head_sha,"Actual pre-entry artifact "+s);return x[0];};
 const probe=one("audit-probe"),context=one("initial-context-metadata");
 const H0=new Function(load("identity_helper").raw+";return{fileIdentity,gitBlobSha};")(),ident=s=>({...H0.fileIdentity(s),git_blob:H0.gitBlobSha(s)});
 const R=new Function("return "+load("literal_entry_renderer").raw)()({ident});
 const input={manifest_text:load("literal_entry_frozen_manifest").raw,catalog_text:load("literal_entry_catalog").raw,providers_text:load("literal_entry_providers").raw,live:{run_id:String(run.id),run_attempt:1,head:run.head_sha,workflow_id:run.workflow_id,job_id:job.id,probe_artifact:probe.id,initial_context_artifact:context.id}};
 const first=R.render(input);store("literal_entry_rendered_binding",first);
 const save=new Function("tools","store","H","repo",load("save_code")+";return save;")(tools,store,H0,m.repository);
 await save("literal_entry_actual_preentry_metadata",{run,jobs,artifacts:arts,renderer:load("literal_entry_renderer").identity,rendered:first});
 const create=new Function("tools","store","load",load("source_binding_exact_args_code")+";return createOriginalReviewedBinding;")(tools,store,load);
 const creation=await create("literal_entry_actual",1,{path:first.path,content_utf8:first.binding_text,content_identity:first.binding_identity,binding:first.binding,create_arguments:first.create_arguments});
 const final=R.render({...input,creation:{tool:creation.tool,arguments:creation.arguments,response:creation.original_response}});
 const authority=await save("literal_entry_actual_authority",{schema:"P196_ROOT_LITERAL_ENTRY_ACTUAL_AUTHORITY_V1",run,jobs,probe,context,manifest:load("literal_entry_frozen_manifest").identity,controller:m.controller_identity,renderer:load("literal_entry_renderer").identity,render_input:input,original_creation:creation,rendered:final});
 const r=await tools.mcp__codex_apps__github_fetch({url:"https://api.github.com/repos/"+m.repository+"/issues/comments/"+m.owner_anchor});ensure(!r.isError,"Fresh owner read");const body=JSON.parse(r.structuredContent.content).body;
 ensure(body.includes(m.claim_marker)&&body.includes(load("literal_entry_frozen_manifest").identity.git_blob),"Actual frozen lease exists");
 ensure(!body.includes("<!-- FFBA_ROOT_STAGE33_LITERAL_ENTRY_ONE_CURRENT4_ADMISSIONS_V1 -->"),"No duplicate source admission");
 const appended=body+"\n"+final.delimited_admission+"\n";await save("literal_entry_actual_owner_admission_body",appended);
 const u=await tools.mcp__codex_apps__github_update_issue_comment({repo_full_name:m.repository,comment_id:m.owner_anchor,comment:appended});store("literal_entry_actual_owner_admission_response",u);ensure(!u.isError,"Actual source admission");
 store("comment_current_8297535583",appended);return{run:run.id,job:job.id,authority:authority.identity,binding:first.binding_identity,creation_commit:creation.original_response.structuredContent.commit_sha,owner_chars:appended.length};
}
async function captureOriginal(c) {
 const H=eval(load("RootRecoveryUtilitiesSource")),save=eval("("+load("CreateVerifiedTextBlobFunction")+")");
 if(c.run_status!=="completed"||c.job_status!=="completed")throw Error("Original metadata not terminal");
 if(load(c.key+"OriginalLogAPIStarted"))throw Error("Original acquisition already started; never reacquire");
 const guard={schema:"e8-root-original-log-once-guard-v1",head:c.head,run:c.run,job:c.job,attempt:1,status:"ROOT_ACQUISITION_STARTED_DO_NOT_REACQUIRE"};
 const gt=JSON.stringify(guard,null,2)+"\n";store(c.key+"OriginalGuardText",gt);store(c.key+"OriginalGuardPin",await save(gt));store(c.key+"OriginalLogAPIStarted",true);
 const response=await tools.mcp__codex_apps__github_fetch_workflow_job_logs({repo_full_name:"taco-jpg/p196-algorithm",job_id:c.job});
 store(c.key+"OriginalResponse",response);const responseText=JSON.stringify(response,null,2)+"\n";store(c.key+"OriginalResponseText",responseText);store(c.key+"OriginalResponsePin",await save(responseText));
 if(response.isError)throw Error("Original API error preserved; do not reacquire");
 const raw=response.structuredContent?.content;if(typeof raw!=="string")throw Error("Original raw unavailable; response retained, do not reacquire");
 store(c.key+"OriginalLogText",raw);store(c.key+"OriginalLogPin",await save(raw));
 return {key:c.key,guard:load(c.key+"OriginalGuardPin"),response:load(c.key+"OriginalResponsePin"),raw:load(c.key+"OriginalLogPin"),preserved_before_interpretation:true};
}

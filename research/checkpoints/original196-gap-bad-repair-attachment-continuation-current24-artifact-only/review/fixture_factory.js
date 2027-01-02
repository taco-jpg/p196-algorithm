function gapBadFixture(prepared,catalogText,providersText,H,render) {
 const m=JSON.parse(JSON.stringify(prepared));m.status="ROOT_FROZEN_FOR_ONE_EXECUTION";
 const marker={status:"SYNTHETIC_METADATA_FIXTURE_NOT_ROOT_AUTHORITY",identity:H("Synthetic fixture only. No run, source creation, admission or approval.\n")};
 m.review_evidence.current_distinct_control_review=marker;m.review_evidence.Root_freeze_review=marker;
 const manifest_utf8=JSON.stringify(m,null,2)+"\n",mid=H(manifest_utf8);
 const run={id:900000000001,run_attempt:1,status:"in_progress",event:"push",head_branch:"main",head_sha:"1".repeat(40),workflow_id:900000000002,path:m.workflow_path,repository:{full_name:m.repository}};
 const job={id:900000000003,run_id:run.id,status:"in_progress",name:m.workflow_job_name,head_sha:run.head_sha};
 const artifact=(id,suffix)=>({id,expired:false,workflow_run:{id:run.id,head_sha:run.head_sha},name:"original196-gap-bad-repair-attachment-continuation-current24-artifact-only-"+String(run.id)+"-"+suffix});
 const input={prepared_manifest:prepared,manifest:m,manifest_utf8,manifest_identity:mid,catalog:JSON.parse(catalogText),catalog_utf8:catalogText,providers:JSON.parse(providersText),provider_catalog_utf8:providersText,run,jobs:{total_count:1,jobs:[job]},probe:artifact(900000000004,"audit-probe"),context:artifact(900000000005,"initial-context-metadata")};
 const before=render(input,H);

 const original_successes=before.files.map((f,i)=>{const commit_sha=String(i+2).repeat(40);return{tool:"mcp__codex_apps__github_create_file",source_git_blob:f.binding.source.git_blob,arguments:{repository_full_name:m.repository,branch:"main",path:f.path,message:"SYNTHETIC_METADATA_FIXTURE_NOT_A_SOURCE_CREATE",content:f.content_utf8},original_response:{isError:false,structuredContent:{commit_sha}},full_creation_commit:{sha:commit_sha,parents:[{sha:"9".repeat(40)}],files:[{filename:f.path,status:"added",sha:f.content_identity.git_blob}]}};});
 input.original_successes=original_successes;
 const rendered=render(input,H);
 return {input,rendered,qualification:"SYNTHETIC_METADATA_FIXTURE_ONLY; no actual run, supported create call, Root approval, live admission or native process."};
}

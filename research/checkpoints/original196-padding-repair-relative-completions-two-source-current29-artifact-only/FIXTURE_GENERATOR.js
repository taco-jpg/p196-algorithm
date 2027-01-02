function makePaddingRelativeFixture(B,H){
 const clone=x=>JSON.parse(JSON.stringify(x)),J=x=>JSON.stringify(x,null,2)+"\n",m=JSON.parse(B.manifest.text),catalog=JSON.parse(B.catalog.text),providers=JSON.parse(B.providers.text);
 const frozen=clone(m);frozen.status="ROOT_FROZEN_FOR_ONE_EXECUTION";frozen.review_evidence.current_distinct_control_review=H("SYNTHETIC CURRENT29 ROOT CONTROL\n");frozen.review_evidence.Root_freeze_review=H("SYNTHETIC CURRENT29 FREEZE\n");
 const manifest_utf8=J(frozen),manifest_identity=H(manifest_utf8),run={id:990029001,run_attempt:1,status:"in_progress",event:"push",head_branch:"main",repository:{full_name:m.repository},path:m.workflow_path,head_sha:H("SYNTHETIC CURRENT29 ACTIVATE HEAD\n").git_blob,workflow_id:990029002};
 const job={id:990029003,run_id:run.id,status:"in_progress",name:m.workflow_job_name,head_sha:run.head_sha};
 const artifact=(id,suffix)=>({id,expired:false,workflow_run:{id:run.id,head_sha:run.head_sha},name:m.prefix.split("/").at(-1)+"-"+run.id+"-"+suffix});
 const probe=artifact(990029004,"audit-probe"),context=artifact(990029005,"initial-context-metadata"),jobs={total_count:1,jobs:[job]};
 const input={prepared_manifest:m,manifest:frozen,manifest_utf8,manifest_identity,catalog,catalog_utf8:B.catalog.text,providers,provider_catalog_utf8:B.providers.text,run,jobs,probe,context};
 const render=Function(B.renderer.text+";return renderPaddingRelativeTwoAuthority;")(),pre=render(input,H);
 const original_successes=pre.files.map((f,i)=>{const commit=H("SYNTHETIC CURRENT29 CREATION "+i+"\n").git_blob,lines=f.content_utf8.slice(0,-1).split("\n");return{source_git_blob:f.binding.source.git_blob,tool:"mcp__codex_apps__github_create_file",arguments:{repository_full_name:m.repository,branch:m.branch,path:f.path,message:"SYNTHETIC fixture, never dispatched",content:f.content_utf8},original_response:{isError:false,structuredContent:{commit_sha:commit}},full_creation_commit:{sha:commit,parents:[{sha:run.head_sha}],stats:{additions:lines.length,deletions:0,total:lines.length},files:[{filename:f.path,status:"added",sha:f.content_identity.git_blob,additions:lines.length,deletions:0,changes:lines.length,patch:"@@ -0,0 +1,"+lines.length+" @@\n"+lines.map(x=>"+"+x).join("\n")}]}};});
 const output=render({...input,original_successes},H);
 return{schema:"P196_PADDING_RELATIVE_CURRENT29_SYNTHETIC_TYPED_FIXTURE_V1",synthetic:true,no_external_action:true,frozen_manifest_utf8:manifest_utf8,frozen_manifest_identity:manifest_identity,run,jobs,probe,context,original_successes,output};
}

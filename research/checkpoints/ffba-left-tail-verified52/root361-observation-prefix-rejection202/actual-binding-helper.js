async function bindObservationCurrent9Actual(){
 const repo="taco-jpg/p196-algorithm",B=load("observation_gate_bank").data,F=load("observation_gate_frozen_manifest"),M=F.data;
 const ensure=(p,n)=>{if(!p)throw Error(n);};
 const run=load("observation_gate_run"),jobs=load("observation_gate_jobs"),artifacts=load("observation_gate_artifacts");
 ensure(run.id===53267008355&&run.head_sha===load("observation_gate_activation_publication").head&&run.run_attempt===1&&run.status==="in_progress","Exact active original run");
 const slug=M.workflow_path.split("/").pop().replace(/\.yml$/,"");
 const one=s=>{const xs=artifacts.artifacts.filter(x=>x.name===slug+"-"+run.id+"-"+s);ensure(xs.length===1&&!xs[0].expired,"One preentry artifact "+s);return xs[0];};
 const probe=one("audit-probe"),context=one("initial-context-metadata");
 const H0=new Function(load("identity_helper").raw+";return{fileIdentity,gitBlobSha};")(),ident=s=>({...H0.fileIdentity(s),git_blob:H0.gitBlobSha(s)});
 const save=new Function("tools","store","H","repo",load("save_code")+";return save;")(tools,store,H0,repo);
 const R=new Function(B.members.renderer.full_text+";return renderObservationPrefixThreeAuthority;")();
 const input={prepared_manifest:JSON.parse(B.members.manifest.full_text),manifest:M,manifest_utf8:F.raw,manifest_identity:F.identity,catalog:JSON.parse(B.members.source_catalog.full_text),catalog_utf8:B.members.source_catalog.full_text,providers:JSON.parse(B.members.provider_catalog.full_text),provider_catalog_utf8:B.members.provider_catalog.full_text,run,jobs,probe,context};
 const first=R(input,ident);store("observation_gate_actual_rendered_initial",first);
 const pre=await save("observation_gate_actual_preentry_metadata",{schema:"ROOT361_ACTUAL_OBSERVATION_PREENTRY_V1",run,jobs,artifacts,probe,context,renderer:B.members.renderer.identity,frozen_manifest:F.identity,prepared_manifest:B.members.manifest.identity,source_catalog:B.members.source_catalog.identity,provider_catalog:B.members.provider_catalog.identity,complete_input_bank:load("observation_gate_bank").identity,rendered:first});
 notify({preentry_record:pre.identity,run:run.id,job:jobs.jobs[0].id,selected_original_bindings:first.files.length});
 const create=new Function("tools","store","load",load("source_binding_code")+";return createOriginalReviewedBinding;")(tools,store,load);
 const creations=[];for(let i=0;i<first.files.length;i++){const c=await create("observation_gate_actual",i+1,first.files[i]);creations.push(c);notify({original_binding:i+1,source:first.files[i].binding.source.git_blob,commit:c.original_response.structuredContent.commit_sha,custody:load("observation_gate_actual_creation_custody"+(i+1)).identity});}
 const final=R({...input,original_successes:creations},ident);store("observation_gate_actual_rendered",final);
 const authority=await save("observation_gate_actual_authority",{schema:"ROOT361_ACTUAL_OBSERVATION_THREE_PREFIX_AUTHORITY_V1",status:"ACTUAL_ORIGINAL_SUPPORTED_CREATIONS_AND_TYPED_ADMISSION",run,jobs,probe,context,renderer:B.members.renderer.identity,frozen_manifest:F.identity,prepared_manifest:B.members.manifest.identity,source_catalog:B.members.source_catalog.identity,provider_catalog:B.members.provider_catalog.identity,complete_input_bank:load("observation_gate_bank").identity,input_reconstruction:"Use the complete pinned prepared/frozen manifests and source/provider catalog bytes with these exact actual run/jobs/probe/context metadata. No synthetic fixture values are authority.",original_creation_custodies:creations.map((_,i)=>load("observation_gate_actual_creation_custody"+(i+1)).identity),original_successes:creations,rendered:final,preentry_metadata:pre.identity});
 notify({actual_authority:authority.identity,original_source_creations:3});
 const current=await tools.mcp__codex_apps__github_fetch({url:"https://api.github.com/repos/"+repo+"/issues/comments/"+M.owner_anchor});ensure(!current.isError,"Fresh owner");
 const old=JSON.parse(current.structuredContent.content).body,begin=M.root_binding_details.admission_delimiters[0];
 ensure(old.includes(M.claim_marker)&&old.includes(F.identity.git_blob)&&!old.includes(begin),"Current frozen lease and absent exact admission");
 const body=old+"\n\n"+final.raw_admission+"\n";await save("observation_gate_actual_owner_admission_body",body);
 const update=await tools.mcp__codex_apps__github_update_issue_comment({repo_full_name:repo,comment_id:M.owner_anchor,comment:body});store("observation_gate_actual_owner_admission_response",update);ensure(!update.isError,"Actual admission update");
 const rb=await tools.mcp__codex_apps__github_fetch({url:"https://api.github.com/repos/"+repo+"/issues/comments/"+M.owner_anchor});ensure(!rb.isError&&JSON.parse(rb.structuredContent.content).body===body,"Exact actual admission readback");
 store("comment_current_"+M.owner_anchor,body);
 return{run:run.id,job:jobs.jobs[0].id,head:run.head_sha,authority:authority.identity,binding_commits:creations.map(c=>c.original_response.structuredContent.commit_sha),owner_chars:body.length};
}
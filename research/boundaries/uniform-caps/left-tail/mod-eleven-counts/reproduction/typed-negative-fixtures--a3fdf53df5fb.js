function makeOriginal196HistoryFibrePrefixFixture(prepared,catalog,providers,render,identityOf){
 const copy=v=>JSON.parse(JSON.stringify(v)),m=copy(prepared);
 m.status="ROOT_FROZEN_FOR_ONE_EXECUTION";
 m.review_evidence.current_distinct_control_review={fixture:"SYNTHETIC_CONTROL_ONLY"};
 m.review_evidence.Root_freeze_review={fixture:"SYNTHETIC_FREEZE_ONLY"};
 const stem="original196-history-closure-fibre-prefix-three-source-minimal4-artifact-only-";
 const x={prepared_manifest:copy(prepared),manifest:m,manifest_utf8:JSON.stringify(m,null,2)+"\n",catalog:copy(catalog),catalog_utf8:JSON.stringify(catalog,null,2)+"\n",providers:copy(providers),provider_catalog_utf8:JSON.stringify(providers,null,2)+"\n",run:{id:900000000001,run_attempt:1,status:"in_progress",event:"push",head_branch:"main",head_sha:"1111111111111111111111111111111111111111",workflow_id:900000000002,repository:{full_name:"taco-jpg/p196-algorithm"},path:prepared.workflow_path},jobs:{total_count:1,jobs:[{id:900000000003,run_id:900000000001,status:"in_progress",name:prepared.workflow_job_name,head_sha:"1111111111111111111111111111111111111111"}]},probe:{id:900000000004,expired:false,workflow_run:{id:900000000001,head_sha:"1111111111111111111111111111111111111111"},name:stem+"900000000001-audit-probe"},context:{id:900000000005,expired:false,workflow_run:{id:900000000001,head_sha:"1111111111111111111111111111111111111111"},name:stem+"900000000001-initial-context-metadata"}};
 x.manifest_identity=identityOf(x.manifest_utf8);
 const first=render(x,identityOf);
 x.original_successes=first.files.map((f,i)=>{const commit=String(i+4).repeat(40);return{tool:"mcp__codex_apps__github_create_file",source_git_blob:catalog.sources[i].source_identity.git_blob,arguments:{repository_full_name:"taco-jpg/p196-algorithm",branch:"main",path:f.path,message:"SYNTHETIC FIXTURE ONLY",content:f.content_utf8},original_response:{isError:false,structuredContent:{commit_sha:commit}},full_creation_commit:{sha:commit,parents:[{sha:"3333333333333333333333333333333333333333"}],files:[{filename:f.path,status:"added",sha:f.content_identity.git_blob}]}};});
 return x;
}
function testOriginal196HistoryFibrePrefixAuthority(input,render,identityOf){
 const copy=v=>JSON.parse(JSON.stringify(v)),out=[];
 function reject(name,change){const x=copy(input);change(x);let rejected=false,error="";try{render(x,identityOf);}catch(e){rejected=true;error=String(e.message??e);}out.push({name,rejected,error});if(!rejected)throw Error("Negative fixture accepted: "+name);}
 function set(x,path,value){const keys=path.split(".");let v=x;for(const k of keys.slice(0,-1))v=v[k];v[keys.at(-1)]=value;}
 const rows=[
 ["manifest_identity","manifest_identity.sha256","0".repeat(64)],
 ["run_id_string","run.id","900000000001"],["attempt_two","run.run_attempt",2],
 ["run_status","run.status","completed"],["run_event","run.event","workflow_dispatch"],
 ["run_branch","run.head_branch","other"],["run_repository","run.repository.full_name","other/repo"],["run_path","run.path","other.yml"],
 ["jobs_count","jobs.total_count",2],["job_id_type","jobs.jobs.0.id","900000000003"],
 ["job_run","jobs.jobs.0.run_id",900000000099],["job_status","jobs.jobs.0.status","completed"],
 ["job_name","jobs.jobs.0.name","other"],["job_head","jobs.jobs.0.head_sha","a".repeat(40)],
 ["probe_id_type","probe.id","900000000004"],["probe_expired","probe.expired",true],["probe_run","probe.workflow_run.id",900000000099],
 ["probe_head","probe.workflow_run.head_sha","a".repeat(40)],["probe_name","probe.name","other"],
 ["context_id_type","context.id","900000000005"],["context_expired","context.expired",true],["context_run","context.workflow_run.id",900000000099],
 ["context_head","context.workflow_run.head_sha","a".repeat(40)],["context_name","context.name","other"],
 ["success_tool","original_successes.0.tool","other"],["success_source","original_successes.0.source_git_blob","a".repeat(40)],
 ["sha_overwrite_argument","original_successes.0.arguments.sha","a".repeat(40)],
 ["success_repo","original_successes.0.arguments.repository_full_name","other/repo"],["success_branch","original_successes.0.arguments.branch","other"],
 ["success_path","original_successes.0.arguments.path","other"],["success_content","original_successes.0.arguments.content","other"],
 ["success_error","original_successes.0.original_response.isError",true],
 ["response_extra","original_successes.0.original_response.structuredContent.extra",true],
 ["response_sha_invalid","original_successes.0.original_response.structuredContent.commit_sha","bad"],
 ["commit_sha_mismatch","original_successes.0.full_creation_commit.sha","a".repeat(40)],
 ["commit_parents0","original_successes.0.full_creation_commit.parents",[]],
 ["commit_filename","original_successes.0.full_creation_commit.files.0.filename","other"],
 ["commit_modified","original_successes.0.full_creation_commit.files.0.status","modified"],
 ["commit_file_hash","original_successes.0.full_creation_commit.files.0.sha","a".repeat(40)]
 ];
 for(const[name,path,value]of rows)reject(name,x=>set(x,path,value));
 reject("manifest_bytes",x=>x.manifest_utf8+=" ");
 reject("catalog_bytes",x=>x.catalog_utf8+=" ");
 reject("provider_bytes",x=>x.provider_catalog_utf8+=" ");
 reject("frozen_status",x=>{x.manifest.status="ROOT_FROZEN_INACTIVE";x.manifest_utf8=JSON.stringify(x.manifest,null,2)+"\n";x.manifest_identity=identityOf(x.manifest_utf8);});
 reject("frozen_scope_change",x=>{x.manifest.prefix+="x";x.manifest_utf8=JSON.stringify(x.manifest,null,2)+"\n";x.manifest_identity=identityOf(x.manifest_utf8);});
 reject("success_count",x=>x.original_successes.pop());
 reject("commit_parents2",x=>x.original_successes[0].full_creation_commit.parents.push({sha:"a".repeat(40)}));
 reject("commit_files2",x=>x.original_successes[0].full_creation_commit.files.push(copy(x.original_successes[0].full_creation_commit.files[0])));
 function rebind(x){x.catalog_utf8=JSON.stringify(x.catalog,null,2)+"\n";x.provider_catalog_utf8=JSON.stringify(x.providers,null,2)+"\n";for(const m of[x.manifest,x.prepared_manifest]){m.source_catalog=identityOf(x.catalog_utf8);m.provider_catalog=identityOf(x.provider_catalog_utf8);}x.manifest_utf8=JSON.stringify(x.manifest,null,2)+"\n";x.manifest_identity=identityOf(x.manifest_utf8);delete x.original_successes;}
 reject("two_source_catalog_under_three_scope",x=>{x.catalog.sources.pop();rebind(x);});
 reject("stale_twelve_provider_count",x=>{x.providers.count=12;rebind(x);});
 reject("selected_source_order_swap",x=>{[x.catalog.sources[0],x.catalog.sources[1]]=[x.catalog.sources[1],x.catalog.sources[0]];rebind(x);});
 reject("unknown_project_parent",x=>{x.catalog.sources[1].imports=["P196.Unknown"];rebind(x);});
 reject("self_parent",x=>{x.catalog.sources[1].imports=[x.catalog.sources[1].module];rebind(x);});
 reject("future_parent",x=>{x.catalog.sources[0].imports=[x.catalog.sources[1].module];rebind(x);});
 return out;
}
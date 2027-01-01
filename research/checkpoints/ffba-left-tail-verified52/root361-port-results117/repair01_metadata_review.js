
async function reviewRepairMetadata(){
 const {ident:originalIdent,eq}=new Function("load",load("compare_helpers")+"return {ident,eq};")(load),cache=new Map();
 const ident=s=>{if(!cache.has(s))cache.set(s,originalIdent(s));return cache.get(s);};
 const old=load("c13k7_current_prepared_manifest").data,cur=load("c13k7r_current_prepared_manifest").data,api=load("c13k7r_complete_api").data,checks=[];
 function check(label,ok,detail){checks.push({label,ok,detail});}
 function diff(a,b,path=""){if(eq(a,b))return[];if(a&&b&&typeof a==="object"&&typeof b==="object"&&!Array.isArray(a)&&!Array.isArray(b))return [...new Set([...Object.keys(a),...Object.keys(b)])].flatMap(k=>diff(a[k],b[k],path?path+"."+k:k));return[{path,...(a===undefined?{}:{before:a}),...(b===undefined?{}:{after:b})}];}
 const md=diff(old,cur);check("Exact prepared-manifest delta",eq(md,api.manifest_exact_changes),{count:md.length});
 const oldR=load("c13k7_current_typed_authority_renderer").raw,newR=load("c13k7r_current_typed_authority_renderer").raw;
 check("Renderer only prepared identity and repair namespace",oldR.replace(JSON.stringify(load("c13k7_current_prepared_manifest").identity),JSON.stringify(load("c13k7r_current_prepared_manifest").identity)).replaceAll("ffba-c13-quartet-original-k7-five-source-artifact-only-","ffba-c13-quartet-original-k7-five-source-repair01-artifact-only-")===newR);
 for(const k of ["source_catalog","provider_catalog","launcher","source_selection","dependency_graph","original4443_authority"])check("Literal preserved "+k,load("c13k7_current_"+k).raw===load("c13k7r_current_"+k).raw);
 const bdiff=load("c13k7r_budget_delta");check("Budget model preserved except identity and exact lineage",bdiff.every(x=>x.path.startsWith("controller.")||x.path==="repair01_rebinding"),bdiff.map(x=>x.path));
 const render=new Function(newR+";return renderC13K7Authority;")();
 const input=JSON.parse(JSON.stringify(load("c13k7_root_static_fixture_input")));delete input.original_successes;
 input.prepared_manifest_utf8=load("c13k7r_current_prepared_manifest").raw;
 const mf=JSON.parse(input.prepared_manifest_utf8);mf.status="ROOT_FROZEN_FOR_ONE_EXECUTION";mf.review_evidence.current_distinct_control_review={status:"STATIC_FIXTURE_ONLY"};mf.review_evidence.Root_freeze_review={status:"STATIC_FIXTURE_ONLY"};
 input.manifest_utf8=JSON.stringify(mf,null,2)+"\n";input.manifest_identity=ident(input.manifest_utf8);
 input.run.path=cur.workflow_path;input.jobs.jobs[0].name=cur.workflow_job_name;
 for(const key of["probe","context"])input[key].name=input[key].name.replace("ffba-c13-quartet-original-k7-five-source-artifact-only-","ffba-c13-quartet-original-k7-five-source-repair01-artifact-only-");
 let out=render(input,ident);check("Five binding shape sizes",eq(out.files.map(f=>Object.keys(f.binding).length),[31,31,36,31,31]));
 for(let n=0;n<5;n++){const f=out.files[n];check("Source"+(n+1)+" original path and audits",f.path===(n===2?cur.global_continuation_entry_prefix:cur.global_source_entry_prefix)+"/"+f.source+".json"&&eq(f.binding.ordered_audits,load("c13k7r_current_source_catalog").data.sources[n].exact_ordered_audit_names));check("Source"+(n+1)+" typed run/attempt",typeof f.binding.run_id==="string"&&f.binding.run_id===String(input.run.id)&&f.binding.run_attempt===1);}
 input.original_successes=out.files.map((f,i)=>({tool:"mcp__codex_apps__github_create_file",source_git_blob:f.source,request:f.create_file_request,response:{isError:false,structuredContent:{commit_sha:(i+1).toString().repeat(40)}},full_creation_commit:{sha:(i+1).toString().repeat(40),parents:[{sha:"a".repeat(40)}],files:[{filename:f.path,status:"added",sha:f.content_identity.git_blob}]},full_binding_readback_utf8:f.content_utf8}));
 out=render(input,ident);check("Outer exact8 literal manifest",eq(Object.keys(out.admission).sort(),["schema","repository","run_id","run_attempt","head","manifest","zero_entry_adoption","entries"].sort()));
 const negatives=[
 ["old workflow",x=>x.run.path=old.workflow_path],["old job",x=>x.jobs.jobs[0].name=old.workflow_job_name],["old probe namespace",x=>x.probe.name=x.probe.name.replace("-repair01-","-")],["old context namespace",x=>x.context.name=x.context.name.replace("-repair01-","-")],["string metadata id",x=>x.run.id=String(x.run.id)],["wrong attempt",x=>x.run.run_attempt=2],["changed original4443",x=>x.original_global_file.content_utf8+=" "],["missing success",x=>x.original_successes.pop()],["SHA create override",x=>x.original_successes[0].request.sha="0".repeat(40)],["errored success",x=>x.original_successes[0].response.isError=true],["extra added file",x=>x.original_successes[0].full_creation_commit.files.push(x.original_successes[0].full_creation_commit.files[0])],["wrong binding readback",x=>x.original_successes[2].full_binding_readback_utf8+=" "],["changed frozen scope",x=>{let v=JSON.parse(x.manifest_utf8);v.cohort_budget_seconds++;x.manifest_utf8=JSON.stringify(v);x.manifest_identity=ident(x.manifest_utf8);}],["wrong frozen status",x=>{let v=JSON.parse(x.manifest_utf8);v.status="ROOT_FROZEN";x.manifest_utf8=JSON.stringify(v);x.manifest_identity=ident(x.manifest_utf8);}]];
 const nr=[];for(const[name,change]of negatives){const x=JSON.parse(JSON.stringify(input));change(x);let rejected=false,error;try{render(x,ident)}catch(e){rejected=true;error=String(e);}check("Reject "+name,rejected);nr.push({name,rejected,error});}
 const template=load("c13k7r_current_typed_binding_templates").data;
 check("Template source order",eq(template.source_order.map(x=>x.git_blob),out.files.map(f=>f.source)));
 const result={schema:"ROOT_C13_K7_REPAIR01_METADATA_REVIEW_V1",reviewer:"/root",checks,manifest_delta:md,budget_delta:bdiff,negative_fixtures:nr,controller_core:load("c13k7r_root_core_checks"),qualification:"Distinct static review only. Synthetic fixture metadata never authorizes entry. Same source bodies and existing reviews reused; native pending."};
 store("c13k7r_root_metadata_checks",result);store("c13k7r_root_static_fixture_input",input);store("c13k7r_root_static_fixture_output",out);
 return{comparisons:checks.length,negative_count:nr.length,failures:checks.filter(x=>!x.ok),manifest_changes:md.length};
}
function observationTypedFixture(B,H){
 const can=x=>Array.isArray(x)?x.map(can):x&&typeof x==="object"?Object.fromEntries(Object.keys(x).sort().map(k=>[k,can(x[k])])):x,eq=(a,b)=>JSON.stringify(can(a))===JSON.stringify(can(b));
 const clone=x=>JSON.parse(JSON.stringify(x)),checks=[];
 function need(v,l){checks.push({label:l,pass:!!v});if(!v)throw Error(l);}
 const p=B.policy,c=B.catalog,pr=B.providers,prep=B.manifest;
 const m=clone(prep);m.status="ROOT_FROZEN_FOR_ONE_EXECUTION";m.review_evidence.current_distinct_control_review={status:"SYNTHETIC_FIXTURE_NOT_AUTHORITY"};m.review_evidence.Root_freeze_review={status:"SYNTHETIC_FIXTURE_NOT_AUTHORITY"};
 const mt=JSON.stringify(m,null,2)+"\n",mid=H(mt),head="9".repeat(40),id=888888888881,jid=888888888882;
 const run={id,run_attempt:1,status:"in_progress",event:"push",head_branch:"main",head_sha:head,repository:{full_name:m.repository},path:m.workflow_path,workflow_id:888888881},jobs={total_count:1,jobs:[{id:jid,run_id:id,status:"in_progress",name:m.workflow_job_name,head_sha:head}]};
 const stem=m.prefix.split("/").pop(),artifact=(i,s)=>({id:i,expired:false,workflow_run:{id,head_sha:head},name:stem+"-"+id+"-"+s});
 const input={prepared_manifest:prep,manifest:m,manifest_utf8:mt,manifest_identity:mid,catalog:c,providers:pr,catalog_utf8:B.catalog_utf8,provider_catalog_utf8:B.provider_catalog_utf8,run,jobs,probe:artifact(888888888883,"audit-probe"),context:artifact(888888888884,"initial-context-metadata")};
 const render=Function(B.renderer+";return renderObservationCurrent9ContinuationAuthority;")();
 const first=render(input,H),selected=c.sources.map(x=>x.source_identity.git_blob),pm=new Map([...pr.accepted_pairs,...pr.compiled_proof_providers].map(x=>[x.module,x]));
 need(eq(first.files.map(f=>Object.keys(f.binding).length),[31,36,36]),"renderer exact31/36/36 field vector");need(first.admission===null&&first.raw_admission===null,"no successes means no admission");
 const line=B.controller.split("\n").filter(x=>x.includes("if len(ids) > len(TARGET_SOURCES)"));
 need(line.length===1&&line[0].trim()==="if len(ids) > len(TARGET_SOURCES) or len(ids) != len(set(ids)) or any(source not in TARGET_SOURCES for source in ids):","actual Python admission bound source");
 const admissionAccepts=ids=>!(ids.length>selected.length||ids.length!==new Set(ids).size||ids.some(x=>!selected.includes(x)));
 need(admissionAccepts(first.files.map(x=>x.binding.source.git_blob)),"actual Python cardinality translation accepts renderer three-file output");
 need(admissionAccepts([])&&admissionAccepts(selected.slice(0,1))&&admissionAccepts(selected.slice(0,2)),"waiting permits incomplete exact subsets");
 need(!admissionAccepts([...selected,selected[0]])&&!admissionAccepts([selected[0],selected[0]])&&!admissionAccepts(["0".repeat(40)]),"overflow duplicate unknown source rejected");
 for(let i=0;i<3;i++){
  const t=c.sources[i],s=B.specs[i],f=first.files[i];
  need(eq(H(t.full_source_utf8),t.source_identity)&&eq(t.source_identity,s.source)&&t.module===s.module&&eq(t.imports,s.imports),"exact source-loop source/module/import "+i);
  need(eq([...t.full_source_utf8.matchAll(/^import\s+(\S+)\s*$/gm)].map(x=>x[1]),t.imports),"literal source import regex "+i);
  const au=[...t.full_source_utf8.matchAll(/^\s*(#print\s+axioms\s+\S+)\s*$/gm)].map(x=>x[1]);
  need(eq(au,t.literal_audit_directives)&&au.length===0&&t.expected_audit_count===0&&t.expected_imported_audit_count===0&&eq(t.exact_ordered_audit_names,[])&&eq(t.exact_ordered_imported_audit_names,[]),"grouped no-LF zero audit directives "+i);
  need(eq(t.predecessor,s.predecessor)&&t.original_catalog_sequence===null&&t.full_topological_sequence===i+1&&t.native_entries_at_preparation===0&&t.entry_kind===s.entry_kind,"actual source-loop predecessor/order/entry metadata "+i);
  need(eq(t.imported_type_check_names,s.type_checks)&&eq(t.imported_type_bindings,s.imported_type_bindings)&&eq(t.imported_audit_source_identity,s.imported_driver),"complete typed-driver bindings "+i);
  const driver=s.driver_prefix+s.imported_type_bindings.map(x=>x.command).join("\n\n")+"\n\n"+s.driver_suffix;
  need(driver===t.imported_audit_source_utf8&&eq(H(driver),s.imported_driver),"actual Python driver-builder translation exact "+i);
  const dg=[...t.full_source_utf8.matchAll(/^[ \t]*(#check[^\r\n]*)$/gm)].map(x=>x[1]);
  need(eq(dg,s.diagnostic_directives)&&eq(dg,t.literal_diagnostic_directives)&&eq(t.ordered_diagnostic_names,s.diagnostic_names),"exact inline diagnostic whitelist "+i);
  const plan=t.imports.filter(x=>x.startsWith("P196.")).map(module=>{if(pm.has(module)){const z=pm.get(module);return{kind:"COPIED_EXACT_PROVIDER",module,source:z.source,object:z.object};}const ix=c.sources.findIndex(x=>x.module===module);need(ix>=0&&ix<i,"strict topological dependency "+i);const z=c.sources[ix];return{kind:"PLANNED_EARLIER_FRESH_TARGET",module,source:z.source_identity,target_index:ix+1,ordered_audits:z.exact_ordered_audit_names,verification_scope:z.verification_scope,required_status:"REQUIRE_FULL_PASS",object_resolution:"CAPTURED_AND_REVALIDATED_BEFORE_CONSUMER_LOCAL_ENTRY"};});
  const path=(i?m.global_continuation_entry_prefix:m.global_source_entry_prefix)+"/"+t.source_identity.git_blob+".json";
  const expected={schema:"FFBA_ROOT_CONNECTOR_CONDITIONAL_SOURCE_FILE_BINDING_V2",status:"ROOT_CREATE_ONLY_RESERVED_FOR_THIS_RUN_ATTEMPT",repository:m.repository,branch:m.branch,run_id:String(id),run_attempt:1,head,workflow_id:run.workflow_id,workflow_path:m.workflow_path,job_id:jid,job_name:m.workflow_job_name,owner_anchor:m.owner_anchor,claim_marker:m.claim_marker,manifest:mid,controller:m.controller_identity,source_catalog:m.source_catalog,provider_catalog:m.provider_catalog,module:t.module,source:t.source_identity,ordered_audits:t.exact_ordered_audit_names,verification_scope:t.verification_scope,proof_claim:t.proof_claim,max_original_compiler_entries:1,probe_artifact:input.probe.id,initial_context_artifact:input.context.id,direct_project_dependency_plan:plan,fresh_dependency_policy:"REQUIRE_SAME_RUN_FULL_PASS_BEFORE_LOCAL_RESERVATION_AND_POPEN",excluded_prior_sources:m.excluded_prior_source_ids,prior_http403_not_resolved_or_retried:true,root_create_only_file_required:true,global_entry_path:path};
  if(i){const a=B.authorities[t.source_identity.git_blob];need(Object.keys(a).length===25&&eq(a.current_dependency_plan,plan),"actual original-record authority plan "+i);Object.assign(expected,{schema:p.current_binding_schema,status:"ROOT_CREATE_ONLY_ZERO_ENTRY_CONTINUATION_RESERVED_FOR_THIS_RUN_ATTEMPT",maximum_total_selected_source_native_entries:1,original_run_authority:{run_id:p.original_run_id,run_attempt:1,head:p.original_head,job_id:p.original_job_id,binding_path:a.original_binding_path,binding_identity:a.original_binding_identity,binding_commit:a.original_binding_commit,binding_schema:p.original_binding_schema,summary_record:a.original_summary_record,evidence:p.pins,original_native_entries:0,status:a.original_summary_row.status},recursive_continuation:false,original_global_entry_path:a.original_binding_path,continuation_entry_path:path});}
  need(eq(f.binding,expected),"complete Python binding constructor translation "+i);
  need(f.path===path&&f.content_utf8===JSON.stringify(expected,null,2)+"\n"&&eq(f.content_identity,H(f.content_utf8)),"exact path and complete binding bytes "+i);
 }
 const successes=first.files.map((f,i)=>{const sha=String(i+1).repeat(40);return{tool:"mcp__codex_apps__github_create_file",source_git_blob:f.binding.source.git_blob,arguments:{repository_full_name:m.repository,branch:m.branch,path:f.path,message:"SYNTHETIC TEST ONLY; NO CREATE ACTION",content:f.content_utf8},original_response:{isError:false,structuredContent:{commit_sha:sha}},full_creation_commit:{sha,parents:[{sha:head}],files:[{filename:f.path,status:"added",sha:f.content_identity.git_blob}]}};});
 const si={...input,original_successes:successes},r=render(si,H),ad=r.admission;
 need(Object.keys(ad).length===8&&ad.entries.length===3&&eq(ad.zero_entry_adoption,p.pins.adoption)&&admissionAccepts(ad.entries.map(x=>x.source_git_blob)),"actual renderer eight-field admission accepted by Python predicate");
 need(r.raw_admission.split(m.root_binding_details.admission_delimiters[0]).length===2&&r.raw_admission.split(m.root_binding_details.admission_delimiters[1]).length===2,"exact one delimiter pair");
 const negatives=[];
 const set=(o,path,v)=>{if(!path.length)return v;const q=Array.isArray(o)?o.slice():{...o};q[path[0]]=set(o[path[0]],path.slice(1),v);return q;};
 const muts=[
 ["old artifact namespace",["probe","name"],"original196-prebadge-observation-prefix-three-current9-artifact-only-"+id+"-audit-probe"],
 ["context wrong head",["context","workflow_run","head_sha"],"0".repeat(40)],["expired probe",["probe","expired"],true],
 ["attempt2",["run","run_attempt"],2],["wrong branch",["run","head_branch"],"other"],["completed run",["run","status"],"completed"],
 ["completed job",["jobs","jobs",0,"status"],"completed"],["wrong job run",["jobs","jobs",0,"run_id"],id+1],["wrong job name",["jobs","jobs",0,"name"],"other"],
 ["wrong catalog bytes",["catalog_utf8"],B.catalog_utf8+" "],["wrong provider bytes",["provider_catalog_utf8"],B.provider_catalog_utf8+" "],["wrong frozen hash",["manifest_identity","git_blob"],"0".repeat(40)],
 ["only two creates",["original_successes"],successes.slice(0,2)],["four creates",["original_successes"],successes.concat(successes[0])],
 ["wrong tool",["original_successes",1,"tool"],"other"],["wrong source",["original_successes",2,"source_git_blob"],selected[0]],
 ["supplied SHA",["original_successes",1,"arguments","sha"],"0".repeat(40)],["old global overwrite",["original_successes",1,"arguments","path"],p.source_contracts[0].original_global_path],
 ["wrong binding bytes",["original_successes",2,"arguments","content"],successes[2].arguments.content+" "],
 ["error create",["original_successes",1,"original_response","isError"],true],
 ["modified binding",["original_successes",1,"full_creation_commit","files",0,"status"],"modified"],
 ["wrong commit object",["original_successes",2,"full_creation_commit","files",0,"sha"],"1".repeat(40)],
 ["two added files",["original_successes",0,"full_creation_commit","files"],successes[0].full_creation_commit.files.concat(successes[0].full_creation_commit.files[0])],
 ["two parents",["original_successes",2,"full_creation_commit","parents"],[{sha:head},{sha:"0".repeat(40)}]]
 ];
 for(const[label,path,v]of muts){let err=null;try{render(set(si,path,v),H);}catch(e){err=String(e.message||e);}if(!err)throw Error("accepted typed mutant "+label);negatives.push({label,rejected:true,rejection:err});}
 return{schema:"ENV_OBSERVATION_CURRENT9_TYPED_FIXTURE_V1",qualification:"SYNTHETIC METADATA ONLY; no actual run, claim, admission, Python or native action",checks,positive_count:checks.length,negatives,negative_count:negatives.length,binding_field_vector:r.files.map(x=>Object.keys(x.binding).length),admission_field_count:Object.keys(ad).length,renderer_return_identity:H(JSON.stringify(r,null,2)+"\n"),fixture_return:r};
}

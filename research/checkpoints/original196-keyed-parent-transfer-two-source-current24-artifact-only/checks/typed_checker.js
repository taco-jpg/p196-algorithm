function runTypedAuthority(I,H){
 const eq=(a,b)=>{if(a===b)return true;if(a===null||b===null||typeof a!=="object"||typeof b!=="object")return false;const A=Object.keys(a).sort(),B=Object.keys(b).sort();return JSON.stringify(A)===JSON.stringify(B)&&A.every(k=>eq(a[k],b[k]));};
 const clone=x=>JSON.parse(JSON.stringify(x)),checks=[],negative=[];
 const ck=(name,v)=>checks.push({name,passed:v===true});
 const intake=Function(I.intakeGenerator+";return createTypedIntake;")()({manifest:I.manifest,catalog:I.catalog,providers:I.providers},H);
 const render=Function(I.renderer+";return renderKeyedParentTransferCurrent24Authority;")();
 let initial=render(intake,H);
 ck("two bindings without creation",initial.files.length===2&&initial.admission===null&&initial.raw_admission===null);
 ck("exact36/31fields",eq(initial.files.map(f=>Object.keys(f.binding).length),[36,31]));
 const successes=initial.files.map((f,i)=>{const commit=H("SYNTHETIC_ONLY_COMMIT_"+i).git_blob;return{tool:"mcp__codex_apps__github_create_file",source_git_blob:f.binding.source.git_blob,arguments:{repository_full_name:intake.manifest.repository,branch:"main",path:f.path,message:"SYNTHETIC_METADATA_FIXTURE_ONLY",content:f.content_utf8},original_response:{isError:false,structuredContent:{commit_sha:commit}},full_creation_commit:{sha:commit,parents:[{sha:intake.run.head_sha}],files:[{filename:f.path,status:"added",sha:f.content_identity.git_blob}]}};});
 intake.original_successes=successes;
 const output=render(intake,H),M=intake.manifest,P=M.zero_entry_continuation_policy;
 ck("binding bytes and exact identities",output.files.every(f=>eq(H(f.content_utf8),f.content_identity)&&eq(JSON.parse(f.content_utf8),f.binding)));
 ck("admission eight exact fields",eq(Object.keys(output.admission).sort(),["schema","repository","run_id","run_attempt","head","manifest","zero_entry_adoption","entries"].sort()));
 ck("two exact supported original entries",output.admission.entries.length===2&&eq(output.admission.entries.map(e=>e.source_git_blob),JSON.parse(I.catalog).sources.map(t=>t.source_identity.git_blob)));
 ck("held old4/current1 original authority",eq(output.files[0].binding.original_run_authority.summary_record,P.source_contracts[0].original_summary_record)&&output.files[0].binding.original_run_authority.original_native_entries===0&&output.files[0].binding.original_run_authority.status==="UNENTERED_BLOCKED"&&output.files[0].binding.recursive_continuation===false);
 ck("fresh second has no continuation fields",output.files[1].binding.schema==="FFBA_ROOT_CONNECTOR_CONDITIONAL_SOURCE_FILE_BINDING_V2"&&!Object.hasOwn(output.files[1].binding,"original_run_authority"));
 ck("old global path retained",output.files[0].binding.original_global_entry_path===P.source_contracts[0].original_global_path&&output.files[0].path===P.source_contracts[0].current_continuation_path);
 ck("copied Bad then same-run b87 dependency",eq(output.files[0].binding.direct_project_dependency_plan,P.source_contracts[0].current_dependency_plan)&&output.files[1].binding.direct_project_dependency_plan[0].target_index===1&&output.files[1].binding.direct_project_dependency_plan[0].source.git_blob===output.files[0].binding.source.git_blob);
 ck("full source identity order",eq(output.files.map(f=>f.binding.source),M.source_selection.ordered_source_identities));
 ck("live owner830 and exact new markers",output.files.every(f=>f.binding.owner_anchor===8302706624)&&output.raw_admission.startsWith("<!-- FFBA_ROOT_KEYED_PARENT_TRANSFER_CURRENT24_ADMISSIONS_V1 -->\n")&&output.raw_admission.endsWith("\n<!-- /FFBA_ROOT_KEYED_PARENT_TRANSFER_CURRENT24_ADMISSIONS_V1 -->"));
 ck("zero repository/native actions",output.repository_mutations_performed===0&&output.native_processes_performed===0);
 const fntext=I.functions.root_file_creation_authority;
 ck("actual Python dynamic admission cardinality",fntext.includes('if len(ids) > len(TARGET_SOURCES) or len(ids) != len(set(ids)) or any(source not in TARGET_SOURCES for source in ids):')&&!fntext.includes("len(ids) > 1")&&!fntext.includes("len(ids) > 4"));
 const sources=output.files.map(f=>f.binding.source.git_blob),commits=new Map(successes.map(s=>[s.full_creation_commit.sha,s.full_creation_commit]));
 // Direct translation of root_file_creation_authority's exact typed/cardinality/creation predicates.
 function pythonAdmission(block,file){
  const fail=n=>{throw Error(n);};
  if(!block||Array.isArray(block)||!eq(Object.keys(block).sort(),["schema","repository","run_id","run_attempt","head","manifest","zero_entry_adoption","entries"].sort())||typeof block.run_id!=="string"||!Number.isInteger(block.run_attempt)||typeof block.run_attempt==="boolean"||!Array.isArray(block.entries))fail("typed-eight");
  if(block.schema!==M.root_binding_details.current_admission_schema||block.repository!==M.repository||block.run_id!==String(intake.run.id)||block.run_attempt!==1||block.head!==intake.run.head_sha||!eq(block.manifest,intake.manifest_identity)||!eq(block.zero_entry_adoption,P.pins.adoption))fail("actual-run");
  const ids=block.entries.map(e=>e.source_git_blob);
  if(ids.length>sources.length||ids.length!==new Set(ids).size||ids.some(s=>!sources.includes(s)))fail("cardinality");
  const matches=block.entries.filter(e=>e.source_git_blob===file.binding.source.git_blob);if(matches.length!==1)fail("matching-entry");
  const e=matches[0],request={repository_full_name:M.repository,branch:"main",path:file.path,content_identity:file.content_identity,sha_argument_supplied:false};
  if(e.tool!=="mcp__codex_apps__github_create_file"||!eq(e.request,request)||e.response_disposition!=="ORIGINAL_SUCCESS_RESULT_COLLECTED")fail("supported-create");
  if(!eq(Object.keys(e.response),["commit_sha"])||!/^[0-9a-f]{40}$/.test(e.response.commit_sha))fail("original-success");
  const c=commits.get(e.response.commit_sha);if(!c||c.sha!==e.response.commit_sha||c.parents.length!==1||c.files.length!==1||c.files[0].filename!==file.path||c.files[0].status!=="added"||c.files[0].sha!==file.content_identity.git_blob)fail("sole-added");
  return c.sha;
 }
 for(const f of output.files)ck("actual Python predicate translation/"+f.target_index,pythonAdmission(output.admission,f)===successes[f.target_index-1].full_creation_commit.sha);
 function rejects(label,modify,kind="renderer"){
  let ok=false;try{if(kind==="renderer"){const q=clone(intake);modify(q);render(q,H);}else{const a=clone(output.admission);modify(a);pythonAdmission(a,output.files[0]);}}catch(e){ok=true;}
  negative.push({name:label,rejected:ok});
 }
 rejects("three creation successes",q=>q.original_successes.push(clone(q.original_successes[0])));
 rejects("one creation success",q=>q.original_successes.pop());
 rejects("foreign creation source",q=>q.original_successes[0].source_git_blob="0".repeat(40));
 rejects("overwrite SHA argument",q=>q.original_successes[0].arguments.sha="0".repeat(40));
 rejects("creation commit extra file",q=>q.original_successes[0].full_creation_commit.files.push(clone(q.original_successes[0].full_creation_commit.files[0])));
 rejects("creation commit modified path",q=>q.original_successes[0].full_creation_commit.files[0].status="modified");
 rejects("old artifact namespace",q=>q.probe.name="original196-gap-bad-repair-attachment-continuation-current24-artifact-only-"+q.run.id+"-audit-probe");
 rejects("run retry",q=>q.run.run_attempt=2);
 rejects("job head mismatch",q=>q.jobs.jobs[0].head_sha="f".repeat(40));
 rejects("artifact wrong run",q=>q.context.workflow_run.id++);
 rejects("undeclared freeze mutation",q=>{q.manifest.owner_anchor=8297535583;q.manifest_utf8=JSON.stringify(q.manifest,null,2)+"\n";q.manifest_identity=H(q.manifest_utf8);});
 rejects("three admission entries",a=>a.entries.push(clone(a.entries[0])),"python");
 rejects("duplicate two admission sources",a=>a.entries[1].source_git_blob=a.entries[0].source_git_blob,"python");
 rejects("foreign admission source",a=>a.entries[0].source_git_blob="0".repeat(40),"python");
 rejects("integer run id",a=>a.run_id=Number(a.run_id),"python");
 rejects("missing adoption field",a=>delete a.zero_entry_adoption,"python");
 rejects("changed old adoption",a=>a.zero_entry_adoption={...a.zero_entry_adoption,git_blob:"0".repeat(40)},"python");
 rejects("write/overwrite argument",a=>a.entries[0].request.sha_argument_supplied=true,"python");
 rejects("admission response extra field",a=>a.entries[0].response.extra=true,"python");
 const cfg={sources,continued:[sources[0]],global_prefix:M.global_source_entry_prefix,continuation_prefix:M.global_continuation_entry_prefix,admission_begin:"<!-- "+M.root_binding_details.current_admission_schema+" -->",admission_end:"<!-- /"+M.root_binding_details.current_admission_schema+" -->"};
 const fixture={schema:"SYNTHETIC_KEYED_PARENT_TWO_TYPED_AUTHORITY_FIXTURE_V1",qualification:"Synthetic fixture only; no real run, source creation, Root approval or native outcome is asserted. Python metadata fixture is UNEXECUTED.",manifest_utf8:intake.manifest_utf8,manifest_identity:intake.manifest_identity,rendered:output,original_successes:successes,configuration:cfg,policy:P,run:intake.run};
 return{report:{schema:"KEYED_PARENT_TWO_TYPED_AUTHORITY_CHECKS_V1",status:checks.every(c=>c.passed)&&negative.every(c=>c.rejected)?"PASS":"FAIL",comparisons:checks.length,checks,negative_count:negative.length,negative,python_fixture_executed:false,native_processes:0,repository_mutations:0},fixture};
}

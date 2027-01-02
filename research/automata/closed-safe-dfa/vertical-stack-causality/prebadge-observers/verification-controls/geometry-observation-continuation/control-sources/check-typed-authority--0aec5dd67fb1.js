function prebadgeTypedFixture(inputs,H) {
 const m=JSON.parse(JSON.stringify(inputs.prepared_manifest));
 m.status="ROOT_FROZEN_FOR_ONE_EXECUTION";
 m.review_evidence.current_distinct_control_review={status:"SYNTHETIC_STATIC_FIXTURE_NOT_REAL_CONTROL",identity:H("synthetic static control only\n")};
 m.review_evidence.Root_freeze_review={status:"SYNTHETIC_STATIC_FIXTURE_ONLY"};
 const utf8=JSON.stringify(m,null,2)+"\n",head="a".repeat(40),id=99970001;
 return {prepared_manifest:inputs.prepared_manifest,manifest:m,manifest_utf8:utf8,manifest_identity:H(utf8),catalog:inputs.catalog,catalog_utf8:inputs.catalog_utf8,providers:inputs.providers,provider_catalog_utf8:inputs.provider_catalog_utf8,
 run:{id,run_attempt:1,status:"in_progress",event:"push",head_branch:"main",repository:{full_name:"taco-jpg/p196-algorithm"},path:m.workflow_path,head_sha:head,workflow_id:99970002},
 jobs:{total_count:1,jobs:[{id:99970003,run_id:id,status:"in_progress",name:m.workflow_job_name,head_sha:head}]},
 probe:{id:99970004,expired:false,workflow_run:{id,head_sha:head},name:inputs.stem+"-"+id+"-audit-probe"},
 context:{id:99970005,expired:false,workflow_run:{id,head_sha:head},name:inputs.stem+"-"+id+"-initial-context-metadata"}};
}
function prebadgeOriginalSuccessFixture(base,render,H) {
 const x=JSON.parse(JSON.stringify(base)),out=render(x,H);
 x.original_successes=out.files.map((f,i)=>({tool:"mcp__codex_apps__github_create_file",source_git_blob:f.binding.source.git_blob,
 arguments:{repository_full_name:"taco-jpg/p196-algorithm",branch:"main",path:f.path,message:"SYNTHETIC STATIC FIXTURE ONLY - no API request",content:f.content_utf8},
 original_response:{isError:false,structuredContent:{commit_sha:String(i+1).repeat(40)}},
 full_creation_commit:{sha:String(i+1).repeat(40),parents:[{sha:"b".repeat(40)}],files:[{filename:f.path,status:"added",sha:f.content_identity.git_blob}]}}));return x;
}
function prebadgeTypedMutationCases() {
 return [
 ["manifest identity",x=>x.manifest_identity.sha256="0".repeat(64)],
 ["catalog identity",x=>x.catalog_utf8+=" "],
 ["provider identity",x=>x.provider_catalog_utf8+=" "],
 ["frozen status",x=>{x.manifest.status="PREPARED";}],
 ["unapproved manifest field",x=>{x.manifest.owner_anchor=8211901373;}],
 ["prepared owner",x=>{x.prepared_manifest.owner_anchor=8211901373;x.manifest.owner_anchor=8211901373;}],
 ["run id string",x=>x.run.id=String(x.run.id)],
 ["run id fractional",x=>x.run.id+=0.5],
 ["attempt string",x=>x.run.run_attempt="1"],
 ["attempt second",x=>x.run.run_attempt=2],
 ["completed run",x=>x.run.status="completed"],
 ["manual event",x=>x.run.event="workflow_dispatch"],
 ["wrong branch",x=>x.run.head_branch="other"],
 ["wrong repo",x=>x.run.repository.full_name="other/repository"],
 ["wrong workflow",x=>x.run.path="old/workflow.yml"],
 ["multiple jobs count",x=>x.jobs.total_count=2],
 ["missing actual job",x=>x.jobs.jobs=[]],
 ["job id string",x=>x.jobs.jobs[0].id=String(x.jobs.jobs[0].id)],
 ["job run mismatch",x=>x.jobs.jobs[0].run_id++],
 ["job completed",x=>x.jobs.jobs[0].status="completed"],
 ["wrong job name",x=>x.jobs.jobs[0].name+=" wrong"],
 ["job head mismatch",x=>x.jobs.jobs[0].head_sha="c".repeat(40)],
 ["probe id string",x=>x.probe.id=String(x.probe.id)],
 ["probe expired",x=>x.probe.expired=true],
 ["probe wrong run",x=>x.probe.workflow_run.id++],
 ["probe wrong head",x=>x.probe.workflow_run.head_sha="c".repeat(40)],
 ["probe wrong name",x=>x.probe.name+=" wrong"],
 ["context id string",x=>x.context.id=String(x.context.id)],
 ["context expired",x=>x.context.expired=true],
 ["context wrong run",x=>x.context.workflow_run.id++],
 ["context wrong head",x=>x.context.workflow_run.head_sha="c".repeat(40)],
 ["context wrong name",x=>x.context.name+=" wrong"],
 ["missing supported success",x=>x.original_successes.pop()],
 ["extra supported success",x=>x.original_successes.push(x.original_successes[0])],
 ["wrong original tool",x=>x.original_successes[0].tool="replace_file"],
 ["wrong original source",x=>x.original_successes[0].source_git_blob="0".repeat(40)],
 ["SHA overwrite argument",x=>x.original_successes[0].arguments.sha="0".repeat(40)],
 ["wrong create repo",x=>x.original_successes[0].arguments.repository_full_name="other/repository"],
 ["wrong create branch",x=>x.original_successes[0].arguments.branch="other"],
 ["wrong create path",x=>x.original_successes[0].arguments.path+="x"],
 ["wrong exact create content",x=>x.original_successes[0].arguments.content+=" "],
 ["uncertain original response",x=>x.original_successes[0].original_response.isError=true],
 ["missing success commit",x=>x.original_successes[0].original_response.structuredContent={}],
 ["extra response key",x=>x.original_successes[0].original_response.structuredContent.extra=1],
 ["invalid commit hash",x=>x.original_successes[0].original_response.structuredContent.commit_sha="pending"],
 ["creation commit mismatch",x=>x.original_successes[0].full_creation_commit.sha="c".repeat(40)],
 ["creation merge parent",x=>x.original_successes[0].full_creation_commit.parents.push({sha:"c".repeat(40)})],
 ["creation extra file",x=>x.original_successes[0].full_creation_commit.files.push(x.original_successes[0].full_creation_commit.files[0])],
 ["creation changed path",x=>x.original_successes[0].full_creation_commit.files[0].filename+="x"],
 ["creation overwritten file",x=>x.original_successes[0].full_creation_commit.files[0].status="modified"],
 ["creation wrong blob",x=>x.original_successes[0].full_creation_commit.files[0].sha="0".repeat(40)],
 ["success order swapped",x=>x.original_successes.reverse()]
 ];
}

function checkCurrent8TypedAuthority(inputs,rawIdentity) {
 const identityCache=new Map();const H=s=>{if(!identityCache.has(s))identityCache.set(s,rawIdentity(s));return identityCache.get(s);};
 const render=Function(inputs.renderer+";return renderOriginal196PrebadgeGeometryObservationCurrent8Authority;")();
 const base=prebadgeTypedFixture(inputs,H),full=prebadgeOriginalSuccessFixture(base,render,H),plain=render(base,H),complete=render(full,H);
 const canonical=v=>Array.isArray(v)?v.map(canonical):v&&typeof v==="object"?Object.fromEntries(Object.keys(v).sort().map(k=>[k,canonical(v[k])])):v;
 const eq=(a,b)=>JSON.stringify(canonical(a))===JSON.stringify(canonical(b));
 const checks=[],failures=[];function ck(label,pass){checks.push({label,pass:pass===true});if(pass!==true)failures.push(label);}
 const m=full.manifest,policy=m.zero_entry_continuation_policy,c=policy.source_contracts[0];
 ck("synthetic only: no actual claims or native processes",plain.repository_mutations_performed===0&&plain.native_processes_performed===0&&plain.admission===null);
 ck("two files and two complete original successes",complete.files.length===2&&complete.admission.entries.length===2);
 ck("fresh31 and continued36 complete fields",eq(complete.files.map(f=>Object.keys(f.binding).length),[31,36]));
 ck("typed run ids and attempt1",complete.files.every(f=>typeof f.binding.run_id==="string"&&Number.isInteger(f.binding.run_attempt)&&f.binding.run_attempt===1));
 ck("fresh Geometry global path",complete.files[0].path===m.global_source_entry_prefix+"/"+inputs.catalog.sources[0].source_identity.git_blob+".json");
 ck("held Observation only continuation path",complete.files[1].path===m.global_continuation_entry_prefix+"/"+c.source.git_blob+".json"&&complete.files[1].path!==c.original_global_path);
 ck("owner remains exact8297535583",complete.files.every(f=>f.binding.owner_anchor===8297535583));
 ck("fresh Geometry imports copied exact accepted Support",eq(complete.files[0].binding.direct_project_dependency_plan,[{kind:"COPIED_EXACT_PROVIDER",module:inputs.providers.compiled_proof_providers[1].module,source:inputs.providers.compiled_proof_providers[1].source,object:inputs.providers.compiled_proof_providers[1].object}]));
 ck("held Observation uses exact same-run fresh parent",eq(complete.files[1].binding.direct_project_dependency_plan,c.current_dependency_plan)&&c.current_dependency_plan[0].target_index===1);
 ck("eight admission keys exactly",eq(Object.keys(complete.admission).sort(),["schema","repository","run_id","run_attempt","head","manifest","zero_entry_adoption","entries"].sort()));
 ck("admission original zero-entry adoption",eq(complete.admission.zero_entry_adoption,policy.pins.adoption));
 const [begin,end]=m.root_binding_details.admission_delimiters;
 ck("one dedicated delimiter pair",complete.raw_admission.split(begin).length===2&&complete.raw_admission.split(end).length===2&&complete.raw_admission.startsWith(begin)&&complete.raw_admission.endsWith(end));
 ck("literal parser reproduces complete admission",eq(JSON.parse(complete.raw_admission.slice(begin.length,-end.length).trim()),complete.admission));
 // Explicit translation of the assembled root_binding_expected dictionary, not a Python interpreter.
 const initial=new Map([...inputs.providers.accepted_pairs,...inputs.providers.compiled_proof_providers].map(p=>[p.module,p]));
 const expected=inputs.catalog.sources.map((t,index)=>{
  const source=t.source_identity,continued=index===1,path=(continued?m.global_continuation_entry_prefix:m.global_source_entry_prefix)+"/"+source.git_blob+".json";
  const plan=t.imports.filter(n=>n.startsWith("P196.")).map(module=>{
    if(initial.has(module)){const p=initial.get(module);return{kind:"COPIED_EXACT_PROVIDER",module,source:p.source,object:p.object};}
    const j=inputs.catalog.sources.findIndex(p=>p.module===module);if(j<0||j>=index)throw Error("dependency");
    const p=inputs.catalog.sources[j];return{kind:"PLANNED_EARLIER_FRESH_TARGET",module,source:p.source_identity,target_index:j+1,ordered_audits:p.exact_ordered_audit_names,verification_scope:p.verification_scope,required_status:"REQUIRE_FULL_PASS",object_resolution:"CAPTURED_AND_REVALIDATED_BEFORE_CONSUMER_LOCAL_ENTRY"};});
  const r={schema:"FFBA_ROOT_CONNECTOR_CONDITIONAL_SOURCE_FILE_BINDING_V2",status:"ROOT_CREATE_ONLY_RESERVED_FOR_THIS_RUN_ATTEMPT",repository:m.repository,branch:m.branch,run_id:String(full.run.id),run_attempt:1,head:full.run.head_sha,workflow_id:full.run.workflow_id,workflow_path:m.workflow_path,job_id:full.jobs.jobs[0].id,job_name:m.workflow_job_name,owner_anchor:m.owner_anchor,claim_marker:m.claim_marker,manifest:full.manifest_identity,controller:m.controller_identity,source_catalog:m.source_catalog,provider_catalog:m.provider_catalog,module:t.module,source,ordered_audits:t.exact_ordered_audit_names,verification_scope:t.verification_scope,proof_claim:t.proof_claim,max_original_compiler_entries:1,probe_artifact:full.probe.id,initial_context_artifact:full.context.id,direct_project_dependency_plan:plan,fresh_dependency_policy:"REQUIRE_SAME_RUN_FULL_PASS_BEFORE_LOCAL_RESERVATION_AND_POPEN",excluded_prior_sources:m.excluded_prior_source_ids,prior_http403_not_resolved_or_retried:true,root_create_only_file_required:true,global_entry_path:path};
  if(continued)Object.assign(r,{schema:policy.current_binding_schema,status:"ROOT_CREATE_ONLY_ZERO_ENTRY_CONTINUATION_RESERVED_FOR_THIS_RUN_ATTEMPT",maximum_total_selected_source_native_entries:1,original_run_authority:{run_id:policy.original_run_id,run_attempt:1,head:policy.original_head,job_id:policy.original_job_id,binding_path:c.original_global_path,binding_identity:c.original_binding_identity,binding_commit:c.original_binding_commit,binding_schema:policy.original_binding_schema,summary_record:c.original_summary_record,evidence:policy.pins,original_native_entries:0,status:c.original_status},recursive_continuation:false,original_global_entry_path:c.original_global_path,continuation_entry_path:path});
  return r;
 });
 ck("complete Python dictionary translation equals renderer31/36",eq(expected,complete.files.map(f=>f.binding)));
 ck("continued compact original authority12 keys",Object.keys(expected[1].original_run_authority).length===12);
 const cardinality=inputs.controller.match(/if len\(ids\) > len\(TARGET_SOURCES\) or len\(ids\) != len\(set\(ids\)\) or any\(source not in TARGET_SOURCES for source in ids\):/);
 const sourceLine=inputs.controller.match(/^TARGET_SOURCES = \(([^\n]*)\)$/m);
 const allowed=JSON.parse("["+sourceLine[1]+"]"),ids=complete.admission.entries.map(e=>e.source_git_blob);
 const accepts=(x,bound)=>!(x.length>bound||x.length!==new Set(x).size||x.some(id=>!allowed.includes(id)));
 ck("actual assembled dynamic admission bound extracted",!!cardinality&&allowed.length===2);
 ck("actual two-success renderer fixture passes exact Python cardinality",accepts(ids,allowed.length));
 ck("original literal len1 defect rejects same fixture",!accepts(ids,1));
 ck("duplicate, unknown, and oversized admissions reject",!accepts([ids[0],ids[0]],2)&&!accepts(["0".repeat(40)],2)&&!accepts([...ids,ids[0]],2));
 const header=inputs.controller.match(/set\(block\) != (\{[^\n]+\})/);
 ck("actual Python eight-key admission set equals renderer",!!header&&eq([...header[1].matchAll(/"([^"]+)"/g)].map(z=>z[1]).sort(),Object.keys(complete.admission).sort()));
 ck("Python fresh-and-held source loop stays exact2",inputs.controller.includes("if len(TARGETS) != 2 or len(TARGET_SPECS) != 2:"));
 ck("Python copied context checks exact8 before wait",inputs.controller.includes("if len(PROVIDER_PINS) != 8 or len(INITIAL_PROVIDER_MODULES) != 8:")&&inputs.controller.includes("if len(INITIAL_PROVIDER_MODULES) != 8:"));
 ck("Python exact current admission schema and delimiters",inputs.controller.includes('block.get("schema") != "'+m.root_binding_details.current_admission_schema+'"')&&inputs.controller.includes('ROOT_ADMISSION_BEGIN = '+JSON.stringify(begin))&&inputs.controller.includes('ROOT_ADMISSION_END = '+JSON.stringify(end)));
 const path="/contents/"+m.global_continuation_entry_prefix+"/"+c.source.git_blob+".json?ref=main";
 ck("only exact held continuation read route added",inputs.controller.includes('or path == '+JSON.stringify(path)));
 for(const [i,t]of inputs.catalog.sources.entries()){
  const directives=[...t.full_source_utf8.matchAll(/^\s*(#print\s+axioms\s+\S+)\s*$/gm)].map(z=>z[1]);
  const lines=["import "+t.module,""];for(const b of t.audit_bindings)lines.push("#print axioms "+b.user_qualified_name,"");
  const driver=lines.join("\n");
  ck("source"+(i+1)+" exact grouped Python audit directives no LF",eq(directives,t.literal_audit_directives)&&eq(directives,t.audit_bindings.map(b=>b.source_directive))&&directives.every(d=>!d.includes("\n")));
  ck("source"+(i+1)+" builder complete driver text/hash",driver===t.imported_audit_source_utf8&&eq(H(driver),t.imported_audit_source_identity));
  ck("source"+(i+1)+" public qualification and source hashes",t.audit_bindings.every(b=>b.declaration_visibility==="public"&&b.user_qualified_name===b.qualified_name)&&eq(t.audit_bindings.map(b=>b.qualified_name),t.exact_ordered_imported_audit_names)&&eq(H(t.full_source_utf8),t.source_identity)&&t.imported_type_check_names.length===0);
 }
 const negatives=[];
 function attempt(name,mutate,coherent=false){const x=JSON.parse(JSON.stringify(full));mutate(x);if(coherent){x.catalog_utf8=JSON.stringify(x.catalog,null,2)+"\n";x.provider_catalog_utf8=JSON.stringify(x.providers,null,2)+"\n";x.manifest.source_catalog=H(x.catalog_utf8);x.manifest.provider_catalog=H(x.provider_catalog_utf8);x.manifest.zero_entry_continuation_policy.current_source_catalog=x.manifest.source_catalog;x.prepared_manifest=JSON.parse(JSON.stringify(x.manifest));x.prepared_manifest.status="AUTHOR_PREPARED_DISTINCT_ROOT_CONTROL_PENDING";x.manifest_utf8=JSON.stringify(x.manifest,null,2)+"\n";x.manifest_identity=H(x.manifest_utf8);delete x.original_successes;}let rejected=false;try{render(x,H);}catch(e){rejected=true;}negatives.push({name,rejected});}
 for(const [name,mutate]of prebadgeTypedMutationCases())attempt(name,mutate);
 const extra=[
 ["coherent wrong copied count",x=>x.providers.count=7],
 ["coherent wrong source count",x=>x.catalog.sources.pop()],
 ["coherent consumed source selection",x=>x.catalog.sources[0].source_identity.git_blob="b1541ba84c30f9b2231fa7801b059e185fb31495"],
 ["coherent wrong audit vector",x=>x.catalog.audit_vector=[17,9]],
 ["coherent wrong selected edge",x=>x.catalog.selected_target_dependencies[0].provider_index=2],
 ["coherent old current run",x=>x.run.id=Number(policy.original_run_id)],
 ["coherent old current head",x=>{x.run.head_sha=policy.original_head;x.jobs.jobs[0].head_sha=policy.original_head;for(const a of[x.probe,x.context])a.workflow_run.head_sha=policy.original_head;}],
 ["coherent original status rewritten",x=>x.manifest.zero_entry_continuation_policy.original_terminal_statuses=["UNENTERED_INFRASTRUCTURE_STOP"]],
 ["coherent original admission marked failed",x=>x.manifest.zero_entry_continuation_policy.original_admission_accepted=false],
 ["coherent new native authority recursive",x=>x.manifest.zero_entry_continuation_policy.recursive_continuation=true],
 ["coherent original overwrite allowed",x=>x.manifest.zero_entry_continuation_policy.old_global_file_overwrites=1],
 ["coherent original target index changed",x=>x.manifest.zero_entry_continuation_policy.source_contracts[0].original_target_index=2],
 ["coherent held source falsely fresh",x=>x.catalog.sources[1].entry_kind="FRESH_ORIGINAL_FIRST_COMPILATION"],
 ["coherent held native count1",x=>x.catalog.sources[1].native_entries_at_preparation=1],
 ["coherent fresh original sequence3",x=>x.catalog.sources[0].original_catalog_sequence=3],
 ["coherent stale parent plan",x=>x.manifest.zero_entry_continuation_policy.source_contracts[0].current_dependency_plan[0].source.git_blob="b1541ba84c30f9b2231fa7801b059e185fb31495"],
 ["coherent reversed continued selection",x=>x.manifest.source_selection.continued_target_indices=[1]],
 ["coherent selected source consumed",x=>x.manifest.excluded_prior_source_ids.push(c.source.git_blob)]
 ];
 for(const [name,mutate]of extra)attempt(name,mutate,true);
 ck("all original and coherent typed mutants rejected",negatives.every(n=>n.rejected));
 return{schema:"CURRENT8_TYPED_AUTHORITY_FIXTURES_V1",fixture_kind:"SYNTHETIC_STATIC_ONLY_NO_SOURCE_CLAIMS",positive_count:checks.length,negative_count:negatives.length,failures,checks,negatives,actual_python_cardinality_line:cardinality?.[0],actual_python_admission_keys:header?.[0],python_execution:false,native_actions:0};
}

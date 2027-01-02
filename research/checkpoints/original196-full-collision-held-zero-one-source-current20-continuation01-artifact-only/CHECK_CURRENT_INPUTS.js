function checkCollisionHeldZero(I,H){
const canon=x=>Array.isArray(x)?x.map(canon):x&&typeof x==="object"?Object.fromEntries(Object.keys(x).sort().map(k=>[k,canon(x[k])])):x,eq=(a,b)=>JSON.stringify(canon(a))===JSON.stringify(canon(b)),identity=s=>({...H.fileIdentity(s),git_blob:H.gitBlobSha(s)}),j=k=>JSON.parse(I[k]),rows=[],ok=(label,p)=>{rows.push({label,pass:!!p});if(!p)throw Error(label);};
const P=j("policy"),M=j("manifest"),C=j("catalog"),B=j("budget"),D=j("delta"),O=j("original_manifest"),OC=j("original_source_catalog"),S=j("terminal_summary"),T=j("terminal_metadata"),K=j("original_creation_custody"),A=j("adoption"),oldBinding=j("original_binding"),rawAdmission=j("attempted_raw_admission_parsed");
for(const[name,pin]of Object.entries(P.pins))ok("exact original pin "+name,eq(identity(I[name]),pin));
ok("current source identity",eq(identity(I.catalog),P.current_source_catalog)&&eq(M.source_catalog,P.current_source_catalog));
ok("same provider bytes",eq(identity(I.providers),P.current_copy_base)&&I.providers===I.original_provider_catalog&&eq(M.provider_catalog,P.current_copy_base));
ok("policy exact manifest",eq(M.zero_entry_continuation_policy,P));
for(const name of ["ZERO_ENTRY_POLICY","EXPECTED_ZERO_ENTRY_POLICY"]){const match=I.controller.match(new RegExp("^"+name+" = json\\.loads\\(r'''([^\\n]*)'''\\)$","m"));ok("exact embedded policy "+name,!!match&&eq(JSON.parse(match[1]),P));}
const fun=s=>{const ms=[...s.matchAll(/^def ([A-Za-z0-9_]+)\(/gm)];return ms.map((m,i)=>({name:m[1],text:s.slice(m.index,ms[i+1]?.index??s.length)}));},old=fun(I.original_controller),now=fun(I.controller);
ok("same72 functions",old.length===72&&eq(old.map(x=>x.name),now.map(x=>x.name)));
const allowed=["validate_zero_entry_evidence","configure_deadline","preflight","upload_package","api","root_binding_expected","root_file_creation_authority"];
ok("exact seven changed functions",eq(old.filter((x,i)=>x.text!==now[i].text).map(x=>x.name),allowed));
for(let i=0;i<old.length;i++)if(!allowed.includes(old[i].name))ok("literal "+old[i].name,old[i].text===now[i].text);
ok("whole delta basis",eq(D.basis,identity(I.original_controller))&&eq(D.current,identity(I.controller)));
let forward=I.original_controller,inverse=I.controller;
for(const e of D.edits){ok("delta old span "+e.scope,I.original_controller.slice(e.old_character_start,e.old_character_end)===e.before);ok("delta new span "+e.scope,I.controller.slice(e.new_character_start,e.new_character_end)===e.after);}
for(const e of D.edits.slice().reverse()){forward=forward.slice(0,e.old_character_start)+e.after+forward.slice(e.old_character_end);inverse=inverse.slice(0,e.new_character_start)+e.before+inverse.slice(e.new_character_end);}
ok("exact whole forward and inverse",forward===I.controller&&inverse===I.original_controller);
const target=C.sources[0],previous=OC.sources[0],contract=P.source_contracts[0],source="11f662e83c3c16df27b27e6f4b54f593f7ec8532";
ok("one unchanged source",C.sources.length===1&&target.source_identity.git_blob===source&&eq(target.source_identity,previous.source_identity)&&target.full_source_utf8===previous.full_source_utf8);
for(const key of ["module","imports","exact_ordered_audit_names","exact_ordered_imported_audit_names","verification_scope","proof_claim","predecessor","source_review"])ok("literal source contract "+key,eq(target[key],previous[key]));
ok("continued zero entry",target.entry_kind==="ORIGINAL_UNCHANGED_ZERO_ENTRY_CONTINUATION"&&target.native_entries_at_preparation===0&&target.original_zero_entry.original_status==="UNENTERED_INFRASTRUCTURE_STOP");
ok("same selected scope",eq(C.audit_vector,[4])&&eq(C.selected_target_dependencies,[])&&C.copied_context_count===20&&C.actual_selected_required_union===20&&C.retained_unused_providers===0);
ok("original distinct current run policy",P.original_run_id==="53231315841"&&P.original_job_id===164844842802&&P.original_terminal_status==="UNENTERED_INFRASTRUCTURE_STOP"&&!P.original_admission_accepted&&P.maximum_total_compiler_entries_per_source===1&&!P.recursive_continuation);
ok("original frozen namespace preserved",O.status==="ROOT_FROZEN_FOR_ONE_EXECUTION"&&O.workflow_path===P.original_workflow_path&&O.claim_marker===P.original_claim_marker&&eq(O.controller_identity,P.pins.original_controller));
ok("original actual terminal metadata",T.run.id===53231315841&&T.run.run_attempt===1&&T.run.status==="completed"&&T.run.conclusion==="failure"&&T.run.head_sha===P.original_head&&T.jobs.jobs.length===1&&T.jobs.jobs[0].id===P.original_job_id&&T.jobs.jobs[0].status==="completed"&&T.artifacts.artifacts.length===4);
ok("original zero entry record",S.exception_stage==="WAIT_FOR_ROOT_EXACT_ORIGINAL_RUN_BINDINGS"&&S.exception.message==="No unique Root create-file admission block exists"&&eq(S.root_bindings,{})&&S.targets.length===1&&S.targets[0].status===P.original_terminal_status&&S.targets[0].invocations===0&&S.targets[0].original_entry===null&&eq(S.targets[0].blocked_by,[]));
ok("Root zero entry adoption",A.native_invocations===0&&A.root_created_original_global_binding===true&&eq(A.summary,P.pins.terminal_summary)&&eq(A.original_creation_custody,P.pins.original_creation_custody));
ok("full original supported creation",K.tool==="mcp__codex_apps__github_create_file"&&K.source_git_blob===source&&K.arguments.content===I.original_binding&&K.arguments.path===contract.original_global_path&&K.original_response.isError===false&&K.original_response.structuredContent.commit_sha===contract.original_binding_commit&&K.full_creation_commit.files.length===1&&K.full_creation_commit.files[0].status==="added"&&K.full_file_readback.structuredContent.content===I.original_binding);
ok("original binding and attempt",oldBinding.run_id===P.original_run_id&&eq(oldBinding.manifest,P.pins.original_manifest)&&rawAdmission.run_id===P.original_run_id&&rawAdmission.entries.length===1&&rawAdmission.entries[0].response.commit_sha===contract.original_binding_commit);
const frames=parseEvidenceFrames(j("original_endpoint").structuredContent.content,H);
ok("nine exact original frames",frames.length===9&&frames.find(f=>f.label==="cohort/final-summary.json").raw===I.terminal_summary&&!frames.some(f=>f.label.startsWith("source-entry/")||f.label.startsWith("target001")));
const fn=n=>now.find(f=>f.name===n).text,oldfn=n=>old.find(f=>f.name===n).text,route='        or path == "/contents/'+P.continuation_entry_prefix+'/'+source+'.json?ref=main"\n';
ok("one exact additional API route",fn("api").replace(route,"")===oldfn("api"));
ok("literal policy guard60",P.per_native_guard_metadata_seconds===60);
ok("conservative per-stage reserve120",fn("configure_deadline").includes("target_reserve = 3 * 1200 + 2 * upload + 120 + 120 + 3 * 120")&&B.deadline.target_reserve===5620&&B.deadline.entry_cutoff_offset===13170&&B.deadline.actual_guard_limit_per_stage_seconds===60&&B.deadline.reserved_guard_per_stage_seconds===120);
ok("unchanged process limits",eq(M.limits,O.limits)&&M.cohort_budget_seconds===19800&&M.job_timeout_seconds===21600);
ok("GET bound",B.api.conservative_GET_bound===140&&B.api.normal_first_poll_all_PASS_GETs===92&&M.read_only_route.conservative_ungated_GET_bound===140&&M.read_only_route.normal_all_PASS_GETs===92);
ok("authority and admission field counts",eq(M.root_binding_details.source_binding_exact_field_counts,[36])&&M.root_binding_details.admission_exact_keys.length===8&&fn("root_file_creation_authority").includes('"zero_entry_adoption", "entries"'));
ok("continued source activation",I.controller.includes("CONTINUED_SOURCES = TARGET_SOURCES")&&eq(M.source_selection.continued_target_indices,[1])&&eq(M.source_selection.fresh_target_indices,[]));
ok("current code hash bound",eq(M.controller_identity,identity(I.controller))&&eq(M.root_binding_details.typed_renderer,identity(I.renderer))&&eq(M.execution_budget.model,identity(I.budget)));
return{schema:"ROOT_COLLISION_HELD_ZERO_CURRENT_INPUT_CHECKS_V1",checks:rows,count:rows.length,failures:rows.filter(x=>!x.pass),python_or_native_executed:false,scope:"Exact current data/control joins and preserved original zero-entry; no mathematical acceptance."};
}
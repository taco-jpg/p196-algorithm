function reviewNative60Terminal59Helper(C,H){
const checks=[],add=(name,ok,detail)=>checks.push({name,ok:!!ok,...(detail===undefined?{}:{detail})});
const stable=x=>Array.isArray(x)?x.map(stable):x&&typeof x==="object"?Object.fromEntries(Object.keys(x).sort().map(k=>[k,stable(x[k])])):x;
const eq=(a,b)=>JSON.stringify(stable(a))===JSON.stringify(stable(b));
const F=C.artifacts,A=F.api.parsed,I=F.interface.parsed,V=F.inverse.parsed,S=F.source.raw,G={...I.inherited_required_global_values,...I.new_required_global_values};
const record=F.record.parsed,adoption=F.adoption.parsed,prior=F.manifest.parsed,R0=F.registry1022.parsed,R=F.registry1038.parsed,B=F.batch.parsed,L0=F.ledger683.parsed,LN=F.native708.parsed,L=F.global710.parsed;
const pin=(name,raw,p)=>{add(name+"_format",/^[0-9a-f]{40}$/.test(p.git_blob));add(name+"_bytes",H.utf8ByteLength(raw)===p.bytes);add(name+"_sha256",H.sha256Text(raw)===p.sha256)};
for(const[k,v]of Object.entries(F)){pin("artifact_"+k,v.raw,v.identity);add("artifact_"+k+"_readback",v.readback===true)}
add("new_whole_source",A.full_source===S&&eq(A.helper_source,F.source.identity));
add("new_interface",eq(A.full_interface,I)&&eq(A.interface,F.interface.identity));
add("new_inverse",eq(A.full_inverse,V)&&eq(A.whole_inverse,F.inverse.identity));
add("old_whole_function",A.parent_full_function===F.parent_function.raw&&V.old_function.full_source===F.parent_function.raw);
add("parent_controller_pin",eq(A.parent_controller,F.parent_controller.identity));
add("old_whole_parent_contains",F.parent_controller.raw.split(F.parent_function.raw).length===2);
add("inverse_names",V.old_function.name==="original58_terminal_evidence_guard"&&V.new_function.name==="original59_terminal_evidence_guard");
add("inverse_sources",eq(V.old_function.source,F.parent_function.identity)&&eq(V.new_function.source,F.source.identity));
add("inverse_count62",V.operation_count===62&&V.operations.length===62);
let working=F.parent_function.raw;
for(let i=0;i<V.operations.length;i++){const o=V.operations[i];add("forward_region_"+i,working.slice(o.offset_utf16,o.offset_utf16+o.before.length)===o.before);working=working.slice(0,o.offset_utf16)+o.after+working.slice(o.offset_utf16+o.before.length)}
add("whole_forward_exact",working===S);
for(let i=V.operations.length-1;i>=0;i--){const o=V.operations[i];add("reverse_region_"+i,working.slice(o.offset_utf16,o.offset_utf16+o.after.length)===o.after);working=working.slice(0,o.offset_utf16)+o.before+working.slice(o.offset_utf16+o.after.length)}
add("whole_reverse_exact",working===F.parent_function.raw);
const refs=[...new Set(S.match(/\bNATIVE\d+_[A-Z0-9_]+\b/g))].sort();
add("all_required_globals",eq(refs,[...I.required_globals].sort())&&refs.length===43);
add("explicit_global_partitions",Object.keys(I.new_required_global_values).length===34&&Object.keys(I.inherited_required_global_values).length===9&&Object.keys(G).length===43);
for(const[k,v]of Object.entries(I.inherited_required_global_values)){
const rows=F.parent_controller.raw.split("\n").filter(l=>l.startsWith(k+" =")||l.startsWith(k+"="));
add(k+"_one_parent_assignment",rows.length===1);
let actual;try{actual=JSON.parse(rows[0].slice(rows[0].indexOf("=")+1).trim())}catch{}
add(k+"_unchanged_literal",eq(actual,v));
}
add("empty_current_cohort",eq(G.NATIVE60_TARGETS,[])&&eq(I.disabled_current_selection,[]));
add("new_signature",S.startsWith("def original59_terminal_evidence_guard(m,record,previous,registry1022,consumed683):\n"));
add("helper_single_definition",(S.match(/^def /gm)||[]).length===1);
add("no_process_or_ref_invocation",!/\b(?:Popen|subprocess|exec|eval|os\.system|update_ref|create_ref)\s*\(/.test(S));
add("parent_function_preserved_claim",V.historical_parent_unchanged===true);
for(const[name,key]of[
["NATIVE59_RECORD_PIN","record"],["NATIVE60_ADOPTION_PIN","adoption"],["NATIVE60_REGISTRY_PIN","registry1038"],["NATIVE59_REGISTRY_PIN","registry1022"],["NATIVE59_CUMULATIVE_PIN","ledger683"],["NATIVE59_TERMINAL_CUMULATIVE_PIN","native708"],["NATIVE60_CUMULATIVE_PIN","global710"],
["NATIVE59_ORIGINAL_CONTROLLER_PIN","parent_controller"],["NATIVE59_ORIGINAL_MANIFEST_PIN","manifest"],["NATIVE59_ORIGINAL_BATCH_PIN","batch"],["NATIVE59_ORIGINAL_AUTHORIZATION_PIN","authorization"],["NATIVE59_ORIGINAL_OBSERVATION_PIN","observation"],
["NATIVE59_FILE_INDEX_PIN","file_index"],["NATIVE59_IMMUTABLE_PUBLICATION_PIN","publication"],["NATIVE59_RECONCILIATION_PIN","root_checks"],["NATIVE60_STOCK3_RECORD_PIN","stock3_record"],["NATIVE60_STOCK4_RECORD_PIN","stock4_record"],["NATIVE60_STOCK3_CUMULATIVE_PIN","stock684"],["NATIVE60_STOCK_SNAPSHOT_PIN","stock685"]
])add(name+"_exact_input",eq(G[name],F[key].identity));
for(const[name,key]of[["record","record"],["adoption","adoption"],["native708","native708"],["global710","global710"]]){
add("api_canonical_"+name+"_pin",eq(A.canonical[name].pin,F[key].identity));add("api_canonical_"+name+"_value",eq(A.canonical[name].value,F[key].parsed));
}
add("api_canonical_registry",eq(A.canonical.registry,F.registry1038.identity));
for(const k of["manifest","controller","authorization","batch","restore","sdk"])add("api_control_"+k,eq(A.original_control_bindings[k],F[k==="controller"?"parent_controller":k].identity));
const expectedCounts={selected:74,pass:16,rejected:9,timeout:0,uninvoked:49,consumed:25,unknown:0,clean_audits:85,accepted_before:1022,accepted_after:1038,consumed_before:683,consumed_after_native:708,consumed_after_global:710,new_object_bytes:21772992};
add("canonical_counts_exact",eq(record.counts,expectedCounts)&&eq(adoption.counts,expectedCounts));
add("record_schema_status",record.schema==="P196_NATIVE59_CANONICAL_ORIGINAL_DISPOSITIONS_V1"&&record.status==="ROOT_ACCEPTED_ORIGINAL59_RECONCILED_NO_REPLAY");
add("canonical_root_adoption",record.adoption_authorized===true&&record.root_adoption_required===false&&adoption.adoption_authorized===true&&adoption.root_adoption_required===false);
add("canonical_run_identity",record.original_run===52832473395&&record.original_run===G.NATIVE59_ORIGINAL_RUN&&record.original_job===163545394901&&record.original_job===G.NATIVE59_ORIGINAL_JOB&&record.original_head===G.NATIVE59_ORIGINAL_HEAD&&record.attempt===1);
add("canonical_git_only_refs",eq(record.controller,{git_blob:G.NATIVE59_ORIGINAL_CONTROLLER_PIN.git_blob})&&eq(record.manifest,{git_blob:G.NATIVE59_ORIGINAL_MANIFEST_PIN.git_blob}));
for(const[field,name]of[["verification","NATIVE59_RECONCILIATION_PIN"],["independent_peer","NATIVE59_INDEPENDENT_PEER_PIN"],["independent_review","NATIVE59_INDEPENDENT_REVIEW_PIN"],["source_evidence","NATIVE59_SOURCE_EVIDENCE_PIN"],["accepted_registry_after","NATIVE60_REGISTRY_PIN"],["consumption_after","NATIVE60_CUMULATIVE_PIN"],["file_index","NATIVE59_FILE_INDEX_PIN"],["immutable_publication","NATIVE59_IMMUTABLE_PUBLICATION_PIN"]])add("record_"+field,eq(record[field],G[name]));
add("record_evidence_root",record.physical_evidence_commit===G.NATIVE59_EVIDENCE_COMMIT&&record.evidence_root===G.NATIVE59_EVIDENCE_ROOT);
add("record_scope",record.provider_source_invocations===0&&record.source_invocations===25&&record.p196==="OPEN");
add("prior_manifest_exact1022",eq(prior.providers,R0)&&prior.provider_count===1022&&R0.length===1022);
add("prior_manifest_exact74",prior.subjects.length===74&&eq(prior.subjects.map(s=>s.source.git_blob),G.NATIVE59_TARGETS));
add("limits_unraised",eq(prior.limits,{timeout_seconds:1200,address_space_bytes:6442450944,jobs:1})&&I.retained_limits.timeout_seconds===1200&&I.retained_limits.address_space_bytes===6442450944&&I.retained_limits.jobs===1);
const fileIndex=F.file_index.parsed,files=new Map(fileIndex.files.map(x=>[x.path,x])),published=F.publication.parsed;
const pinOf=x=>({git_blob:x.git_blob,bytes:x.bytes,sha256:x.sha256});
add("index_unique1413",fileIndex.files.length===1413&&files.size===1413&&fileIndex.file_count===1413);
const originalFiles=fileIndex.files.filter(x=>x.path.startsWith("originals/"));
add("original1405_bytes",originalFiles.length===1405&&fileIndex.original_file_count===1405&&originalFiles.reduce((n,x)=>n+x.bytes,0)===105198272&&fileIndex.original_uncompressed_bytes===105198272);
for(const[path,key]of[
["originals/RESTORE_MANIFEST.json","manifest"],["originals/BATCH_RECEIPT.json","batch"],["originals/RESTORE_RECEIPT.json","restore"],["originals/AUTHORIZATION.json","authorization"],["originals/OFFICIAL_SDK_IMPORTS.json","sdk"],["originals/OFFLINE_HISTORY_OBSERVATION.json","observation"],["originals/CUMULATIVE_CONSUMPTION.json","ledger683"],
["metadata/native_run.json","run"],["metadata/native_job.json","job"],["metadata/native_job_normalized.json","normalized_job"],["metadata/original_artifact.json","artifact"],["metadata/recovery_activation.json","recovery"]
])add("indexed_"+path,files.has(path)&&eq(pinOf(files.get(path)),F[key].identity));
add("publication_counts",published.published_files.length===441&&published.zip_only_files.length===973&&published.published_file_count===441&&published.zip_only_file_count===973);
const publicationRows=[...published.published_files,...published.zip_only_files];
add("publication_unique",new Set(publicationRows.map(x=>x.path)).size===1414);
for(const x of publicationRows)add("publication_pin_"+x.path,eq(pinOf(x),x.path==="FILE_INDEX.json"?F.file_index.identity:pinOf(files.get(x.path))));
add("publication_no_source_action",published.compiler_or_provider_invocations===0&&published.git_ref_updates===0&&published.issue_or_comment_writes===0&&published.original_batch_synthesized===false&&published.automatic_retry===false);
add("publication_zip_binding",eq(published.whole_original_zip,pinOf(record.artifact))&&eq(pinOf(files.get("original_artifact.zip")),pinOf(record.artifact)));
const run=F.run.parsed,job=F.job.parsed,artifact=F.artifact.parsed,auth=F.authorization.parsed;
for(const[k,v]of Object.entries({id:52832473395,run_number:59,run_attempt:1,head_sha:G.NATIVE59_ORIGINAL_HEAD,workflow_id:472486473,status:"completed",conclusion:"failure",event:"push"}))add("run_"+k,run[k]===v);
for(const[k,v]of Object.entries({id:163545394901,run_id:52832473395,name:"originals",status:"completed",conclusion:"failure",head_sha:G.NATIVE59_ORIGINAL_HEAD,run_attempt:1}))add("job_"+k,job[k]===v);
add("normalized_job_exact_raw_projection",eq(F.normalized_job.parsed,Object.fromEntries(["id","name","status","conclusion","run_id","steps"].map(k=>[k,job[k]]))));
add("artifact_exact",artifact.id===18274729296&&artifact.id===G.NATIVE59_ORIGINAL_ARTIFACT_ID&&artifact.size_in_bytes===26059654&&artifact.size_in_bytes===G.NATIVE59_ORIGINAL_ARTIFACT_BYTES&&artifact.digest==="sha256:"+G.NATIVE59_ORIGINAL_ARTIFACT_SHA256&&artifact.workflow_run.id===52832473395&&artifact.workflow_run.head_sha===G.NATIVE59_ORIGINAL_HEAD);
add("artifact_name_exact",artifact.name==="p196-494839-native311-52832473395-1");
for(const[k,v]of Object.entries({owner:"/root",targets:G.NATIVE59_TARGETS,head:G.NATIVE59_ORIGINAL_HEAD,plan_parent:G.NATIVE59_ORIGINAL_STAGE,run_id:"52832473395",manifest_sha256:F.manifest.identity.sha256,selection_pin:G.NATIVE59_SELECTION_PIN,continuation_pin:G.NATIVE59_CONTINUATION_PIN,accepted_provider_count:1022,cumulative_consumed_count:683,accepted_provider_invocations:0,previous_original_run:G.NATIVE58_ORIGINAL_RUN,previous_original_job:G.NATIVE58_ORIGINAL_JOB,native58_record:G.NATIVE58_RECORD_PIN,native58_adoption:G.NATIVE59_ADOPTION_PIN,current_cumulative_consumption:G.NATIVE59_CUMULATIVE_PIN}))add("authorization_"+k,eq(auth[k],v));
add("observation_exact_execution",eq(F.observation.parsed.controller,F.parent_controller.identity)&&F.observation.parsed.manifest_sha256===F.manifest.identity.sha256);
add("sdk_exact_modules",F.sdk.parsed.status==="PINNED_OFFICIAL_RUNTIME_MODULES"&&eq(F.sdk.parsed.modules.map(x=>x.module||x.name),["Std","Lean"]));
add("sdk_runtime_pin",eq(F.sdk.parsed.runtime_archive,prior.runtime.archive)&&eq(F.sdk.parsed.executable,prior.runtime.executable));
const restoreExpected={status:"EXACT_ACCEPTED_COPIES",accepted_compiler_invocations:0,accepted_kernel_replays:0,objects:R0.map(x=>({module:x.module,source:x.source,object:x.object,mode:"0444",provider:x.provider.kind}))};
add("restore_full1022_no_replay",eq(F.restore.parsed,restoreExpected));
add("prior_683_unique",L0.consumed_source_ids.length===683&&new Set(L0.consumed_source_ids).size===683);
const evidence=new Map(C.dispositionEvidence.map(x=>[x.index,x])),passes=[],rejected=[],blocked=[];
for(const d of record.dispositions){
const target=prior.subjects[d.index],e=evidence.get(d.index),prefix="originals/source_"+d.index+"/";
add("disposition_"+d.index+"_target",d.module===target.module&&eq(d.source,target.source));
for(const[name,v]of Object.entries(e))if(name!=="index"&&v){pin("evidence_"+d.index+"_"+name,v.raw,v.identity);add("evidence_"+d.index+"_"+name+"_readback",v.readback===true)}
const mappedFiles=Object.fromEntries([...files.values()].filter(x=>x.path.startsWith(prefix)).sort((a,b)=>a.path.localeCompare(b.path)).map(x=>[x.path.slice(prefix.length),pinOf(x)]));
add("disposition_"+d.index+"_all_files",eq(d.files,mappedFiles));
if(d.classification==="EXPLICIT_UNINVOKED"){
blocked.push(d);
add("uninvoked_"+d.index+"_shape",d.raw_status==="UNINVOKED_MISSING_ACCEPTED_SUPPLIER"&&d.invocations===0&&d.receipt===null&&!!e.uninvoked&&!e.marker&&!e.receipt);
add("uninvoked_"+d.index+"_original",eq(e.uninvoked.parsed,{status:d.raw_status,module:d.module,source:d.source,missing_modules:d.missing_modules,original_invocations:0}));
add("uninvoked_"+d.index+"_unconsumed",!L.consumed_source_ids.includes(d.source.git_blob));
continue;
}
const r=e.receipt?.parsed,m=e.marker?.parsed;
add("consumed_"+d.index+"_whole_original",d.classification==="CONSUMED_COMPLETE"&&d.invocations===1&&eq(d.receipt,e.receipt?.identity)&&eq(m?.target,target));
add("consumed_"+d.index+"_marker",m?.status==="CONSUMED_BEFORE_PROCESS_ENTRY"&&m.reentry_allowed===false&&m.unknown_outcome_requires_preservation===true&&eq(m.limits,prior.limits));
add("consumed_"+d.index+"_receipt",r?.schema==="P196_SINGLE_NEW_CLOUD_ORIGINAL_V1"&&r.module===d.module&&eq(r.source,d.source)&&r.status===d.raw_status&&r.original_invocations===1&&r.accepted_provider_invocations===0&&eq(r.limits,prior.limits));
add("consumed_"+d.index+"_raw_streams",eq(r.stdout,{bytes:e.stdout?.identity.bytes,sha256:e.stdout?.identity.sha256})&&eq(r.stderr,{bytes:e.stderr?.identity.bytes,sha256:e.stderr?.identity.sha256}));
add("consumed_"+d.index+"_barrier",L.consumed_source_ids.includes(d.source.git_blob)&&!L0.consumed_source_ids.includes(d.source.git_blob));
if(d.raw_status==="PASS"){
passes.push(d);
add("pass_"+d.index+"_exit_object",r.exit_code===0&&r.adoptable_object===true&&eq(d.object,r.candidate_object)&&eq(d.ordered_audits,r.printed_axioms));
add("pass_"+d.index+"_installed",!!e.installed&&eq(e.installed.parsed,{module:d.module,source:d.source,object:r.candidate_object,audits:r.printed_axioms,mode:"0444",accepted_provider_invocations:0}));
add("pass_"+d.index+"_audit_order",eq(r.printed_axioms.map(x=>x.declaration),target.audits));
add("pass_"+d.index+"_standard_axioms",r.printed_axioms.every(x=>x.axioms.every(a=>["propext","Classical.choice","Quot.sound"].includes(a))));
}else{
rejected.push(d);
add("reject_"+d.index+"_never_adopted",d.raw_status==="REJECTED"&&r.exit_code===1&&r.adoptable_object===false&&!e.installed&&d.exit_code===1&&d.stderr_text===e.stderr.raw);
}
}
add("all74_outcomes",record.dispositions.length===74&&passes.length===16&&rejected.length===9&&blocked.length===49);
add("exact85_ordered_audits",passes.reduce((n,x)=>n+x.ordered_audits.length,0)===85);
add("batch_receipts_exact",eq(B.results,record.dispositions.filter(d=>d.invocations===1).map(d=>evidence.get(d.index).receipt.parsed)));
add("batch_blocked_exact",eq(B.blocked,blocked.map(d=>evidence.get(d.index).uninvoked.parsed))&&eq(B.uninvoked,blocked.map(d=>d.source.git_blob)));
add("batch_installation_exact",eq(B.installed_new_suppliers,passes.map(d=>evidence.get(d.index).installed.parsed)));
add("batch_boundaries",B.selected_source_count===74&&B.accepted_provider_invocations===0&&B.automatic_reentry_allowed===false);
const expectedObjects=passes.map(d=>({index:d.index,module:d.module,source:d.source,object:d.object,receipt:d.receipt,printed_axioms:d.ordered_audits}));
add("record_new_objects_exact",eq(record.new_objects,expectedObjects));
add("adopted_indices_exact",eq(adoption.adoptions.map(x=>x.index),[0,1,2,4,5,6,7,17,23,25,30,40,41,53,71,73]));
for(const x of adoption.adoptions){
const d=passes.find(p=>p.index===x.index),target=prior.subjects[x.index],e=evidence.get(x.index),rp=R.find(r=>r.module===x.module);
add("adoption_"+x.index+"_source_object",d&&x.module===d.module&&eq(x.source,d.source)&&eq(x.object,d.object));
add("adoption_"+x.index+"_receipt_marker",eq(x.original_receipt,e.receipt.identity)&&eq(x.source_consumed,e.marker.identity)&&eq(x.installed_supplier,e.installed.identity));
add("adoption_"+x.index+"_stdout_stderr_audits",eq(x.stdout,e.stdout.identity)&&eq(x.stderr,e.stderr.identity)&&eq(x.audits,d.ordered_audits));
add("adoption_"+x.index+"_provider",eq(x.provider,rp)&&eq(rp.source,target.source)&&eq(rp.imports,target.imports)&&eq(rp.object,d.object));
add("adoption_"+x.index+"_provenance",rp.provider.kind==="direct_authenticated_git_blob"&&rp.provider.original_run===52832473395&&rp.provider.original_job===163545394901&&rp.provider.receipt_mode==="native"&&rp.provider.adoptable_object_required===true&&eq(rp.provider.receipt,d.receipt)&&eq(rp.provider.object_blob,d.object));
}
add("registry_whole_order1038",R.length===1038&&eq(R,[...R0,...adoption.adoptions.map(x=>x.provider)]));
add("registry_no_duplicate",new Set(R.map(x=>x.module)).size===1038);
add("provider_bytes_exact",R0.reduce((n,x)=>n+x.object.bytes,0)===646905040&&R.reduce((n,x)=>n+x.object.bytes,0)===668678032&&passes.reduce((n,x)=>n+x.object.bytes,0)===21772992);
const verification=F.root_checks.parsed;
add("root_verification_exact",verification.schema==="P196_ROOT_ORIGINAL59_ACCEPTANCE_CHECKS_V1"&&verification.checks===806&&verification.details.length===806&&verification.findings.length===0&&verification.details.every(x=>x.ok===true)&&eq(verification.summary,{pass:16,rejected:9,uninvoked:49,clean_audits:85,registry:1038,consumption:708}));
const consumed59=record.dispositions.filter(d=>d.invocations===1).map(d=>d.source.git_blob);
add("native708_exact_order",LN.count===708&&LN.prior_count===683&&LN.added_count===25&&eq(LN.additions,consumed59)&&eq(LN.consumed_source_ids,[...L0.consumed_source_ids,...consumed59]));
add("native708_historical_annotation",LN.schema==="P196_ORIGINAL59_NATIVE_CONSUMPTION_DELTA_PROPOSAL_V1"&&LN.status==="PROPOSAL_NOT_CANONICAL"&&LN.qualification==="Native59 exact frozen basis683 plus25 newly invoked identities. Later Stock3/Stock4 identities require a separate Root-owned merge; this is not a current global-ledger claim.");
add("native708_basis",eq(LN.basis,F.ledger683.identity)&&LN.original_run===52832473395&&new Set(LN.consumed_source_ids).size===708);
const stockIds=["35ab02b75ea18b46ba0f939174518c887eaa3151","ca6c3b8753b26d0509ce14e23103ba21fa4f18c2"];
add("stock_global_literal",eq(G.NATIVE60_STOCK_CONSUMED_IDS,stockIds));
for(let i=0;i<2;i++){
const n=i+3,s=F["stock"+n+"_record"].parsed,r=F["stock"+n+"_receipt"].parsed,m=F["stock"+n+"_consumed_marker"].parsed;
add("stock"+n+"_source",s.source.git_blob===stockIds[i]&&eq(s.source,r.source)&&eq(s.source,m.target.source));
add("stock"+n+"_record_boundary",s.source_reentry_allowed===false&&s.run_attempt===1);
add("stock"+n+"_marker",m.status==="CONSUMED_BEFORE_PROCESS_ENTRY"&&m.run_id===s.run_id&&m.head===s.head&&m.run_attempt===1&&m.automatic_retry_allowed===false&&m.unknown_outcome_requires_preservation===true);
add("stock"+n+"_scope",m.result_class==="STOCK_LEAN_SOURCE_AND_AXIOM_VERIFICATION_ONLY"&&r.result_class===m.result_class&&eq(m.target.imports,["Lean"])&&m.target.module===r.module&&r.separate_replay_or_imported_type_acceptance===false);
add("stock"+n+"_limits_command",eq(m.limits,prior.limits)&&eq(r.limits,prior.limits)&&eq(m.command,r.command)&&m.command.length===6&&eq(m.command.slice(1,4),["-j","1","-o"])&&m.command.at(-1)===m.target.relative_source);
add("stock"+n+"_invocation",r.schema==="P196_SEPARATE_STD_ORIGINAL_V1"&&r.original_invocations===1&&r.accepted_provider_invocations===0&&r.project_provider_restorations===0);
add("stock"+n+"_streams",eq(r.stdout,F["stock"+n+"_stdout"].identity)&&eq(r.stderr,F["stock"+n+"_stderr"].identity)&&eq(s.stdout,r.stdout)&&eq(s.stderr,r.stderr));
if(n===3){
add("stock3_rejected_scope",s.status==="REJECTED_MEASURED_OUT_OF_MEMORY"&&s.scope===m.result_class&&s.accepted===false&&s.object===null&&r.status==="REJECTED"&&r.exit_code===1&&s.actual_exit===1&&r.adoptable_within_stock_scope===false&&!Object.hasOwn(r,"candidate_object")&&eq(s.ordered_axiom_reports,[]));
add("stock3_not_project",s.native59_frozen_683_modified===false&&s.canonical_project_registry_count===1022);
}else{
add("stock4_pass_stock_only",s.status==="PASS_STOCK_SOURCE_AND_AXIOM_SCOPE"&&s.accepted_within_stock_scope===true&&s.project_registry_promotion===false&&s.same_object_replay_or_imported_type_audit===false&&s.original_source35ab_remains_consumed===true);
add("stock4_exact_original",s.original_failure_record===F.stock3_record.identity.git_blob&&r.status==="PASS"&&r.exit_code===0&&r.adoptable_within_stock_scope===true&&eq(r.candidate_object,s.object)&&eq(r.printed_axioms,s.ordered_axiom_reports));
add("stock4_ordered_audit",r.printed_axioms.length===1&&eq(r.printed_axioms.map(x=>x.declaration),m.target.audits)&&r.printed_axioms[0].axioms.every(x=>["propext","Classical.choice","Quot.sound"].includes(x)));
}
add("stock"+n+"_excluded_native_project",!LN.consumed_source_ids.includes(stockIds[i])&&!R.some(x=>x.source.git_blob===stockIds[i]));
}
add("stock684_order",F.stock684.parsed.count===684&&eq(F.stock684.parsed.consumed_source_ids,[...L0.consumed_source_ids,stockIds[0]]));
const snapshot=F.stock685.parsed;
add("stock685_order",snapshot.count===685&&eq(snapshot.consumed_source_ids,[...L0.consumed_source_ids,...stockIds]));
add("stock685_historical_annotation",snapshot.schema==="P196_ROOT494839_STOCK_OVERLAY_CONSUMPTION_V1"&&snapshot.status==="KNOWN_STOCK_APPEND_PENDING_NATIVE59_RECONCILIATION"&&snapshot.native59_dispositions==="UNRESOLVED_ORIGINAL_ARTIFACT_RECOVERY_REQUIRED"&&snapshot.complete_global_consumption_claim===false);
add("stock685_basis",eq(snapshot.basis_previous_ledger,F.stock684.identity)&&eq(snapshot.std4,F.stock4_record.identity));
add("global710_order",L.count===710&&new Set(L.consumed_source_ids).size===710&&eq(L.consumed_source_ids,[...LN.consumed_source_ids,...stockIds]));
add("global710_bases",eq(L.basis_native59,F.native708.identity)&&eq(L.basis_native59_prior,{git_blob:F.ledger683.identity.git_blob,count:683})&&eq(L.basis_stock_overlay,F.stock685.identity));
add("global710_exact_status",L.schema==="P196_ROOT494839_CONSUMED_SOURCES_V1"&&L.status==="CANONICAL_AFTER_ORIGINAL59_AND_STOCK4"&&L.automatic_reentry_allowed===false);
add("global710_native_summary",eq(L.native59,{original_run:52832473395,original_job:163545394901,added:25,explicit_uninvoked:49,unknown:0}));
add("global710_stock_entries",eq(L.stock3,{source:stockIds[0],status:"CONSUMED_REJECTED_OOM",record:{git_blob:F.stock3_record.identity.git_blob}})&&eq(L.stock4,{source:stockIds[1],status:"CONSUMED_PASS_STOCK_ONLY",record:F.stock4_record.identity}));
const fragments=[
["canonical_no_replay",'record["status"]=="ROOT_ACCEPTED_ORIGINAL59_RECONCILED_NO_REPLAY"'],
["joined_git_only_controller",'record["controller"]=={"git_blob":NATIVE59_ORIGINAL_CONTROLLER_PIN["git_blob"]}'],
["joined_git_only_manifest",'record["manifest"]=={"git_blob":NATIVE59_ORIGINAL_MANIFEST_PIN["git_blob"]}'],
["explicit_zero_unknown",'"consumed":25,"unknown":0,"clean_audits":85'],
["retained_prior_registry",'previous["providers"]==registry1022'],
["whole_source_selection",'[x["source"]["git_blob"] for x in previous["subjects"]]==NATIVE59_TARGETS'],
["indexed_sdk",'pin_of(files["originals/OFFICIAL_SDK_IMPORTS.json"])==NATIVE59_ORIGINAL_INPUTS["sdk"]'],
["original_artifact_digest",'zip_pin["sha256"]==NATIVE59_ORIGINAL_ARTIFACT_SHA256'],
["publication_no_synthetic",'publication["automatic_retry"] is False and publication["original_batch_synthesized"] is False'],
["zip_safe_components",'part.lower()!=".git" for part in parts'],
["zip_member_bound",'0<=entry.file_size<=128*1024*1024'],
["zip_total_bound",'require(total<=1024*1024*1024'],
["zip_entry_bound",'require(0<len(entries)<=10000'],
["zip_regular_only",'kind in (0,0o100000,0o040000)'],
["zip_complete_set",'require(members==original_paths and total==index["original_uncompressed_bytes"]'],
["immutable_previous_ledger",'check(prior_ledger_raw,files[paths["previous_ledger"]]'],
["restore_no_replays",'"accepted_kernel_replays":0'],
["sdk_availability",'available={x["module"] for x in registry1022}|set(OFFICIAL_SDK_MODULES)'],
["actual_missing_imports",'missing=[name for name in target["imports"] if name not in available]'],
["blocked_exact",'require(not stopped and observed=={blocked_path} and missing'],
["blocked_shape",'row.update(classification="EXPLICIT_UNINVOKED",raw_status=item["status"],'],
["blocked_no_receipt",'missing_modules=missing,invocations=0,receipt=None)'],
["no_unmarked_object",'installed_path not in observed and object_path not in observed'],
["consume_before_process",'marker["status"]=="CONSUMED_BEFORE_PROCESS_ENTRY" and marker["target"]==target'],
["unknown_no_install",'require(installed_path not in observed,"Unknown original cannot be installed")'],
["raw_streams_required",'require({stdout_path,stderr_path}<=observed'],
["pass_zero_exit_object",'require(result["exit_code"]==0 and result["adoptable_object"] is True and'],
["ordered_axioms",'require(audits(stdout.decode("utf-8"),target["audits"])==result["printed_axioms"]'],
["same_installed_object",'"object":result["candidate_object"],"audits":result["printed_axioms"]'],
["rejected_never_installed",'require(result["adoptable_object"] is False and installed_path not in observed'],
["all_dispositions_exact",'record["dispositions"]==rows and record["source_invocations"]==len(consumed59)'],
["no_missing_as_pass",'not unknown and not stopped and actual_counts["unreached_count"]==0'],
["batch_raw_records",'require(batch=={"results":complete,"selected_source_count":74,'],
["rich_adoption_exact",'require(adoption["adoptions"]==expected_adoptions and len(adopted)==len(passed)==16'],
["registry_order_exact",'registry==registry1022+[row["provider"] for row in expected_adoptions]'],
["object_bytes_checked",'check(get_blob(provider["object_blob"]),result["candidate_object"],"Adopted Original59 object")'],
["preserved_limits",'("runtime","partial_artifact","stdlib_provider","limits","legacy_checkout_archive")'],
["native708_historical_annotation",'"status":"PROPOSAL_NOT_CANONICAL","basis":NATIVE59_CUMULATIVE_PIN'],
["stock_only",'"STOCK_LEAN_SOURCE_AND_AXIOM_VERIFICATION_ONLY"'],
["stock4_no_project",'stock_record["project_registry_promotion"] is False'],
["stock685_historical_annotation",'stock_snapshot["native59_dispositions"]=="UNRESOLVED_ORIGINAL_ARTIFACT_RECOVERY_REQUIRED"'],
["global710_exact",'require(ledger==expected_ledger and'],
["fresh_future_targets",'not set(NATIVE60_TARGETS)&consumed and'],
["no_accepted_replay",'not set(NATIVE60_TARGETS)&{row["source"]["git_blob"] for row in registry}'],
["return_exact",'return rows,registry,consumed']
];
for(const[name,text]of fragments)add("source_clause_"+name,S.includes(text));
add("parent_official_sdk_constant",F.parent_controller.raw.includes('OFFICIAL_SDK_MODULES=("Std","Lean")')||F.parent_controller.raw.includes('OFFICIAL_SDK_MODULES = ("Std","Lean")'));
add("bounded_zip_interface",I.retained_limits.zip_entry_count===10000&&I.retained_limits.zip_member_bytes===134217728&&I.retained_limits.zip_total_expanded_bytes===1073741824);
add("interface_execution_false",I.execution_performed===false&&F.index.parsed.execution_performed===false);
return{schema:"P196_NATIVE60_TERMINAL59_INDEPENDENT_STATIC_CHECKS_V1",qualification:"Independent immutable source/schema/data comparisons only. The Python helper, its predecessor, all controller functions, archive extraction, provider restoration and source proofs were not executed. Binary objects and ZIP contents were not fetched by this review.",checks,summary:{checks:checks.length,findings:checks.filter(x=>!x.ok).length,source_bytes:F.source.identity.bytes,inverse_regions:62,required_globals:43,new_globals:34,inherited_globals:9,original_subjects:74,pass:16,rejected:9,explicit_uninvoked:49,accepted_providers:1038,native_consumed:708,global_consumed:710,ordered_clean_audits:85},findings:checks.filter(x=>!x.ok)};
}

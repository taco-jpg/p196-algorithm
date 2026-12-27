function reviewActual399HighRay28Originals(input,U) {
  const rows=[], own=(o,k)=>Object.prototype.hasOwnProperty.call(o,k);
  const check=(label,ok)=>{rows.push({id:rows.length+1,label,pass:!!ok});};
  const eq=(a,b)=>U.equalLosslessValues(a,b);
  const same=(label,a,b)=>check(label,eq(a,b));
  const norm=r=>({bytes:r.bytes===undefined?r.size:r.bytes,computed_git_blob:r.computed_git_blob||r.git_blob,sha256:r.sha256});
  const pins=(label,a,b)=>same(label,norm(a),norm(b));
  const textHash=body=>U.rawIdentity(U.utf8Encode(body,16777216));
  const authored=f=>JSON.parse(f.body);
  const requireShape=(v,m)=>{if(!v)throw Error(m);};
  const lex=v=>Number.isSafeInteger(v)?String(v):v&&v[U.NUMBER_TAG]&&typeof v.source==="string"?v.source:null;
  const rational=v=>{
    const t=lex(v);requireShape(typeof t==="string","Missing original exact number token");
    const m=/^(-?)(\d+)(?:\.(\d*))?(?:[eE]([+-]?\d+))?$/.exec(t);
    requireShape(m&&t.length<=128,"Invalid bounded original decimal");
    let a=BigInt(m[2]+(m[3]||"")),d=1n;let e=Number(m[4]||0)-(m[3]||"").length;
    requireShape(Math.abs(e)<=128,"Unbounded decimal exponent");
    if(e>=0)a*=10n**BigInt(e);else d=10n**BigInt(-e);
    if(m[1])a=-a;return[a,d];
  };
  const cmp=(a,b)=>{const[x,y]=rational(a),[z,w]=rational(b),v=x*w-z*y;return v<0n?-1:v>0n?1:0;};
  const integer=v=>{const t=lex(v);return typeof t==="string"&&/^\d+$/.test(t)?BigInt(t):null;};
  const fingerprints=[];
  const fingerprint=(label,r)=>{
    check(label+" complete original fingerprint",r&&["size","sha256","git_blob","device","inode","mode","mtime_ns","ctime_ns","links"].every(k=>own(r,k)));
    if(!r)return;
    check(label+" exact byte aliases",Number.isSafeInteger(r.size)&&r.size>=0&&(!own(r,"bytes")||r.bytes===r.size));
    check(label+" full hash shapes",/^[0-9a-f]{40}$/.test(r.git_blob)&&/^[0-9a-f]{64}$/.test(r.sha256));
    check(label+" regular unique file",(r.mode&61440)===32768&&r.links===1);
    for(const k of ["device","inode","mtime_ns","ctime_ns"])check(label+" exact "+k,integer(r[k])!==null&&integer(r[k])>=0n);
    fingerprints.push(label);
  };
  check("genuine-only independent input schema",input.schema==="p196-actual399-high-ray28-independent-original-input-v1"&&input.status==="GENUINE_SAVED_ORIGINALS_ONLY");
  for(const[role,file]of Object.entries(input.files))pins("whole authenticated saved file "+role,textHash(file.body),file.record);
  pins("exact utility",textHash(input.utility.body),input.utility.record);
  const F=input.files,idx=authored(F.index),ni=authored(F.nativeInput),nr=authored(F.nativeResult),hi=authored(F.hostInput),hr=authored(F.hostResult);
  const rr=authored(F.rootReview),closure=authored(F.logClosure),run=authored(F.terminalRun),scope=authored(F.source_scope),priorPeer=authored(F.previous_source_peer);
  const e=ni.external_expected,execution=input.expected_execution,execution5=Object.fromEntries(["source_commit","base_commit","run_id","job_id","attempt"].map(k=>[k,execution[k]]));
  const expectedPins={index:"cbe9870426d418e7090a047f5091c90791e843a1",nativeInput:"0a6d116431e45f4bf098c13d9314d21a35a17755",nativeResult:"19eba47fd137706b62a96edd877f380d85a53c39",hostInput:"7447475a7a0a129317881f15ef0c535ae8d8da0b",hostResult:"dfa7b6769e50c95ea4282d839f8f508dcbf3e885",rootReview:"b3767294b039b04a8786dfe94b09f452623779f6"};
  for(const[k,p]of Object.entries(expectedPins))check("fixed genuine handoff "+k,F[k].record.computed_git_blob===p);
  same("one observed successful execution",execution,{source_commit:"d9929153c8755b7ebf2da85e91a6c3e264a50a89",base_commit:"6a4e5c3ad57001520ed104e6cddb06096da78a6a",run_id:52159488051,job_id:161288815959,attempt:1,terminal_outcome:"SUCCESS"});
  for(const[label,value]of [["index",idx.execution],["host input",hi.execution],["host result",hr.execution],["Root review",rr.execution]])same(label+" same original execution",value,execution);
  same("native result same five current identifiers",nr.execution,execution5);
  same("native externals exact current identifiers",Object.fromEntries(Object.keys(execution).map(k=>[k,e[k]])),execution);
  for(const[key,role]of [["outer_input","hostInput"],["native_input","nativeInput"],["outer_review","hostResult"],["native_review","nativeResult"]])pins("index authenticates "+role,idx[key],F[role].record);
  check("source peer115 reused without rerun",priorPeer.status==="PASS_FOCUSED_INDEPENDENT115_NO_SELECTED_SOURCE_CORRECTION");
  check("literal native producer and scope",F.source_producer.record.computed_git_blob==="97d26360f6dff4a2b0aa0c25a5feabac55300c01"&&F.source_scope.record.computed_git_blob==="29da16565a641849f1e1d11c101d4722abe45d04");
  check("literal native actual reader is supplied but uninvoked",F.source_reader.record.computed_git_blob==="45e07c6ff9c14d48b535798fc99fb02330e96601"&&ni.source_entry==="verifyFoundationHighRay28Actual");
  pins("selected actual reader",ni.source_verifier,F.source_reader.record);
  same("fixed scope original bytes",ni.fixed_scope.body,F.source_scope.body);
  same("fixed inactive original bytes",ni.fixed_binding_template.body,F.source_inactive.body);
  check("two Foundation-only targets",scope.targets.length===2&&scope.targets.every(t=>eq(t.imports,["P196.Foundations.LychrelDigitSums"])));
  same("strict native counts",scope.counts,{fresh_modules:2,new_full_endpoints:2,explicit_arguments:28,source_compiles:2,same_object_replays:2,full_audit_files:2,native_stages:6,retained_parent_objects:1,retained_parent_context_files:2,new_fixed_source_audit_files:4,initial_context_objects:1,initial_context_files:6,final_context_objects:3,final_context_files:8,accepted_dependency_compiles:0,accepted_dependency_replays:0,accepted_dependency_audits:0,infrastructure_compiles:0,canonical_ledger_entries_added:0,primary_explicit_arguments:28,supplemental_explicit_arguments:0,full_audit_examples:2});
  same("fresh independent cohort prior zero",scope.prior_native_costs,{attempts:0,wall_seconds:0,cpu_seconds:0});
  same("strict cumulative1200 caps",scope.native_group_caps,{wall_seconds:1200,cpu_seconds:1200});
  check("unchanged8GiB/j1/audit60",scope.limits.virtual_memory_bytes===8589934592&&scope.limits.threads===1&&scope.limits.per_audit_wall_seconds===60&&scope.limits.default_stack_unchanged===true);
  const completeTextRoles=["terminal_jobs","original_log","activation","root_source_review","fresh_clearance","native_decoder","binding_decoder","artifacts_metadata_original"];
  for(const role of completeTextRoles)pins("embedded genuine host original "+role,textHash(hi[role].body),hi[role].record);
  for(const role of ["fixed_scope","fixed_binding_template","fixed_foundation_authority","fixed_admitted25_root","fixed_admitted25_peer"])pins("fixed authenticated native authority "+role,textHash(ni[role].body),ni[role].record);
  pins("saved sole original LOG",hi.original_log.record,idx.original_log);
  pins("LOG original linked by native",e.original_job_log_record,hi.original_log.record);
  pins("LOG original linked by host result",hr.original_job_log_record,hi.original_log.record);
  check("sole original acquisition closed",closure.status==="SINGLE_TERMINAL_LOG_ACQUISITION_CLOSED"&&closure.initiated_requests===1&&closure.complete_raw_response_saved===true&&closure.output_archive_requests===0&&closure.output_archive_body_held===false);
  pins("closure authenticates sole LOG",closure.record,hi.original_log.record);
  pins("index authenticates closure",idx.log_acquisition,F.logClosure.record);
  check("no current output archive acquired",idx.output_archive_requests===0&&idx.output_archive_body_held===false&&hi.current_output_archive_body_requests===0&&hi.current_output_archive_bodies_held===false&&hr.current_output_archive_body_requests===0&&hr.current_output_archive_bodies_held===false);
  const jobs=U.parseLosslessJSON(hi.terminal_jobs.body).value,artifacts=U.parseLosslessJSON(hi.artifacts_metadata_original.body).value;
  check("one terminal original job",jobs.jobs.length===1&&jobs.total_count===1);
  const job=jobs.jobs[0];check("terminal job joins current run",job.id===execution.job_id&&job.run_id===execution.run_id&&job.head_sha===execution.source_commit&&job.status==="completed"&&job.conclusion==="success");
  check("all original job steps successful",job.steps.length>=6&&job.steps.every(s=>s.status==="completed"&&s.conclusion==="success"));
  check("terminal run current source and success",run.id===execution.run_id&&run.head_sha===execution.source_commit&&run.status==="completed"&&run.conclusion==="success"&&run.run_attempt===1);
  const runPin=idx.terminal_metadata.find(x=>x.kind==="run");pins("terminal run original record",runPin.record,F.terminalRun.record);
  check("exact single current output artifact",artifacts.total_count===1&&artifacts.artifacts.length===1);
  const art=artifacts.artifacts[0],reported={id:art.id,name:art.name,bytes:art.size_in_bytes,sha256:art.digest.replace(/^sha256:/,"")};
  same("reported current artifact exact host join",reported,hr.current_primary_artifact);
  check("current artifact is unrequested399",art.id===17995883372&&art.size_in_bytes===3680759268&&!art.expired&&art.workflow_run.id===execution.run_id&&art.workflow_run.head_sha===execution.source_commit);
  check("native Root original reader result matched",nr.status==="MATCHED_FOUNDATION_HIGH_RAY28_COMPONENT_ORIGINALS_PENDING_ROOT_HOST_ADMISSION"&&nr.full_component_originals_matched===true&&nr.full_host_or_archive_admission===false);
  check("host Root original reader result matched",hr.status==="MATCHED_CURRENT_HIGH_RAY28_OUTER_ORIGINALS_PENDING_NATIVE_AND_PEER_ADMISSION"&&hr.complete_custody===true&&hr.native_verifier_ready===true);
  check("host complete49+2",hr.complete_native49===true&&hr.native_raw_count===49&&hr.separate_original_count===2&&hr.complete_binding_copy_export===true);
  const log=hi.original_log.body;
  for(const[role,prefix]of [["source_marker","HIGH_RAY28_SOURCE "],["custody_marker","HIGH_RAY28_CUSTODY "],["native_attempt_marker","HIGH_RAY28_ATTEMPT "]]){
    const marker=hr[role];check("authentic original marker text "+role,marker&&log.includes(prefix+marker.raw));if(marker){pins("original marker hash "+role,textHash(marker.raw),marker.record);same("original marker parsed "+role,U.parseLosslessJSON(marker.raw).value,marker.value);}
  }
  check("no host failure marker",hr.host_failure_marker===null);
  const custody=hr.custody_marker.value;
  check("complete custody original marker",custody.status==="COMPLETE_OUTPUT_INVENTORY"&&custody.files===398&&custody.custody_errors===0&&custody.unverified_files===0&&custody.fallback_upload_paths.length===0&&custody.whole_current395_verified===true&&custody.exact_runtime_archive_verified===true);
  same("one current metadata/endpoint/storage request",custody.request_counts,{current_job_metadata_requests:1,parent_archive_endpoint_requests:1,parent_storage_transfers:1});
  pins("artifact-only complete binding identity",custody.binding_record,hr.current_complete_binding_record);
  check("custody marker claims no mathematical acceptance",custody.native_acceptance===false&&custody.parent_target_native_admission===false&&custody.parent_context_custody_files===10);
  for(const[k,v]of Object.entries(hr.native_input_bridge))if(k!=="host_actual_output_review")same("exact outer-to-native bridge "+k,e[k],v);
  check("saved host result identity supplied after saving",hr.native_input_bridge.host_actual_output_review===null&&e.host_actual_output_review===F.hostResult.record.computed_git_blob);
  const decoded=JSON.parse(hi.native_decoder.body),separate=JSON.parse(hi.binding_decoder.body);
  pins("native decoder original result identity",e.decoder_record,hi.native_decoder.record);
  pins("separate decoder original result identity",e.binding_decoder_record,hi.binding_decoder.record);
  check("genuine saved native decoder complete",decoded.file_count===49&&decoded.files.length===49&&decoded.errors.length===0&&decoded.incomplete_transfers.length===0&&decoded.missing_members.length===0);
  check("genuine saved separate decoder complete",separate.files.length===2&&separate.incomplete.length===0&&separate.native_raw_members_added===0&&separate.missing_bytes_synthesized===0);
  const original={},values={},rawRecords={},tokens={};
  const indexMap=Object.fromEntries(idx.originals.map(r=>[r.member,r.record]));
  const expectedMembers=["foundation-high-ray28-foundation-validation.json","foundation-high-ray28-acceptance.json","attempt-result.json"];
  for(const phase of ["before-native","after-native"]){const n="compiler-"+phase;expectedMembers.push(n+".json");for(const p of ["started.json","process-result.json","stdout.bin","stderr.bin"])expectedMembers.push("stages/"+n+"/"+p);}
  const stageNames=Array.from({length:6},(_,i)=>String(i+1).padStart(2,"0")+"-"+["compile","replay","audit"][i%3]);
  for(const n of stageNames){for(const p of ["started.json","process-result.json","stdout.bin","stderr.bin"])expectedMembers.push("stages/"+n+"/"+p);expectedMembers.push("stage-inputs/"+n+".json","stage-results/"+n+".json");}
  same("exact49 original native members",Object.keys(ni.raw_files).sort(),expectedMembers.sort());
  for(const[name,file]of Object.entries(ni.raw_files)){
    const bytes=U.decodeCanonicalBase64(file.base64),rec=U.rawIdentity(bytes),body=U.utf8Decode(bytes);
    pins("genuine raw bytes "+name,rec,file.record);pins("native expected original record "+name,rec,e.raw_file_records[name]);pins("saved individual original record "+name,rec,indexMap[name]);pins("Root native result raw record "+name,rec,nr.raw_records[name]);
    const d=decoded.files.filter(r=>r.member===name);check("saved decoder unique member "+name,d.length===1);
    if(d.length===1){pins("saved decoder same raw record "+name,rec,d[0].record);same("saved decoder same raw byte transport "+name,file.base64,d[0].base64);}
    original[name]={body,record:rec};rawRecords[name]=rec;
    if(name.endsWith(".json")){const p=U.parseLosslessJSON(body);values[name]=p.value;tokens[name]=p.number_tokens||p.numbers||null;}
  }
  const separateMap=[["component_binding_original","receipts/current-component-binding.json",9500000000],["foundation_copy_original","receipts/foundation-copy.original.json",9500000001]];
  for(const[role,name,id]of separateMap){const f=e[role],rec=textHash(f.body);pins("complete separate original "+name,rec,f.record);pins("individual saved separate original "+name,rec,indexMap[name]);const d=separate.files.filter(x=>x.member===name);check("exact separate transfer "+name,d.length===1&&d[0].transfer_id===id);if(d.length){same("same saved separate raw body "+name,d[0].body,f.body);pins("saved separate original identity "+name,d[0].record,rec);}original[name]={body:f.body,record:rec};rawRecords[name]=rec;values[name]=U.parseLosslessJSON(f.body).value;}
  check("exact complete51 saved original records",Object.keys(original).length===51&&idx.originals.length===51&&new Set(idx.originals.map(x=>x.member)).size===51);
  same("index original set bijection",Object.keys(original).sort(),Object.keys(indexMap).sort());
  const binding=values["receipts/current-component-binding.json"],copy=values["receipts/foundation-copy.original.json"],parent=values["foundation-high-ray28-foundation-validation.json"],acceptance=values["foundation-high-ray28-acceptance.json"],attempt=values["attempt-result.json"];
  for(const[label,v]of [["binding",binding],["copy",copy],["acceptance",acceptance],["attempt",attempt]])same(label+" exact current execution",Object.fromEntries(Object.keys(execution5).map(k=>[k,v[k]])),execution5);
  pins("binding exact controller",binding.controller_record,F.source_producer.record);pins("binding exact scope",binding.scope_record,F.source_scope.record);
  check("operative current binding state",binding.state==="ROOT_BOUND_EXACT_FOUNDATION_COPY_FOR_HIGH_RAY28"&&binding.supplier_mode==="COPY_ONE_FOUNDATION_BUILD_HIGH_RAY28");
  check("new cohort and no accepted runs",binding.current_native_prior_attempts===0&&binding.accepted_dependency_native_runs===0&&binding.provider_requests_by_component===0);
  pins("binding whole original copy receipt",binding.foundation_copy_receipt_record,original["receipts/foundation-copy.original.json"].record);
  pins("parent whole original copy receipt",parent.current_copy_receipt_record,original["receipts/foundation-copy.original.json"].record);
  pins("acceptance whole original copy receipt",acceptance.current_copy_receipt_record,original["receipts/foundation-copy.original.json"].record);
  const nativeContext=scope.foundation_context||{[scope.foundation.context_source]:scope.foundation.source,[scope.foundation.context_object]:scope.foundation.object};
  const projectedContext=c=>Object.fromEntries(Object.entries(c).map(([k,v])=>[k,norm(v)]));
  same("exact copied Foundation pair",projectedContext(copy.copied_files),projectedContext(nativeContext));
  check("only one old Foundation object supplied",copy.project_files_installed===2&&copy.project_objects_installed===1&&copy.other_parent_project_objects_installed===0);
  for(const k of ["accepted_dependency_compiles","accepted_dependency_replays","accepted_dependency_audits","historical_archive_extractions","historical_archive_endpoint_requests","native_processes_by_reader"])check("copy zero "+k,copy[k]===0);
  check("direct carrier/runtime copy authenticated without native credit",copy.current_carrier_fully_authenticated===true&&copy.current_runtime_fully_authenticated===true&&copy.native_acceptance_claimed===false&&copy.runtime_regular_file_count===4672);
  pins("copy same physical current395 carrier",copy.current_carrier_record,e.current_carrier_expected);
  pins("binding same physical current395 carrier",binding.current_carrier_record,e.current_carrier_expected);
  pins("parent same physical current395 carrier",parent.current_carrier_record,e.current_carrier_expected);
  same("parent immutable Foundation selection",parent.foundation,scope.foundation);
  const fa=scope.foundation_authority;
  same("parent exact historical Foundation authority",parent.foundation_authority,fa);same("acceptance exact historical Foundation authority",acceptance.foundation_authority,fa);
  check("Foundation restoration receipt only1/2",parent.status==="EXACT_ONE_FOUNDATION_SOURCE_OBJECT_RESTORED_ONLY"&&parent.retained_objects===1&&parent.retained_context_files===2&&parent.new_source_audit_files===4);
  same("parent Foundation bytes",projectedContext(parent.parent_context_epoch),projectedContext(nativeContext));
  check("no extra parent context objects",Object.keys(parent.parent_context_epoch).length===2&&Object.keys(parent.parent_object_epoch).length===1&&parent.other_parent_project_objects_installed===0);
  const targetSourceFiles=[["source_high_source","source_high_audit"],["source_ray_source","source_ray_audit"]];
  const initialExpected={...nativeContext};
  for(const[i,t]of scope.targets.entries()){
    const[sr,ar]=targetSourceFiles[i],source=F[sr].body,audit=F[ar].body,statement=t.full_statements[0];
    pins("literal new source "+t.module,t.source,F[sr].record);pins("literal full audit "+t.module,t.audit,F[ar].record);
    check("one full14 endpoint "+t.module,t.endpoints.length===1&&t.full_statements.length===1&&statement.explicit_arguments===14&&statement.argument_names.length===14&&statement.arguments.length===14);
    check("same literal source header "+t.module,source.includes(statement.public_header+" := by"));
    check("same literal full imported caller "+t.module,audit.includes(statement.full_block)&&audit.includes(statement.full_call));
    check("all ordered arguments retained "+t.module,statement.full_call===statement.endpoint+" "+statement.argument_names.join(" ")&&eq(statement.arguments.map(x=>x.name),statement.argument_names));
    check("literal endpoint queried in source namespace and imported audit "+t.module,source.includes("namespace "+t.module+"\n")&&source.includes("#print axioms "+statement.endpoint.split(".").pop()+"\nend "+t.module)&&audit.includes("#print axioms "+statement.endpoint));
    check("no extra interface "+t.module,t.supplemental_statements.length===0&&t.audit_examples===1&&t.primary_explicit_arguments===14&&t.supplemental_explicit_arguments===0);
    initialExpected[t.context_source]=t.source;initialExpected[t.context_audit]=t.audit;
  }
  same("initial six exact source/audit/Foundation files",projectedContext(parent.initial_context_records),projectedContext(initialExpected));
  check("strict initial1/6",Object.keys(parent.initial_context_records).length===6&&Object.keys(parent.initial_context_records).filter(k=>k.endsWith(".olean")).length===1);
  const work=e.runner_temp+"/p196-foundation-high-ray28/context",lean=e.materialization_paths.runtime_root+"/"+scope.runtime.lean_relative_path,checker=e.materialization_paths.runtime_root+"/"+scope.runtime.checker_relative_path;
  const processNames=["compiler-before-native",...stageNames,"compiler-after-native"];
  let lastAggregate=0;
  for(const name of processNames){
    const p=values["stages/"+name+"/process-result.json"],s=values["stages/"+name+"/started.json"];
    check("genuine completed process "+name,p.schema==="p196-original18-owned-stage-result-v1"&&p.status==="PASS"&&p.returncode===0&&p.failure===null&&p.source_commit===execution.source_commit&&p.name===name);
    check("no suppressed process failure "+name,p.cleanup_error===null&&p.interrupted_signal===null&&p.timed_out===false&&p.stream_limit_exceeded===false&&p.warning_seen===false&&p.residual_group_after_leader_exit===false&&p.raw_streams_complete===true);
    check("genuine start "+name,s.status==="STARTED"&&s.schema==="p196-original18-owned-stage-start-v1"&&s.name===name);
    for(const k of ["command","cpu_affinity","cpu_remaining_seconds","cwd","default_stack_unchanged","environment","overall_remaining_seconds","raw_stderr","raw_stdout","source_commit","timeout_seconds","virtual_memory_bytes"])same("started/result original "+name+" "+k,s[k],p[k]);
    check("strict resource scope "+name,p.virtual_memory_bytes===8589934592&&p.default_stack_unchanged===true&&p.cpu_affinity.length===1&&p.cpu_affinity[0]===0);
    check("finite group remaining "+name,cmp(p.overall_remaining_seconds,0)>0&&cmp(p.overall_remaining_seconds,1200)<=0&&cmp(p.cpu_remaining_seconds,1)>=0&&cmp(p.cpu_remaining_seconds,1200)<=0&&cmp(p.elapsed_seconds,0)>=0&&cmp(p.timeout_seconds,0)>0&&cmp(p.timeout_seconds,1200)<=0);
    check("finite elapsed inside recorded timeout "+name,cmp(p.elapsed_seconds,p.timeout_seconds)<=0&&cmp(p.aggregate_wall_seconds,1200)<0&&cmp(p.aggregate_wall_seconds,lastAggregate)>=0);lastAggregate=p.aggregate_wall_seconds;
    same("literal process cwd "+name,p.cwd,work);
    const env=p.environment;check("isolated R95 and one-thread environment "+name,env.LEAN_PATH===work&&env.LEAN_SYSROOT===e.materialization_paths.runtime_root+"/runtime/toolchain"&&env.PATH===e.materialization_paths.runtime_root+"/runtime/toolchain/bin:"+e.os_defpath&&env.TMPDIR===e.runner_temp&&env.LEAN_NUM_THREADS==="1"&&env.KERNEL_REPLAY_JOBS==="1"&&env.KERNEL_REPLAY_BATCH_SIZE==="1"&&env.LC_ALL==="C");
    for(const stream of ["stdout","stderr"]){const member="stages/"+name+"/"+stream+".bin";pins("complete original stream "+name+" "+stream,p[stream],original[member].record);fingerprint(name+" "+stream,p[stream]);}
    check("empty genuine stderr "+name,original["stages/"+name+"/stderr.bin"].body==="");
  }
  const observed={};
  for(const phase of ["before-native","after-native"]){
    const name="compiler-"+phase,c=values[name+".json"],p=values["stages/"+name+"/process-result.json"];
    check("exact compiler observation "+phase,c.schema==="p196-original18-exact-compiler-observation-v1"&&c.status==="EXACT_VERSION_PASSED"&&c.phase===phase&&c.version===scope.runtime.expected_version&&c.stderr_used_for_version===false);
    same("compiler original process "+phase,c.process,p);same("literal Lean version command "+phase,c.command,[lean,"--version"]);
    check("genuine exact version stdout "+phase,original["stages/"+name+"/stdout.bin"].body===scope.runtime.expected_version+"\n");
    check("compiler exact known R95 identity "+phase,c.lean_identity.sha256===scope.runtime.lean_sha256&&p.timeout_seconds===30);
    fingerprint("compiler executable "+phase,c.lean_identity);observed[phase]=c;
  }
  same("both compiler executable epochs unchanged",observed["before-native"].lean_identity,observed["after-native"].lean_identity);
  same("acceptance retains complete two compiler originals",acceptance.compiler_observations,observed);
  const stageMap={};let current=parent.initial_context_records;
  const axiomAllowed=["Classical.choice","Quot.sound","propext"];
  for(const[i,name]of stageNames.entries()){
    const row=scope.targets[Math.floor(i/3)],kind=["compile","replay","audit"][i%3],r=values["stage-results/"+name+".json"],start=values["stage-inputs/"+name+".json"],p=values["stages/"+name+"/process-result.json"];
    stageMap[name]=r;
    check("completed exact native stage "+name,r.schema==="p196-original18-native-stage-v1"&&r.status==="PASS"&&r.error===null&&r.kind===kind&&r.module===row.module&&r.classification==="NEW_SOURCE");
    check("no fabricated ledger/trace/credit "+name,r.canonical_replay_key===null&&r.ledger_written===false&&r.trace_synthesized===false&&r.mathematical_endpoint_credit===null&&start.new_mathematical_credit===null);
    same("stage includes genuine complete process "+name,r.process,p);
    same("stage/input context epoch "+name,r.context_before,start.context_before);same("current uninterrupted context chain "+name,r.context_before,current);
    same("stage input source epoch "+name,start.source,current[row.context_source]);pins("stage exact source "+name,start.source,row.source);
    same("input/result direct dependency epoch "+name,r.direct_dependency_objects,start.direct_dependency_objects);
    same("only Foundation direct dependency "+name,Object.keys(r.direct_dependency_objects),[scope.foundation.module]);
    same("Foundation exact immutable epoch "+name,r.direct_dependency_objects[scope.foundation.module],parent.parent_object_epoch[scope.foundation.module]);
    check("same full imported interface count "+name,start.full_interface_count===(kind==="audit"?1:null));
    const flags=["-j1","-DautoImplicit=false","-DElab.async=false","-DwarningAsError=true","--root="+work];
    const expectedCommand=kind==="compile"?[lean,...flags,"-o",row.context_object,row.context_source]:kind==="replay"?[checker,"-v",row.module]:[lean,...flags,row.context_audit];
    same("literal compile/replay/full-audit command "+name,r.command,expectedCommand);same("stage command equals actual process "+name,r.command,p.command);
    if(kind==="compile"){
      same("compile adds exactly one target object "+name,Object.keys(r.context_after).sort(),[...Object.keys(current),row.context_object].sort());
      for(const k of Object.keys(current))same("compile retains exact existing epoch "+name+" "+k,r.context_after[k],current[k]);
    } else same("replay or full audit cannot mutate context "+name,r.context_before,r.context_after);
    for(const[k,f]of Object.entries(r.context_after))fingerprint(name+" context "+k,f);
    const stdout=original["stages/"+name+"/stdout.bin"].body;
    if(kind==="replay"){check("genuine named kernel replay "+name,stdout==="replaying "+row.module+"\n"&&r.observed_axioms===null);}
    else {
      const match=/^'([^']+)' depends on axioms: \[([\s\S]*?)\]\s*$/.exec(stdout);
      check("complete exact endpoint axiom observation "+name,!!match&&match[1]===row.endpoints[0]);
      if(match){const axioms=match[2].split(",").map(x=>x.trim()).filter(Boolean).sort();check("only standard axioms "+name,axioms.length>0&&axioms.every(x=>axiomAllowed.includes(x))&&!axioms.includes("sorryAx")&&new Set(axioms).size===axioms.length);same("original stdout matches observed axioms "+name,r.observed_axioms,{[row.endpoints[0]]:axioms});}
      if(kind==="audit")check("audit exact60-second ceiling "+name,p.timeout_seconds===60);
    }
    current=r.context_after;
  }
  same("acceptance final full original epoch",acceptance.final_context_records,current);
  same("acceptance initial Foundation epoch",acceptance.parent_context_epoch,parent.parent_context_epoch);
  check("strict final3/8",Object.keys(current).length===8&&Object.keys(current).filter(k=>k.endsWith(".olean")).length===3);
  same("final exact identity set",Object.keys(current).sort(),[...Object.keys(initialExpected),...scope.targets.map(t=>t.context_object)].sort());
  for(const[k,v]of Object.entries(parent.parent_context_epoch))same("accepted Foundation epoch never changed "+k,current[k],v);
  fingerprint("protected whole physical carrier",parent.current_carrier_record);
  same("acceptance same complete physical carrier epoch",acceptance.whole_current_carrier,parent.current_carrier_record);
  const exactCounts={fresh_module_count:2,fresh_full_endpoint_count:2,fresh_explicit_arguments:28,fresh_primary_explicit_arguments:28,fresh_supplemental_explicit_arguments:0,fresh_full_audit_examples:2,fresh_source_compilations:2,fresh_same_object_replays:2,fresh_full_imported_audits:2,retained_parent_objects:1,retained_parent_context_files:2,retained_prefix_recompilations:0,retained_prefix_replays:0,retained_prefix_audit_reruns:0,other_parent_project_objects_installed:0,final_context_objects:3,final_context_files:8,canonical_ledger_entries_added:0,provider_requests_by_component:0};
  for(const[k,v]of Object.entries(exactCounts))check("original acceptance exact "+k,acceptance[k]===v);
  check("literal successful scoped acceptance",acceptance.schema==="p196-foundation-high-ray28-scoped-acceptance-v1"&&acceptance.status==="HIGH_RAY28_TWO_MODULES_TWO_FULL14_ENDPOINTS_ACCEPTED");
  check("no canonical ledger or reconstructed trace",acceptance.canonical_replay_key===null&&acceptance.canonical_ledger_written===false&&acceptance.trace_synthesized===false);
  check("successful final attempt",attempt.status===acceptance.status&&attempt.failure===null&&attempt.last_started_stage==="compiler-after-native"&&attempt.raw_export_errors.length===0&&attempt.completed_prefix_requires_separate_root_and_peer_admission===false);
  same("all six exact original stage references",attempt.completed_stage_records.map(r=>r.name),stageNames);
  same("acceptance same six stage references",acceptance.current_stage_records,attempt.completed_stage_records);
  for(const r of attempt.completed_stage_records){pins("stage reference authenticates whole original "+r.name,r.record,original["stage-results/"+r.name+".json"].record);check("completed stage reference PASS "+r.name,r.status==="PASS"&&r.classification==="NEW_SOURCE"&&r.module===stageMap[r.name].module&&r.kind===stageMap[r.name].kind);}
  same("successful accepted map in final attempt",attempt.accepted_fresh_modules,acceptance.fresh_modules);
  same("exactly two current accepted module keys",Object.keys(acceptance.fresh_modules).sort(),scope.targets.map(t=>t.module).sort());
  const newObjects={},endpointRecords=[];
  for(const[i,t]of scope.targets.entries()){
    const a=acceptance.fresh_modules[t.module],c=stageMap[stageNames[3*i]],replay=stageMap[stageNames[3*i+1]],audit=stageMap[stageNames[3*i+2]];
    check("fully qualified accepted module "+t.module,a.status==="STANDALONE_EXACT_SOURCE_SAME_OBJECT_FULL_INTERFACE_ACCEPTED"&&a.canonical_replay_key===null&&a.ledger_written===false&&a.trace===null);
    pins("accepted literal source "+t.module,a.source,t.source);same("accepted literal full14 statements "+t.module,a.full_statements,t.full_statements);
    same("accepted exact public endpoint "+t.module,a.endpoints,t.endpoints);same("no supplemental endpoint "+t.module,a.supplemental_statements,[]);
    check("all14 arguments and one full caller "+t.module,a.primary_explicit_arguments===14&&a.supplemental_explicit_arguments===0&&a.full_audit_example_count===1&&a.source_axiom_query_count===1&&a.source_axiom_query_status==="ALL_PUBLIC_ENDPOINTS_QUERIED");
    same("accepted compile axiom original "+t.module,a.source_observed_axioms,c.observed_axioms);same("accepted full audit axiom original "+t.module,a.observed_axioms,audit.observed_axioms);same("source/audit exact axiom observations "+t.module,c.observed_axioms,audit.observed_axioms);
    for(const[label,x]of [["compile",c.context_after],["replay-before",replay.context_before],["replay-after",replay.context_after],["audit-before",audit.context_before],["audit-after",audit.context_after],["final",current]])same("same immutable compiled/replayed/audited object "+t.module+" "+label,a.object,x[t.context_object]);
    same("same object in final attempt "+t.module,a.object,attempt.present_fresh_objects[t.module]);
    pins("Root native result reports exact object "+t.module,a.object,nr.new_object_records[t.module]);
    newObjects[t.module]=norm(a.object);
    endpointRecords.push({module:t.module,endpoint:t.endpoints[0],explicit_arguments:14,source:norm(t.source),audit:norm(t.audit),object:norm(a.object),full_statement:t.full_statements[0],observed_axioms:a.observed_axioms,stage_originals:stageNames.slice(3*i,3*i+3).map(n=>({name:n,record:original["stage-results/"+n+".json"].record}))});
  }
  for(const[label,value]of [["acceptance",acceptance],["attempt",attempt]]) {
    same(label+" zero prior",value.prior_native_costs,scope.prior_native_costs);same(label+" strict1200 group",value.native_group_caps,scope.native_group_caps);
    const c=value.native_costs;check(label+" unchanged measured cost scope",c.prior_wall_seconds===0&&c.prior_cpu_seconds===0&&c.wall_cap_seconds===1200&&c.cpu_cap_seconds===1200);
    check(label+" finite genuine child CPU and wall",cmp(c.current_wall_seconds,0)>=0&&cmp(c.current_wall_seconds,1200)<0&&cmp(c.current_measured_child_cpu_seconds,0)>=0&&cmp(c.current_measured_child_cpu_seconds,1200)<0);
  }
  check("attempt observations follow acceptance",cmp(attempt.native_costs.current_wall_seconds,acceptance.native_costs.current_wall_seconds)>=0&&cmp(attempt.native_costs.current_measured_child_cpu_seconds,acceptance.native_costs.current_measured_child_cpu_seconds)>=0);
  same("Root native result acceptance costs lossless",nr.native_costs,acceptance.native_costs);same("Root native result final attempt costs lossless",nr.attempt_native_costs,attempt.native_costs);
  same("Root native result complete full statements",nr.full_statements,scope.targets.flatMap(t=>t.full_statements));
  same("Root mathematical review exact full statements",rr.full_statements,scope.targets.flatMap(t=>t.full_statements));
  same("Root mathematical review exact objects",rr.new_object_records,newObjects);
  pins("Root review original evidence index",rr.evidence_index,F.index.record);
  pins("Root review native actual result",rr.native_result,F.nativeResult.record);pins("Root review host actual result",rr.outer_result,F.hostResult.record);
  check("Root retains independent-admission boundary",rr.status==="ROOT_MATHEMATICAL_AND_HOST_REVIEW_MATCHED_PENDING_INDEPENDENT_ACTUAL_REVIEW"&&rr.accepted_endpoint_counter_before===311&&rr.accepted_endpoint_counter_after_independent_admission===313);
  check("reviewer authorship disclosed",input.authorship_disclosure.authored_current_outer_host===true&&input.authorship_disclosure.authored_native_component===false&&input.authorship_disclosure.authored_native_actual_reader===false);
  check("no original/decoder/native/old gate action",["source_gate_replays","root_actual_reader_replays","log_decoder_invocations","native_processes","provider_original_requests","archive_requests"].every(k=>input.authorship_disclosure[k]===0));
  const failed=rows.filter(r=>!r.pass);
  return {schema:"p196-actual399-high-ray28-independent-original-checks-v1",status:failed.length?"FAIL":"PASS",check_count:rows.length,failed_count:failed.length,failed_checks:failed,checks:rows,execution,scope:input.requested_scope,original_count:51,native_original_count:49,separate_original_count:2,original_records:rawRecords,accepted_modules:scope.targets.map(t=>t.module),full_endpoints:scope.targets.flatMap(t=>t.endpoints),full_statements:scope.targets.flatMap(t=>t.full_statements),new_object_records:newObjects,endpoint_records:endpointRecords,accepted_context:projectedContext(current),accepted_context_files:8,accepted_context_objects:3,original_final_stage_record:original["stage-results/06-audit.json"].record,original_acceptance_record:original["foundation-high-ray28-acceptance.json"].record,original_final_context_epoch:current,foundation_parent_context_epoch:parent.parent_context_epoch,native_costs:acceptance.native_costs,attempt_native_costs:attempt.native_costs,observed_axioms:Object.fromEntries(scope.targets.map(t=>[t.module,acceptance.fresh_modules[t.module].observed_axioms])),current_output_artifact:reported,current_complete_binding_record:hr.current_complete_binding_record,complete_custody_reported:hr.complete_custody,source_review_reused:F.previous_source_peer.record,root_review:F.rootReview.record,authorship_disclosure:input.authorship_disclosure,operations:{independent_actual_data_checker_invocations:2,selected_checker_invocations:1,prior_reviewer_checker_invocations:1,root_actual_verifier_replays:0,source_gate_replays:0,log_framing_decoder_invocations:0,provider_original_requests:0,archive_requests:0,native_processes:0,ref_mutations:0},qualification:"Independent exact saved-original mathematical acceptance review. Object and archive payloads remain artifact-only; the peer authenticates their original measured fingerprints and complete native receipts without claiming a local binary rehash. Final Root adoption is separate; no original196 occurrence or global invariant is inferred."};
}

function verifyActual385SavedFailureIndependently(I,U) {
  "use strict";
  const checks=[];
  const need=(ok,label)=>{checks.push({label,pass:!!ok});if(!ok){const e=new Error(label);e.partial_checks=checks;throw e;}};
  const equal=(a,b,label)=>need(U.equalLosslessValues(a,b),label);
  const rec=r=>{
    need(r&&typeof r==="object","record object");
    const bytes=r.bytes===undefined?r.size:r.bytes;
    need(Number.isSafeInteger(bytes)&&bytes>=0,"record exact byte count");
    if(r.bytes!==undefined&&r.size!==undefined)need(r.bytes===r.size,"dual byte counts agree");
    const git=r.computed_git_blob??r.git_blob;
    need(typeof git==="string"&&/^[0-9a-f]{40}$/.test(git),"record Git identity");
    if(r.computed_git_blob&&r.git_blob)need(r.computed_git_blob===r.git_blob,"dual Git identities agree");
    need(typeof r.sha256==="string"&&/^[0-9a-f]{64}$/.test(r.sha256),"record SHA256 identity");
    return{bytes,computed_git_blob:git,sha256:r.sha256};
  };
  const sameRec=(a,b,label)=>equal(rec(a),rec(b),label);
  const auth=(w,label,pin)=>{
    need(w&&typeof w.body==="string","complete body "+label);
    const actual=U.rawIdentity(U.utf8Encode(w.body,33554432));
    sameRec(w.record,actual,"whole body identity "+label);
    if(pin)need(actual.computed_git_blob===pin,"fixed Git "+label);
    return actual;
  };
  const parse=w=>JSON.parse(w.body); // Authored wrappers may already contain lossless number objects. Genuine raw originals below use U.parseLosslessJSON.
  const pins={
    "root-review":"6714be867da4263c300831265cbe31e0eeba480c",
    "native-input":"e4363606dd3716ed1ece6c9e72d9ac49b916f402",
    "native-result":"31dff4146e8f2ea81ad9221c6ad009222d9c194e",
    "host-input":"d5b8286d069146ebe441491979027881195b0476",
    "host-result":"85112a916bdbe7204b4359d3f81c0fc3548fb243",
    "run-original":"7c2b9ca2d5b654db6c4da845587fed99f7b75c38",
    "log-intent":"fa25103819152479eedcd6559ff22e5343e63b36",
    "log-closure":"670dc98031fea194339942d9151c910f9722ee49",
    "failed-source":"b2ed91291823b22dc8068c14bb5c4e02bb35d2ec"
  };
  need(I.schema==="p196-strip-actual385-independent-saved-original-input-v1","independent input schema");
  equal(Object.keys(I.roots).sort(),Object.keys(pins).sort(),"nine complete fixed source roots");
  for(const [name,pin]of Object.entries(pins))auth(I.roots[name],name,pin);
  auth(I.utility,"byte utility","1d78ea55b85fed2cc301e3a398b0a5569ad07dfa");
  const rr=parse(I.roots["root-review"]),ni=parse(I.roots["native-input"]),nr=parse(I.roots["native-result"]),
    hi=parse(I.roots["host-input"]),hr=parse(I.roots["host-result"]),run=parse(I.roots["run-original"]),
    intent=parse(I.roots["log-intent"]),closure=parse(I.roots["log-closure"]);
  const execution={
    source_commit:"afa7084c7d15263648989f1bfa33cac1fe71ca31",
    base_commit:"e80406cae33ab1d325c892db9ed9522a3578b4cd",
    run_id:52138890328,job_id:161222895195,attempt:1,terminal_outcome:"FAILURE"
  };
  equal(I.expected_execution,execution,"fixed actual385 execution");
  for(const [label,x]of [["Root",rr.execution],["host input",hi.execution],["host result",hr.execution],["log intent",intent.execution],["log closure",closure.execution]])
    equal(x,execution,label+" full execution");
  const execJoin=(x,label,terminal=false)=>{
    for(const k of ["source_commit","base_commit","run_id","job_id","attempt"])equal(x[k],execution[k],label+" "+k);
    if(terminal)equal(x.terminal_outcome,execution.terminal_outcome,label+" terminal");
  };
  execJoin(ni.external_expected,"native externals",true);execJoin(nr.execution,"native result");
  for(const [k,w]of Object.entries(ni).filter(([k])=>k.startsWith("fixed_")))auth(w,"native "+k);
  for(const [k,w]of Object.entries(hi.fixed))auth(w,"outer fixed "+k);
  for(const k of ["host_source","host_spec","host_workflow","inactive_activation","runtime_companion_authority","terminal_jobs","original_log","activation","root_source_review","fresh_clearance","native_decoder","binding_decoder","artifacts_metadata_original"])
    auth(hi[k],"outer actual "+k);
  equal(hi.activation_delta.source_commit,execution.source_commit,"activation delta source");
  equal(hi.activation_delta.parents,[execution.base_commit],"activation has exactly the clean base");
  need(hi.activation_delta.changes.length===2,"exact two activation paths");
  equal(hi.activation_delta.changes[0].before,null,"workflow newly activated");
  equal(hi.activation_delta.changes[0].after.sha,rec(hi.host_workflow.record).computed_git_blob,"literal workflow activation bytes");
  equal(hi.activation_delta.changes[1].before.sha,rec(hi.inactive_activation.record).computed_git_blob,"literal inactive source before activation");
  equal(hi.activation_delta.changes[1].after.sha,rec(hi.activation.record).computed_git_blob,"exact original active binding");
  equal(ni.fixed_scope.body,hi.fixed.component_scope.body,"same native scope bytes across wrappers");
  equal(ni.fixed_binding_template.body,hi.fixed.component_binding_template.body,"same inactive native binding bytes");
  equal(ni.fixed_foundation_authority.body,hi.fixed.foundation_authority.body,"same Foundation authority bytes");
  equal(ni.fixed_recovery382_host_spec.body,hi.host_spec.body,"same final recovery382 spec");
  equal(ni.fixed_recovery382_authority.body,hi.fixed.current_recovery_authority.body,"same actual382 authority bytes");
  const scope=parse(ni.fixed_scope),spec=parse(hi.host_spec),history=parse(ni.fixed_prior_failure_authority);
  need(rec(ni.fixed_scope.record).computed_git_blob==="2954c40d8094ef00e4cf3baa2aaef87c3f2f3039","fixed scope2954");
  need(rec(hi.fixed.component_source.record).computed_git_blob==="23171a2b62bc9615f18fd5247d7c6cab1a32bf49","fixed native23171");
  need(rec(hi.host_source.record).computed_git_blob==="668acaa30f51b7e12c020fe462eb2c4083573fca","fixed outer668");
  need(rec(hi.host_spec.record).computed_git_blob==="5870895794fe8d7ee87c2cf4cfafd06f0b2844c4","fixed spec587");
  need(rec(ni.source_verifier).computed_git_blob==="92400fc6039ab48719b88249a80676694a5c2c09","native reader identified without invoking");
  need(rec(hi.source_verifier).computed_git_blob==="3187507f0daa94a16346f004d53f301c4b65ce14","outer reader identified without invoking");
  sameRec(rr.outer.input,I.roots["host-input"].record,"Root outer input");
  sameRec(rr.outer.result,I.roots["host-result"].record,"Root outer result");
  sameRec(rr.native.input,I.roots["native-input"].record,"Root native input");
  sameRec(rr.native.result,I.roots["native-result"].record,"Root native result");
  equal(rr.outer.invocations,1,"Root outer prior invocation count");
  equal(rr.native.invocations,1,"Root native prior invocation count");
  equal(rr.outer.checks,1011,"Root outer1011 retained");
  equal(hr.check_count,1011,"saved outer1011 result");
  equal(nr.check_count,11,"saved native eleven groups");
  equal(rr.native.status,"OBSERVED_PARTIAL_OR_FAILED_NO_NEW_ADMISSION","Root failure reader qualification");
  const e=ni.external_expected;
  for(const [k,v]of Object.entries(hr.native_input_bridge)) {
    if(k==="host_actual_output_review")need(e[k]===I.roots["host-result"].record.computed_git_blob,"later saved outer-result identity joins native bridge");
    else equal(e[k],v,"native external bridge "+k);
  }
  need(Object.keys(e).length===22,"exact22 filled native externals");
  sameRec(e.host_controller_record,hi.host_source.record,"native actual host source");
  sameRec(e.host_run_binding_record,hi.activation.record,"native actual activation");
  sameRec(e.original_job_log_record,hi.original_log.record,"native exact original LOG");
  sameRec(e.decoder_record,hi.native_decoder.record,"native existing decoder result");
  sameRec(e.binding_decoder_record,hi.binding_decoder.record,"native existing separate result");
  sameRec(rr.original_jobs,hi.terminal_jobs.record,"Root genuine jobs identity");
  sameRec(rr.original_artifacts,hi.artifacts_metadata_original.record,"Root genuine artifact metadata identity");
  sameRec(rr.original_run,I.roots["run-original"].record,"Root genuine run identity");
  sameRec(rr.original_log,hi.original_log.record,"Root genuine log identity");
  sameRec(rr.log_intent,I.roots["log-intent"].record,"Root intent identity");
  sameRec(rr.log_closure,I.roots["log-closure"].record,"Root closure identity");
  equal(closure.state,"CLOSED_COMPLETE_SAVED_ORIGINAL","closed sole original LOG");
  equal(closure.original_requests,1,"one original LOG acquisition");
  equal(closure.original_body_saved_readback,true,"saved exact original LOG");
  equal(closure.current_output_artifact_requests,0,"current output archive unrequested at closure");
  equal(closure.all_followup_uses_saved_bytes,true,"saved-byte-only subsequent review");
  sameRec(closure.original,hi.original_log.record,"closure exact LOG");
  sameRec(closure.intent,I.roots["log-intent"].record,"closure exact intent");
  equal(intent.maximum_requests,1,"one authorized original acquisition");
  equal(intent.prior_actual385_log_requests,0,"original pre-request counter");
  equal(intent.sole_owner,179,"Root179 original owner");
  equal(run.id,execution.run_id,"run id");equal(run.head_sha,execution.source_commit,"run source");
  equal(run.run_attempt,1,"run attempt");equal(run.status,"completed","terminal run");equal(run.conclusion,"failure","run failed");
  const jobs=parse(hi.terminal_jobs);
  need(jobs.total_count===1&&jobs.jobs.length===1,"one exact actual job");
  const job=jobs.jobs[0];
  equal(job.id,execution.job_id,"job id");equal(job.run_id,execution.run_id,"job run");
  equal(job.head_sha,execution.source_commit,"job source");equal(job.run_attempt,1,"job attempt");
  equal(job.status,"completed","job terminal");equal(job.conclusion,"failure","job failure");
  const step=n=>job.steps.find(s=>s.number===n);
  for(const n of [3,5,6])equal(step(n)?.conclusion,"success","source/collection/upload step "+n);
  equal(step(4)?.conclusion,"failure","actual host/native step failed");
  const artifacts=parse(hi.artifacts_metadata_original);
  need(artifacts.total_count===1&&artifacts.artifacts.length===1,"one current primary artifact");
  const artifact=artifacts.artifacts[0],currentOutput={id:17987990899,name:"critical-ancestry3-recovery382-52138890328-1",bytes:1831189599,sha256:"56caf08088701e50303cf454bbbbafc1c66286c7aebc935aa51086164da951e0"};
  equal({id:artifact.id,name:artifact.name,bytes:artifact.size_in_bytes,sha256:artifact.digest.replace(/^sha256:/,"")},currentOutput,"genuine artifact metadata");
  equal(artifact.workflow_run.id,execution.run_id,"artifact current run");equal(artifact.workflow_run.head_sha,execution.source_commit,"artifact source");
  equal(artifact.expired,false,"artifact available at original observation");
  equal(hr.current_primary_artifact,currentOutput,"outer current primary");
  equal(rr.current_output,currentOutput,"Root current primary");
  for(const x of [hi,hr]) {equal(x.current_output_archive_body_requests,0,"no output archive body request");equal(x.current_output_archive_bodies_held,false,"no output archive held");}
  equal(rr.current_output_archive_requests,0,"Root output acquisition0");
  equal(rr.current_output_archive_body_held,false,"Root no output body");
  const d=parse(hi.native_decoder),bd=parse(hi.binding_decoder);
  sameRec(d.original_log,hi.original_log.record,"native saved decoder LOG");
  sameRec(bd.original_log,hi.original_log.record,"separate saved decoder LOG");
  sameRec(rr.generic_decoder.result,hi.native_decoder.record,"Root saved native decoder identity");
  sameRec(rr.separate_decoder.result,hi.binding_decoder.record,"Root saved separate decoder identity");
  equal(d.status,"COMPLETE_HASH_JOINED_EXPORTED_MEMBERS","saved exported-original transport complete");
  equal(d.file_count,13,"native13 records");
  equal(d.begin_records,13,"native13 start headers");equal(d.complete_records,13,"native13 complete headers");
  equal(d.chunk_records,11,"eleven nonempty saved native transfers");
  for(const k of ["incomplete_transfers","missing_members","errors"])equal(d[k],[],"saved decoder "+k);
  equal(bd.incomplete,[],"separate complete");equal(bd.files.length,2,"separate two originals");
  equal(bd.native_raw_members_added,0,"separate exporter adds no native members");
  equal(bd.native_acceptance,false,"separate transport no native credit");
  equal(bd.missing_bytes_synthesized,0,"separate no synthesized originals");
  const expectedNative=[
    "attempt-result.json","compiler-before-native.json","critical-ancestry3-foundation-validation.json",
    "stage-inputs/01-compile.json","stage-results/01-compile.json",
    "stages/01-compile/process-result.json","stages/01-compile/started.json","stages/01-compile/stderr.bin","stages/01-compile/stdout.bin",
    "stages/compiler-before-native/process-result.json","stages/compiler-before-native/started.json",
    "stages/compiler-before-native/stderr.bin","stages/compiler-before-native/stdout.bin"
  ].sort();
  equal(Object.keys(ni.raw_files).sort(),expectedNative,"exact13 supplied native member set");
  equal(d.files.map(f=>f.member).sort(),expectedNative,"exact13 saved decoder members");
  need(new Set(d.files.map(f=>f.member)).size===13,"native member uniqueness");
  equal(Object.keys(e.raw_file_records).sort(),expectedNative,"native external original record set");
  equal(Object.keys(nr.raw_records).sort(),expectedNative,"native result record set");
  equal(Object.keys(hr.native_raw_records).sort(),expectedNative,"outer result record set");
  const lines=hi.original_log.body.split(/\r?\n/),stripped=lines.map(s=>s.replace(/^\uFEFF/,"").replace(/^\d{4}-\d\d-\d\dT[^\s]+ /,""));
  const wholeLogRec=U.rawIdentity(U.utf8Encode(hi.original_log.body,33554432));
  sameRec(wholeLogRec,hi.original_log.record,"whole originalLOG including BOM unchanged");
  const records={},bodies={},values={};
  const savedMap=new Map(rr.saved_originals.map(r=>[r.member,r]));
  need(savedMap.size===15,"Root fifteen saved original records unique");
  for(const name of expectedNative) {
    const file=ni.raw_files[name],bytes=U.decodeCanonicalBase64(file.base64);
    need(U.encodeCanonicalBase64(bytes)===file.base64,"canonical saved-byte representation "+name);
    const record=U.rawIdentity(bytes),body=U.utf8Decode(bytes),f=d.files.find(x=>x.member===name);
    records[name]=record;bodies[name]=body;
    if(name.endsWith(".json"))values[name]=U.parseLosslessJSON(body).value;
    for(const [label,r]of [["native input",file.record],["external",e.raw_file_records[name]],["native result",nr.raw_records[name]],["outer result",hr.native_raw_records[name]],["saved decoder",f.record],["Root saved original",savedMap.get(name)?.record]])
      sameRec(record,r,label+" "+name);
    need(f.base64===file.base64,"saved decoder same complete original "+name);
    need(Number.isSafeInteger(f.begin_line)&&Number.isSafeInteger(f.complete_line)&&f.begin_line<f.complete_line,"native header positions "+name);
    for(const [tag,lineNo]of [["ORIGINAL18_NATIVE_RAW_BEGIN ",f.begin_line],["ORIGINAL18_NATIVE_RAW_COMPLETE ",f.complete_line]]) {
      const line=stripped[lineNo-1];need(typeof line==="string"&&line.startsWith(tag),"saved header literal LOG position "+name);
      const h=U.parseLosslessJSON(line.slice(tag.length)).value;
      equal(h.member,name,"native header member");equal(h.transfer,f.transfer,"native header transfer");
      sameRec(h.record,record,"native header original identity "+name);
      equal(h.raw_bytes_not_reserialized,true,"native raw bytes not rewritten");
      equal(h.chunks,record.bytes===0?0:1,"bounded original chunk count "+name);
    }
  }
  const separate=[["component_binding_original","receipts/current-component-binding.json"],["foundation_copy_original","receipts/foundation-copy.original.json"]];
  equal(bd.files.map(f=>f.member).sort(),separate.map(x=>x[1]).sort(),"exact separate member set");
  for(let j=0;j<separate.length;j++) {
    const [field,name]=separate[j],w=e[field],actual=auth(w,"separate original "+name),f=bd.files.find(x=>x.member===name);
    records[name]=actual;bodies[name]=w.body;values[name]=U.parseLosslessJSON(w.body).value;
    equal(f.body,w.body,"separate complete original bytes "+name);
    sameRec(f.record,actual,"separate saved decoder identity "+name);
    sameRec(hr.separate_original_records[name],actual,"separate outer identity "+name);
    sameRec(savedMap.get(name)?.record,actual,"separate Root saved identity "+name);
    equal(f.transfer_id,9100000000+j,"separate fixed transfer "+name);
    for(const tag of ["ANCESTRY3_HOST_BINDING_BEGIN ","ANCESTRY3_HOST_BINDING_COMPLETE "]) {
      const matched=stripped.filter(s=>s.startsWith(tag)).map(s=>U.parseLosslessJSON(s.slice(tag.length)).value).filter(v=>v.member===name);
      need(matched.length===1,"one separate header "+tag+name);
      const h=matched[0];sameRec(h.record,actual,"separate LOG header identity "+name);
      equal(h.transfer_id,f.transfer_id,"separate LOG transfer");
      equal(h.source_commit,execution.source_commit,"separate LOG source");
      equal(h.run_id,String(execution.run_id),"separate original string run id");
      equal(h.attempt,"1","separate original string attempt");
      equal(h.native_acceptance_claimed,false,"separate header no native claim");
    }
  }
  const attempt=values["attempt-result.json"],sv=values["stage-results/01-compile.json"],si=values["stage-inputs/01-compile.json"],
    p=values["stages/01-compile/process-result.json"],started=values["stages/01-compile/started.json"],
    before=values["compiler-before-native.json"],bp=values["stages/compiler-before-native/process-result.json"],
    bs=values["stages/compiler-before-native/started.json"],fv=values["critical-ancestry3-foundation-validation.json"],
    binding=values["receipts/current-component-binding.json"],copy=values["receipts/foundation-copy.original.json"];
  execJoin(attempt,"attempt original");execJoin(binding,"materialized binding");execJoin(copy,"Foundation copy");
  equal(binding.schema,"p196-critical-ancestry3-run-binding-v1","materialized binding schema");
  sameRec(binding.controller_record,hi.fixed.component_source.record,"binding native controller");
  sameRec(binding.scope_record,ni.fixed_scope.record,"binding scope");
  sameRec(binding.foundation_copy_receipt_record,records["receipts/foundation-copy.original.json"],"binding exact Foundation copy original");
  sameRec(fv.current_copy_receipt_record,records["receipts/foundation-copy.original.json"],"native validation exact Foundation copy original");
  equal(binding.current_native_prior_attempts,1,"materialized logical prior attempts1");
  equal(copy.current_native_prior_attempts,1,"copy logical prior attempts1");
  for(const k of ["input_root","runtime_root","whole_current_carrier_custody"])equal(binding[k],e.materialization_paths[k],"genuine path "+k);
  need(binding.whole_current_carrier_custody.endsWith("/original/current382-primary.zip"),"physical current382 path");
  equal(copy.schema,"p196-critical-ancestry3-foundation-copy-v1","original Foundation-copy schema");
  equal(copy.status,"AUTHENTICATED_CURRENT_CARRIER_EXACT_FOUNDATION_SOURCE_OBJECT_COPY","original Foundation-copy status");
  equal(Object.keys(copy).length,39,"complete39-field original copy");
  sameRec(copy.current_carrier_record,e.current_carrier_expected,"copy current physical carrier");
  sameRec(binding.current_carrier_record,e.current_carrier_expected,"binding current physical carrier");
  sameRec(fv.current_carrier_record,e.current_carrier_expected,"validation current physical carrier");
  equal({id:spec.parent.artifact.id,bytes:copy.current_carrier_record.bytes,sha256:copy.current_carrier_record.sha256},hr.parent_current382_artifact,"physical382 current input distinct from385 output");
  sameRec(copy.current_primary_binding_record,spec.parent.primary_binding_record,"physical382 binding");
  sameRec(copy.current_recovery_authority_record,ni.fixed_recovery382_authority.record,"physical382 failure authority");
  sameRec(copy.retained378_primary_binding_record,spec.retained378.primary_binding_record,"retained378 binding");
  sameRec(copy.retained378_recovery_authority_record,ni.fixed_prior_failure_authority.record,"retained378 charged native authority");
  equal(copy.retained378_virtual,true,"378 remains virtual");equal(copy.retained_companion_virtual,true,"376 remains virtual");
  for(const [record,artifact,label]of [[copy.retained378_record,hr.retained378_artifact,"378"],[copy.retained_companion_record,hr.parent_companion_artifact,"376"]])
    equal({bytes:record.bytes,sha256:record.sha256},{bytes:artifact.bytes,sha256:artifact.sha256},"virtual hierarchy "+label);
  need(hr.current_primary_artifact.id!==hr.parent_current382_artifact.id&&hr.parent_current382_artifact.id!==hr.retained378_artifact.id&&hr.retained378_artifact.id!==hr.parent_companion_artifact.id,"four distinct385/382/378/376 roles");
  sameRec(copy.foundation_authority,ni.fixed_foundation_authority.record,"copy accepted Foundation authority");
  equal(copy.copied_files,scope.foundation_context,"exact Foundation-only copied identities");
  equal(copy.project_objects_installed,1,"one copied accepted object");equal(copy.project_files_installed,2,"two copied accepted files");
  for(const k of ["other_parent_project_objects_installed","accepted_dependency_compiles","accepted_dependency_replays","accepted_dependency_audits","native_processes_by_reader","historical_archive_endpoint_requests"])equal(copy[k],0,"copy no historical work "+k);
  equal(copy.native_acceptance_claimed,false,"copy not proof acceptance");
  equal(copy.current_carrier_fully_authenticated,true,"copy parent authentication receipt");
  equal(copy.compact_fully_authenticated,true,"copy compact receipt");
  equal(fv.retained_objects,1,"native one retained object");equal(fv.retained_context_files,2,"native two retained context files");
  equal(fv.new_source_audit_files,6,"native six new source/audit texts");
  equal(Object.keys(fv.parent_context_epoch).sort(),Object.keys(scope.foundation_context).sort(),"exact current Foundation epoch");
  const expectedContext={...scope.foundation_context};
  for(const t of scope.targets) {expectedContext[t.context_source]=t.source;expectedContext[t.context_audit]=t.audit;}
  equal(Object.keys(si.context_before).sort(),Object.keys(expectedContext).sort(),"exact eight-file initial native context");
  equal(si.context_before,sv.context_before,"whole identical before epoch in stage input/result");
  equal(si.context_before,fv.initial_context_records,"whole identical before epoch in Foundation validation");
  need(Object.keys(si.context_before).filter(k=>k.endsWith(".olean")).length===1,"no fresh object in before epoch");
  for(const [path,record]of Object.entries(si.context_before)) {
    sameRec(record,expectedContext[path],"installed path byte identity "+path);
    for(const key of ["size","device","inode","links","mode","mtime_ns","ctime_ns"])need(record[key]!==undefined,"complete original epoch "+path+" "+key);
    need(record.links===1&&(record.mode&61440)===32768,"regular single-link epoch "+path);
  }
  for(const [path,record]of Object.entries(fv.parent_context_epoch))equal(record,si.context_before[path],"unchanged current Foundation full epoch "+path);
  equal(Object.keys(si.direct_dependency_objects),["P196.Foundations.LychrelDigitSums"],"first target exact direct dependency");
  equal(si.direct_dependency_objects,sv.direct_dependency_objects,"whole stage dependency epoch");
  equal(si.direct_dependency_objects,fv.parent_object_epoch,"same current Foundation object epoch");
  sameRec(si.source,I.roots["failed-source"].record,"actual failed source bytes");
  sameRec(si.source,scope.targets[0].source,"source selected by scope");
  equal(si.module,scope.targets[0].module,"attempted exact first module");equal(si.classification,"NEW_SOURCE","first source compile classification");
  need(I.roots["failed-source"].body.split("\n")[216].trim()==="omega","observed source217 omega");
  need(I.roots["failed-source"].body.includes("private theorem scalar_g_hs4"),"private helper location retained");
  equal(scope.targets.length,3,"unchanged three-source scope");
  equal(scope.counts.new_full_endpoints,6,"unchanged planned six full endpoints");
  equal(scope.counts.explicit_arguments,27,"unchanged planned full27");
  equal(attempt.status,"FAILED_NO_FULL_ANCESTRY3_ACCEPTANCE","genuine failed attempt");
  equal(attempt.last_started_stage,"01-compile","last stage first compile");
  need(attempt.completed_stage_records.length===1,"exactly one stage result");
  equal(attempt.completed_stage_records[0].name,"01-compile","recorded only compile01");
  equal(attempt.completed_stage_records[0].status,"FAILED","only stage failed");
  sameRec(attempt.completed_stage_records[0].record,records["stage-results/01-compile.json"],"attempt complete stage-original identity");
  equal(attempt.accepted_fresh_modules,{},"no accepted module");
  equal(attempt.present_fresh_objects,{},"no present fresh object reported");
  equal(attempt.raw_export_errors,[],"no native export errors");
  equal(attempt.provider_requests_by_component,0,"native component no provider request");
  equal(attempt.retained_prefix_native_runs,0,"no accepted prefix rerun");
  equal(attempt.canonical_ledger_written,false,"no ledger write");
  equal(sv.status,"FAILED","stage failure");
  for(const k of ["context_after","process","observed_axioms","canonical_replay_key","mathematical_endpoint_credit"])equal(sv[k],null,"failed stage remains null "+k);
  equal(sv.ledger_written,false,"stage ledger false");equal(sv.trace_synthesized,false,"stage no synthetic trace");
  equal(sv.kind,"compile","stage is compile only");
  equal(p.status,"FAILED","owned process failed");equal(p.returncode,1,"process return1");
  equal(p.raw_streams_complete,true,"failed process complete streams");
  equal(p.timed_out,false,"failure not timeout");equal(p.stream_limit_exceeded,false,"failure not stream truncation");
  for(const k of ["cleanup_error","interrupted_signal","failure"])equal(p[k],null,"process recorded null "+k);
  equal(p.residual_group_after_leader_exit,false,"no residual process group");
  sameRec(p.stdout,records["stages/01-compile/stdout.bin"],"whole failed compiler stdout");
  sameRec(p.stderr,records["stages/01-compile/stderr.bin"],"whole failed compiler stderr");
  equal(bodies["stages/01-compile/stderr.bin"],"","empty failed compiler stderr");
  const stdout=bodies["stages/01-compile/stdout.bin"];
  need(stdout.startsWith(scope.targets[0].context_source+":217:2: error: omega could not prove the goal:\n"),"exact compiler line217 diagnostic");
  need(stdout.includes("a possible counterexample may satisfy the constraints"),"omega diagnostic is possible constraints only");
  need(stdout.includes("sorryAx"),"failed elaboration printed sorryAx retained");
  need(stdout.includes("'"+scope.targets[0].endpoints[1]+"' depends on axioms:"),"diagnostic printed growing endpoint identity");
  equal(before.phase,"before-native","genuine before compiler observation only");
  equal(before.status,"EXACT_VERSION_PASSED","before compiler passed");
  equal(before.process,bp,"embedded compiler process matches complete original");
  need(before.lean_identity.sha256===scope.runtime.lean_sha256,"exact R95 compiler bytes");
  equal(before.version,scope.runtime.expected_version,"exact R95 version");
  equal(bodies["stages/compiler-before-native/stdout.bin"].trim(),scope.runtime.expected_version,"original version stdout");
  sameRec(bp.stdout,records["stages/compiler-before-native/stdout.bin"],"version stdout record");
  sameRec(bp.stderr,records["stages/compiler-before-native/stderr.bin"],"version stderr record");
  equal(bodies["stages/compiler-before-native/stderr.bin"],"","version stderr empty");
  equal(bp.returncode,0,"version exit0");equal(bp.status,"PASS","version processPASS");
  const token=x=>typeof x==="number"&&Number.isSafeInteger(x)?String(x):x&&typeof x.source==="string"?x.source:typeof x==="string"?x:(()=>{throw Error("not an exact numeric token");})();
  const rational=x=>{const s=token(x);need(/^-?\d+(?:\.\d+)?$/.test(s),"plain exact numeric token");const neg=s[0]==="-",v=neg?s.slice(1):s,[a,b=""]=v.split(".");return{n:(neg?-1n:1n)*BigInt(a+b),d:10n**BigInt(b.length),source:s};};
  const le=(x,y)=>{const a=rational(x),b=rational(y);return a.n*b.d<=b.n*a.d;};
  const ceiling=x=>{const a=rational(x);need(a.n>=0n,"positive-debit domain");return Number((a.n+a.d-1n)/a.d);};
  const context=e.runner_temp+"/p196-critical-ancestry3-strict-foundation/context",lean=binding.runtime_root+"/"+scope.runtime.lean_relative_path;
  for(const [label,proc,start]of [["01",p,started],["version",bp,bs]]) {
    for(const key of ["command","environment","cwd","cpu_affinity","cpu_remaining_seconds","overall_remaining_seconds","default_stack_unchanged","raw_stdout","raw_stderr","timeout_seconds","virtual_memory_bytes","source_commit","name"])equal(proc[key],start[key],label+" process/start "+key);
    equal(proc.source_commit,execution.source_commit,label+" source");
    equal(proc.cwd,context,label+" actual native context");
    equal(proc.environment.LEAN_PATH,context,label+" closed project path");
    equal(proc.environment.LEAN_SYSROOT,binding.runtime_root+"/runtime/toolchain",label+" exact runtime root");
    equal(proc.environment.PATH,binding.runtime_root+"/runtime/toolchain/bin:"+e.os_defpath,label+" exact recorded PATH");
    equal(proc.environment.TMPDIR,e.runner_temp,label+" recorded temp");
    equal(proc.environment.LEAN_NUM_THREADS,"1",label+" one Lean thread");
    equal(proc.environment.KERNEL_REPLAY_JOBS,"1",label+" replay jobs1");
    equal(proc.environment.KERNEL_REPLAY_BATCH_SIZE,"1",label+" replay batch1");
    equal(proc.cpu_affinity,[0],label+" one CPU affinity");
    equal(proc.virtual_memory_bytes,8589934592,label+" 8GiB address cap");
    equal(proc.default_stack_unchanged,true,label+" default stack");
    need(le(proc.timeout_seconds,1046),label+" timeout under remaining cumulative wall");
    need(le(proc.cpu_remaining_seconds,1059),label+" CPU allowance under remaining cumulative CPU");
    need(le(proc.elapsed_seconds,proc.timeout_seconds),label+" elapsed below timeout");
  }
  equal(bp.command,[lean,"--version"],"only before version command");
  equal(p.command,[lean,"-j1","-DautoImplicit=false","-DElab.async=false","-DwarningAsError=true","--root="+context,"-o",scope.targets[0].context_object,scope.targets[0].context_source],"exact first compile command with strict flags");
  equal(sv.command,p.command,"stage exact actual command");
  equal(scope.native_group_caps,{wall_seconds:1200,cpu_seconds:1200},"1200 unchanged group caps");
  equal(scope.prior_native_costs,{attempts:1,wall_seconds:154,cpu_seconds:141},"charged historical native prior");
  equal(attempt.native_group_caps,scope.native_group_caps,"attempt original group caps");
  equal(attempt.prior_native_costs,scope.prior_native_costs,"attempt exact prior costs");
  equal(attempt.prior_native_history,scope.retry_history,"complete unchanged native prior history");
  equal(attempt.prior_native_history.charged_prior_native_costs,scope.prior_native_costs,"prior history debit");
  sameRec(attempt.prior_native_history.authority_record,ni.fixed_prior_failure_authority.record,"old378 native authority retained");
  sameRec(attempt.prior_native_history.root_review_record,ni.fixed_prior_failure_root.record,"old378 Root retained");
  sameRec(attempt.prior_native_history.peer_review_record,ni.fixed_prior_failure_peer.record,"old378 peer retained");
  equal(history.charged_prior_native_costs,scope.prior_native_costs,"historical authority exact existing charge");
  const costs=attempt.native_costs,wall=token(costs.current_wall_seconds),cpu=token(costs.current_measured_child_cpu_seconds);
  equal(wall,"16.754325733","whole-attempt wall exact decimal");
  equal(cpu,"2.8510519999999997","whole-attempt child CPU exact decimal");
  equal(costs.prior_wall_seconds,154,"original priorwall");equal(costs.prior_cpu_seconds,141,"original priorCPU");
  equal(costs.wall_cap_seconds,1200,"original wallcap");equal(costs.cpu_cap_seconds,1200,"original CPUcap");
  const cw=ceiling(costs.current_wall_seconds),cc=ceiling(costs.current_measured_child_cpu_seconds);
  equal(cw,17,"exact current wallceil17");equal(cc,3,"exact current CPUceil3");
  const next={attempts:scope.prior_native_costs.attempts+1,wall_seconds:154+cw,cpu_seconds:141+cc};
  equal(next,{attempts:2,wall_seconds:171,cpu_seconds:144},"next cumulative2/171/144");
  equal(rr.costs.current_observed_lexemes,{wall_seconds:wall,measured_child_cpu_seconds:cpu},"Root preserves original decimal lexemes");
  equal(rr.costs.current_charged_ceilings,{wall_seconds:cw,cpu_seconds:cc},"Root exact positive ceilings");
  equal(rr.costs.next_cumulative,next,"Root cumulative arithmetic");
  need(le(p.aggregate_wall_seconds,costs.current_wall_seconds),"owned process aggregate precedes whole attempt measurement");
  need(le(p.elapsed_seconds,costs.current_wall_seconds),"compile elapsed is not whole attempt wall");
  need(171<1200&&144<1200,"positive remaining next cumulative budgets");
  const nc=hi.fixed.component_source.body;
  need(nc.includes('"current_wall_seconds": time.monotonic() - self.started'),"producer measures whole native-group wall");
  need(nc.includes('cpu = used.ru_utime + used.ru_stime - self.cpu_start.ru_utime - self.cpu_start.ru_stime'),"producer measures cumulative child CPU");
  need(nc.includes('"native_costs": self.measured_costs()'),"attempt serializes actual measurement");
  const auth382=parse(ni.fixed_recovery382_authority);
  need(JSON.stringify(auth382).includes("SOURCE_ORDER_DEDUCTION_NOT_MEASURED_COUNTER"),"failed382 source-order qualification preserved");
  equal(nr.failed382_native_attempts_basis,"SOURCE_ORDER_DEDUCTION_NOT_MEASURED_COUNTER","native result prior382 deduction qualification");
  equal(nr.failed382_native_process_count_measured,null,"failed382 preserves unavailable measured counter");
  equal(nr.failed382_extra_native_charge_applied,false,"no extra failed382 native debit");
  const markerRows=[
    ["source_marker","ANCESTRY3_RECOVERY382_SOURCE "],
    ["custody_marker","ANCESTRY3_RECOVERY382_CUSTODY "],
    ["host_failure_marker","ANCESTRY3_RECOVERY382_HOST_FAILURE "],
    ["native_attempt_marker","CRITICAL_ANCESTRY3_ATTEMPT "]
  ],markers={};
  for(const [key,prefix]of markerRows) {
    const matches=stripped.filter(x=>x.startsWith(prefix));
    need(matches.length===1,"one literal current LOG marker "+key);
    const raw=matches[0].slice(prefix.length);
    need(raw===hr[key].raw,"whole marker raw bytes "+key);
    const identity=U.rawIdentity(U.utf8Encode(raw,8388608));sameRec(identity,hr[key].record,"marker identity "+key);
    const value=U.parseLosslessJSON(raw).value;equal(value,hr[key].value,"marker parsed original "+key);
    markers[key]={record:identity,raw,value};
  }
  const custody=markers.custody_marker.value;
  equal(custody.status,"COMPLETE_OUTPUT_INVENTORY","genuine complete custody marker");
  equal(custody.files,249,"249 current payload files");
  equal(custody.custody_errors,0,"no custody errors");
  equal(custody.unverified_files,0,"no unverified files");
  equal(custody.fallback_upload_paths,[],"no fallback output inventory");
  equal(custody.request_counts,{current_job_metadata_requests:1,parent_archive_endpoint_requests:1,parent_storage_transfers:1},"actual sole382 intake counts1/1/1");
  equal(custody.whole_current382_verified,true,"current382 verified by producer");
  equal(custody.exact_runtime_archive_verified,true,"exact R95 verified by producer");
  equal(custody.native_acceptance,false,"collector claims no native acceptance");
  sameRec(custody.binding_record,hr.current_complete_binding_record,"original reported primary binding");
  sameRec(custody.binding_record,rr.current_complete_binding,"Root reported primary binding");
  equal(rr.payload_files,249,"Root payload count");equal(rr.regular_files,250,"binding adds one regularfile");
  equal(markers.native_attempt_marker.value.accepted_fresh_modules,[],"native summary no accepted modules");
  equal(markers.native_attempt_marker.value.stages,1,"native summary one stage");
  equal(markers.native_attempt_marker.value.failure,attempt.failure,"native summary matches failed attempt");
  equal(hr.complete_custody,true,"outer confirms custody only");
  equal(hr.native_verifier_ready,true,"failure originals may enter diagnostic native reader");
  equal(hr.complete_native67,false,"failure is not complete67");
  equal(hr.native_raw_count,13,"outer native13 count");
  equal(hr.separate_binding_copy_count,2,"outer separate2 count");
  equal(hr.mathematical_admission,false,"outer no mathematical admission");
  equal(hr.current_project_object_admission,false,"outer no object admission");
  equal(hr.canonical_replay_key,null,"outer no replay key");
  equal(hr.canonical_ledger_entries_added,0,"outer no ledger credit");
  equal(hr.status,"OBSERVED_PARTIAL_OR_FAILED_NO_NEW_ANCESTRY_ADMISSION","outer failure qualified");
  equal(nr.status,"OBSERVED_PARTIAL_OR_FAILED_NO_NEW_ADMISSION","native failure qualified");
  equal(nr.full_component_admission,false,"native no component admission");
  equal(nr.present_fresh_objects,{},"native no new object observed");
  equal(nr.diagnostic_accepted_fresh_modules,{},"native no accepted prefix");
  equal(nr.attempted_native_stages,["01-compile"],"native one attempted compile");
  equal(nr.compiler_observations,["before-native"],"only genuine compiler-before observed");
  equal(nr.original_acceptance_present,false,"no acceptance original");
  equal(nr.raw_export_errors,[],"native raw error-free");
  need(nr.successful_output_missing_members.includes("critical-ancestry3-acceptance.json")&&nr.successful_output_missing_members.includes("compiler-after-native.json"),"success originals explicitly absent");
  need(!Object.keys(ni.raw_files).some(k=>/02-replay|03-audit|compiler-after-native|critical-ancestry3-acceptance/.test(k)),"no absent successful receipt invented");
  equal(nr.completed_stage_statuses,attempt.completed_stage_records,"complete failed status original retained");
  equal(rr.native_admission,false,"Root no native admission");
  equal(rr.new_endpoint_credit,0,"Root no endpoint credit");
  equal(rr.accepted_endpoint_count,306,"Root existing306 counter retained");
  equal(rr.fresh_objects,[],"Root no fresh object");
  equal(rr.accepted_fresh_modules,[],"Root no fresh module");
  equal(rr.new_replay_or_audit_stages,0,"no new replay/audit stage");
  equal(rr.P196,"UNDECIDED","global problem undecided");
  return {
    schema:"p196-strip-actual385-independent-saved-original-checks-v1",
    status:"PASS_GENUINE_ACTUAL385_FIRST_COMPILE_FAILURE_CUSTODY_ONLY_NO_NATIVE_ADMISSION",
    execution,checks,check_count:checks.length,
    source_roots:Object.fromEntries(Object.entries(I.roots).map(([k,w])=>[k,rec(w.record)])),
    exact_original_records:records,
    native_originals:13,separate_originals:2,
    failed_source:rec(I.roots["failed-source"].record),failed_stage:"01-compile",
    failure_stdout:records["stages/01-compile/stdout.bin"],returncode:1,timed_out:false,
    stage_process_original_present:true,failed_stage_process_field:null,failed_stage_context_after:null,
    diagnostic_sorryAx_rejected:true,source_statement_refuted:false,
    compiler_observations:["before-native"],attempted_native_stages:["01-compile"],
    accepted_fresh_modules:[],fresh_objects:[],new_endpoint_credit:0,accepted_endpoint_count_unchanged:306,
    native_admission:false,canonical_replay_key:null,canonical_ledger_entries_added:0,
    original_context:{retained_objects:1,retained_files:2,initial_objects:1,initial_files:8,full_before_epoch:si.context_before,after_epoch:null},
    cost_authority:{original_attempt:records["attempt-result.json"],prior:{attempts:1,wall_seconds:154,cpu_seconds:141},current_measured_lexemes:{wall_seconds:wall,measured_child_cpu_seconds:cpu},current_conservative_ceilings:{wall_seconds:cw,cpu_seconds:cc},next_cumulative:next,remaining_under1200:{wall_seconds:1200-next.wall_seconds,cpu_seconds:1200-next.cpu_seconds},ceilings_are_measurements:false,failed382_attempt_qualification:"SOURCE_ORDER_DEDUCTION_NOT_MEASURED_COUNTER"},
    custody:{current_output:currentOutput,current_complete_binding_record:rec(custody.binding_record),payload_files:249,regular_files:250,recorded_request_counts:custody.request_counts,input_physical382:hr.parent_current382_artifact,retained378_virtual:hr.retained378_artifact,retained376_virtual:hr.parent_companion_artifact,output_archive_body_held:false,output_primary_binding_body_held:false,peer_authenticated_archive_body:false},
    marker_records:markers,
    authorship_disclosure:I.review_scope.authorship_disclosure,
    operations:{selected_independent_checker_invocations:1,earlier_checker_input_parsing_rejections:1,Root_outer_reader_reinvocations:0,Root_native_reader_reinvocations:0,generic_LOG_decoder_reinvocations:0,separate_LOG_decoder_reinvocations:0,original_provider_requests:0,archive_requests:0,native_executions:0,ref_mutations:0,synthetic_fixtures:0},
    qualification:"Complete supplied raw originals are byte-authenticated and matched to saved transport headers and genuine terminal metadata. No failed proof, sorryAx diagnostic, missing later stage, or artifact-only body is admitted. Prior and current costs remain distinct; whole-attempt decimal ceilings are conservative debits."
  };
}

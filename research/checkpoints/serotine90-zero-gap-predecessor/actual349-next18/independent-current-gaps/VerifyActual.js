/* Genuine actual349 independent review. Pure JavaScript record verification only.
   Frozen current verifiers run once on genuine originals; no Lean, old suites,
   provider acquisition, synthetic fixture, reference mutation, or archive claim. */
function verifyActual349Independent(I,U) {
  const checks=[];
  const req=(v,m)=>{if(!v)throw Error("actual349 peer: "+m);checks.push(m);};
  const eq=(a,b)=>U.equalLosslessValues(a,b);
  const same=(a,b,m)=>req(eq(a,b),m);
  const norm=r=>({bytes:r.bytes,computed_git_blob:r.computed_git_blob??r.git_blob,sha256:r.sha256});
  const ident=s=>U.rawIdentity(U.utf8Encode(s,U.LIMITS.logical_record_bytes));
  function text(p,label,git){
    req(p&&typeof p.body==="string",label+" complete literal body");
    const r=ident(p.body);U.assertIdentity(r,norm(p.record),label);
    req(!git||r.computed_git_blob===git,label+" exact selected identity");return p.body;
  }
  const authored=(p,label,git)=>JSON.parse(text(p,label,git));
  const original=(p,label,git)=>U.parseLosslessJSON(text(p,label,git)).value;
  const pin=(a,b,label)=>{U.assertIdentity(norm(a),norm(b),label);checks.push(label);};
  const lex=x=>typeof x==="number"?String(x):x.source;
  req(I.schema==="p196-current-gaps-actual349-complete-independent-input-v1","Genuine current input schema");
  text(I.utility,"Established byte utility","1d78ea55b85fed2cc301e3a398b0a5569ad07dfa");
  const nativeSource=text(I.native_verifier,"Frozen actual verifier","099efa5320f3420e91cf70b6920cb5e64852bdfe");
  const hostSource=text(I.host_verifier,"Current optional-failure host verifier","877f63b1820555a0b556362931704eb51f8615b0");
  const nds=text(I.native_decoder,"Native decoder","f0b23dd08e96aaad9b3dd705396340ac211bfee1");
  const bds=text(I.binding_decoder,"Separate binding decoder","2af7ea9779298b4e317c1f1ee87b827b07ce5dfc");
  const N=authored(I.native_input,"Root native input","9c63f771016aaf7bf9d6410268f4ae6b3084e422");
  const H=authored(I.host_input,"Root host input","d24b28ecbc41dfe4817a6c8971f7a9c9f3a73499");
  const index=authored(I.raw_original_index,"Complete original publication index","c031c99284664692b6165b0ce7096e66c04e80f1");
  const lean=text(I.selected_source,"Exact compiled source","850f33c42c050d25f282ff83c6b0dbbfc7937da8");
  const audit=text(I.selected_audit,"Exact imported audit","d3535f0fae42d48fb3766eeb0a42e41065ebe034");
  authored(I.accepted_a0_root,"Existing A0 Root admission","fadc67ff39eb2a3606042ccac0bada16bc758782");
  authored(I.accepted_a0_peer,"Existing A0 peer admission","d2092bd6af3abac0dc6fa24d55b34afdcf091454");
  authored(I.source_authorities.verifier_peer,"Existing verifier peer","479e6a067dc1f378c071806e3ebff596c51ecdc7");
  authored(I.source_authorities.host_peer,"Existing host peer","0ef659f21ce811881587e26938df77b9db41975f");
  const e={source_commit:"7ab35a36e2048d2d73598ce7c0e16427434d18a5",base_commit:"fcf8966d1bcb75018daa4772ef2c672360fd6a82",run_id:52080664428,job_id:161036356606,attempt:1};
  for(const [k,v] of Object.entries(e))req(H.execution[k]===v&&N.external_expected[k]===v,"Both inputs bind genuine "+k);
  const log=text(H.original_log,"Closed original LOG","36017d5b064a509315c084146bb3dc5fb4a08a33");
  req(ident(log).bytes===1090489,"Original LOG exact byte count");
  const jobs=original(H.terminal_jobs,"Terminal jobs","a691533660f8cb7ec53ff049acac7dccb72bdd57"),job=jobs.jobs[0];
  req(jobs.total_count===1&&jobs.jobs.length===1,"One terminal job");
  req(job.id===e.job_id&&job.run_id===e.run_id&&job.head_sha===e.source_commit&&job.run_attempt===1,"Terminal execution joins");
  req(job.status==="completed"&&job.conclusion==="success","Genuine terminal SUCCESS");
  req(job.name==="A0 next one module two full9 endpoints"&&job.workflow_name==="A0 next one module two full9 endpoints from accepted core14 R95","Exact display and workflow names");
  const activation=original(H.activation,"Actual activation","0a349206766525aeef41235ef8ad4395eb6381d3");
  const spec=authored(H.host_spec,"Selected host spec","02712be0f24a493253c6605ab5b5647cd872a760");
  text(H.host_source,"Selected host source","afb0b6254f534a9f9161515a27b141c6a74e9e94");
  authored(H.root_source_review,"Root source adoption","152c2cff89e668e38baab3c2b3c90d5bf96fd5cd");
  authored(H.fresh_clearance,"Fresh clearance","21b91e0ec76fe4eab06bd487f604bfb173526936");
  req(activation.base_commit===e.base_commit&&activation.parent_artifact_id===17962474776&&H.activation_delta.length===2,"One current parent and exact two-path clean activation");
  req(activation.root_host_review===norm(H.root_source_review.record).computed_git_blob&&activation.fresh_carrier_clearance===norm(H.fresh_clearance.record).computed_git_blob,"Literal source review and clearance binding");
  const dn=Function(nds+";return decodeOriginal18NativeRaw;")()(log,U,{expectedLog:norm(H.original_log.record)});
  const db=Function(bds+";return decodeNext18HostBindingOriginals;")()(log,U,{log_record:norm(H.original_log.record),source_commit:e.source_commit,run_id:e.run_id,attempt:1,require_both:true});
  same(dn,authored(H.native_decoder,"Root native decode","d4d0d7e569ccf16aa4b3d629136bbb49c93b3d5d"),"Complete native decode exact reproduction");
  same(db,authored(H.binding_decoder,"Root binding decode","52239933643f56d6ab6ecbcdbb3cdc539e154989"),"Complete separate binding decode exact reproduction");
  req(dn.file_count===31&&dn.begin_records===31&&dn.chunk_records===37&&dn.complete_records===31&&dn.raw_bytes===615609,"Native31 exact transport counts");
  req(dn.status==="COMPLETE_HASH_JOINED_EXPORTED_MEMBERS"&&!dn.errors.length&&!dn.incomplete_transfers.length&&!dn.missing_members.length,"All native originals complete");
  req(db.status==="BOTH_ORIGINAL_BINDINGS_COMPLETE"&&db.files.length===2&&db.raw_bytes===37257&&db.native31_files_added===0&&db.incomplete.length===0&&db.missing_bytes_synthesized===0,"Two complete separate original bindings without synthesis");
  const raw={},P={},pins={};
  for(const f of dn.files){
    const bytes=U.decodeCanonicalBase64(f.base64,U.LIMITS.logical_record_bytes),s=U.utf8Decode(bytes);
    pin(U.rawIdentity(bytes),f.record,"Exact original "+f.member);
    req(U.equalBytes(U.utf8Encode(s),bytes),"Original UTF8 roundtrip "+f.member);
    raw[f.member]=s;pins[f.member]=norm(f.record);
    if(f.member.endsWith(".json"))P[f.member]=U.parseLosslessJSON(s).value;
    req(N.raw_files[f.member]&&N.raw_files[f.member].base64===f.base64,"Actual verifier unchanged raw bytes "+f.member);
    pin(N.raw_files[f.member].record,f.record,"Verifier raw identity "+f.member);
    const published=index.native_files.find(x=>x.member===f.member);
    req(!!published,"Published native member "+f.member);pin(published.record,f.record,"Published native identity "+f.member);
  }
  same(Object.keys(N.raw_files).sort(),Object.keys(raw).sort(),"No additional native originals enter the verifier");
  for(const f of db.files){
    const key=f.member==="receipts/current-component-binding.json"?"root_component_binding":"effective_component_binding";
    req(N.external_expected[key].body===f.body,"Unchanged actual binding bytes "+key);
    pin(N.external_expected[key].record,f.record,"Exact actual binding "+key);
    const b=U.parseLosslessJSON(f.body).value;
    for(const [k,v] of Object.entries(e))req(b[k]===v,"Binding "+key+" genuine "+k);
    req(b.workflow_name===spec.workflow.name&&b.job_name==="a0_next18_r95","Component key and workflow in "+key);
  }
  pin(N.external_expected.original_job_log_record,H.original_log.record,"Native external original LOG join");
  pin(N.external_expected.decoder_record,H.native_decoder.record,"Native external decoder join");
  pin(N.external_expected.host_controller_record,H.host_source.record,"Native external host-source join");
  pin(N.external_expected.host_run_binding_record,H.activation.record,"Native external activation join");
  req(N.external_expected.host_source_review==="152c2cff89e668e38baab3c2b3c90d5bf96fd5cd"&&N.external_expected.host_actual_output_review==="39a9486b6e3a5602c191b36d252879b9592a7e0c"&&N.external_expected.terminal_outcome==="SUCCESS","Bound current host authorities and observed outcome");
  const scope=authored(N.fixed_scope,"Frozen full next18 scope","ad7c740fdeed7a4835616306a3be6a20eca265f7"),row=scope.targets[0],mod=row.module;
  req(scope.targets.length===1&&mod==="P196.Direct196Overflow.AZeroMinimumWidthPalindromicCore","Exact one-module fresh scope");
  pin(row.source,I.selected_source.record,"Selected source in scope");pin(row.audit,I.selected_audit.record,"Selected audit in scope");
  same(row.full_statements.map(x=>x.explicit_arguments),[9,9],"Two literal full9 interfaces");
  for(const f of row.full_statements){
    req(lean.includes(f.public_header),"Literal public header "+f.endpoint);
    req(audit.includes(f.full_header+" :=\n  "+f.full_call),"Literal full imported call "+f.endpoint);
    req(audit.includes("#print axioms "+f.endpoint),"Imported axiom query "+f.endpoint);
  }
  const parent=P["next18-parent26-validation.json"],accept=P["next18-acceptance.json"],attempt=P["attempt-result.json"];
  req(parent.status==="EXACT26_PARENT_OBJECTS_AND_FULL63_CONTEXT_RESTORED","Actual exact parent restoration");
  req(Object.keys(parent.base_parent_context_epoch).length===60&&Object.keys(parent.parent_context_epoch).length===63&&Object.keys(parent.parent_object_epoch).length===26,"Actual base60 and accepted26/63 context");
  req(parent.accepted_object_recompilations===0&&parent.accepted_object_replays===0&&parent.new_source_compilations===0&&parent.provider_requests_by_component===0,"Restoration without old native work");
  pin(parent.accepted_a0_parent.root_admission_record,I.accepted_a0_root.record,"Existing A0 Root admission reused");
  pin(parent.accepted_a0_parent.independent_review_record,I.accepted_a0_peer.record,"Existing A0 independent admission reused");
  req(parent.accepted_a0_validation.accepted_source_compiles===0&&parent.accepted_a0_validation.accepted_object_replays===0&&parent.accepted_a0_validation.accepted_full_audit_reruns===0,"No accepted A0 triple rerun");
  const origA0=original(N.external_expected.accepted_a0_original_acceptance,"Original accepted A0 receipt","750b9db9882448542a5a35214402720b61f609dc");
  same(parent.accepted_a0_validation.original_final26_context,origA0.final_context_records,"Historical A0 final26 context retained losslessly");
  req(norm(parent.accepted_a0_parent.object_record).computed_git_blob==="c39965095ea8ae2d23a413fa960f2285d74f17a1"&&parent.accepted_a0_parent.object_record.bytes===475112,"Exact admitted A0 object authority");
  const stages=["01-compile","02-replay","03-audit"],all=["compiler-before-native",...stages,"compiler-after-native"];
  for(const name of all){
    const proc=P["stages/"+name+"/process-result.json"],start=P["stages/"+name+"/started.json"];
    req(proc.status==="PASS"&&proc.returncode===0&&proc.failure===null&&proc.timed_out===false,"Successful actual process "+name);
    req(proc.cleanup_error===null&&proc.interrupted_signal===null&&proc.raw_streams_complete===true&&proc.stream_limit_exceeded===false&&proc.residual_group_after_leader_exit===false,"Complete process and streams "+name);
    req(proc.source_commit===e.source_commit&&start.source_commit===e.source_commit,"Original process source "+name);
    same(start.command,proc.command,"Original started/result command "+name);
    same(start.environment,proc.environment,"Original started/result environment "+name);
    same(proc.cpu_affinity,[0],"Single CPU affinity "+name);
    req(proc.virtual_memory_bytes===8589934592&&proc.default_stack_unchanged===true,"Exact memory/default stack "+name);
    req(proc.environment.LEAN_NUM_THREADS==="1"&&proc.environment.KERNEL_REPLAY_JOBS==="1"&&proc.environment.KERNEL_REPLAY_BATCH_SIZE==="1","Single-thread controls "+name);
    pin(proc.stdout,pins["stages/"+name+"/stdout.bin"],"Original stdout identity "+name);
    pin(proc.stderr,pins["stages/"+name+"/stderr.bin"],"Original stderr identity "+name);
    req(raw["stages/"+name+"/stderr.bin"]==="","Actual empty stderr "+name);
  }
  for(const name of stages){
    const r=P["stage-results/"+name+".json"],inp=P["stage-inputs/"+name+".json"];
    req(r.status==="PASS"&&r.error===null&&r.module===mod&&r.classification==="NEW_SOURCE","Exact fresh native stage "+name);
    same(r.process,P["stages/"+name+"/process-result.json"],"Complete original process in stage receipt "+name);
    same(inp.context_before,r.context_before,"Stage-input context epoch "+name);
    same(inp.direct_dependency_objects,r.direct_dependency_objects,"Stage-input dependency epoch "+name);
    req(Object.keys(r.direct_dependency_objects).length===1,"Single direct admitted A0 dependency "+name);
    pin(Object.values(r.direct_dependency_objects)[0],parent.accepted_a0_parent.object_record,"Actual admitted A0 dependency bytes "+name);
    req(r.ledger_written===false&&r.trace_synthesized===false&&r.canonical_replay_key===null,"No invented key/ledger/trace "+name);
  }
  const c=P["stage-results/01-compile.json"],r=P["stage-results/02-replay.json"],a=P["stage-results/03-audit.json"];
  req(Object.keys(c.context_before).length===65&&Object.keys(c.context_after).length===66,"Actual initial26/65 to final27/66");
  same(Object.keys(c.context_after).filter(x=>!Object.hasOwn(c.context_before,x)),[row.context_object],"Only the new object appears at compile");
  req(Object.keys(parent.parent_context_epoch).every(k=>eq(parent.parent_context_epoch[k],c.context_before[k])),"All63 restored parent epochs exact at compile start");
  req(Object.keys(c.context_before).every(k=>eq(c.context_before[k],c.context_after[k])),"All65 initial epochs unchanged by compile");
  same(r.context_before,c.context_after,"Replay uses exactly the compiled context");
  same(r.context_after,r.context_before,"Replay leaves complete context unchanged");
  same(a.context_before,r.context_after,"Audit starts from the same replayed context");
  same(a.context_after,a.context_before,"Audit leaves complete context unchanged");
  same(accept.final_context_records,a.context_after,"Acceptance exact final66 context");
  same(accept.parent_context_epoch,parent.parent_context_epoch,"Acceptance exact restored63 context");
  same(accept.fresh_modules[mod].object,c.context_after[row.context_object],"Accepted object is exactly compiled/replayed/audited");
  req(accept.fresh_modules[mod].object.git_blob==="dd99a181792b2bd43eccdb0e85727d3ab48fae43"&&accept.fresh_modules[mod].object.bytes===380248,"Actual new object380248-byte pin");
  same(accept.fresh_modules[mod].full_statements,row.full_statements,"Actual full9 plus9 complete statements");
  same(accept.fresh_modules[mod].endpoints,row.endpoints,"Actual exact two endpoints");
  same(c.observed_axioms,a.observed_axioms,"Source and full audit axiom maps agree");
  for(const endpoint of row.endpoints)same(a.observed_axioms[endpoint],["Classical.choice","Quot.sound","propext"],"Exact permitted axiom set "+endpoint);
  req(raw["stages/01-compile/stdout.bin"]===raw["stages/03-audit/stdout.bin"]&&!/sorryAx/.test(raw["stages/01-compile/stdout.bin"]),"Byte-identical complete source/audit observations without sorry");
  req(raw["stages/02-replay/stdout.bin"]==="replaying "+mod+"\n","Actual replay names the same compiled module");
  const version="Lean (version 4.19.0, x86_64-unknown-linux-gnu, commit 6caaee842e94, Release)\n";
  req(raw["stages/compiler-before-native/stdout.bin"]===version&&raw["stages/compiler-after-native/stdout.bin"]===version,"Both exact original compiler observations");
  same(P["compiler-before-native.json"].lean_identity,P["compiler-after-native.json"].lean_identity,"Compiler bytes and epochs remain unchanged");
  req(accept.fresh_module_count===1&&accept.fresh_full_endpoint_count===2&&accept.fresh_explicit_arguments===18&&accept.fresh_source_compilations===1&&accept.fresh_same_object_replays===1&&accept.fresh_full_imported_audits===1,"Actual1/full2/18/three native stages");
  req(accept.retained_parent_objects===26&&accept.retained_parent_context_files===63&&accept.final_context_objects===27&&accept.final_context_files===66,"Actual retained and final context counts");
  req(accept.retained_prefix_recompilations===0&&accept.retained_prefix_replays===0&&accept.retained_prefix_audit_reruns===0,"Zero accepted native reruns");
  req(accept.canonical_ledger_entries_added===0&&accept.canonical_ledger_written===false&&accept.canonical_replay_key===null&&accept.trace_synthesized===false,"No synthetic canonical credit");
  same(accept.whole_genuine_current295_ledger,scope.parent_contract.genuine_current295_ledger,"Existing genuine ledger stays exact");
  req(accept.native_group_caps.wall_seconds===1200&&accept.native_group_caps.cpu_seconds===1200&&attempt.native_prior_debits.wall_seconds===0&&attempt.native_prior_debits.cpu_seconds===0,"Unchanged1200 group caps and separate next18 zero prior attempt");
  req(lex(accept.aggregate_native_wall_seconds)==="22.77411571199991"&&lex(attempt.aggregate_native_wall_seconds)==="22.77981098300006","Both cumulative wall lexemes preserved exactly");
  req(attempt.status==="A0_NEXT_ONE_MODULE_TWO_FULL_ENDPOINTS18_ACCEPTED"&&attempt.failure===null&&attempt.raw_export_errors.length===0,"Successful actual attempt and full export");
  const lines=log.split(/\r?\n/);
  function marker(name){const hits=lines.filter(s=>s.includes(" "+name+" "));req(hits.length===1,"One original "+name+" marker");return U.parseLosslessJSON(hits[0].slice(hits[0].indexOf(" "+name+" ")+name.length+2)).value;}
  const custody=marker("A0_NEXT18_CORE14_CUSTODY"),selection=marker("A0_NEXT18_COMPACT");
  req(custody.files===951&&custody.status==="COMPLETE_OUTPUT_INVENTORY"&&custody.custody_errors===0&&custody.unverified_files===0,"Reported complete951 primary payload inventory");
  same(custody.request_counts,{current_job_metadata_requests:1,parent_archive_endpoint_requests:1,parent_storage_transfers:1},"Reported sole current-parent intake counters");
  req(custody.whole_accepted_a0_verified&&custody.retained_compact320_verified&&custody.native_acceptance===false,"Reported custody remains separate from native admission");
  const artifacts=original(H.artifacts_metadata_original,"Original current artifacts metadata","666cd01087242297c9147de0d24afa3ed4252674");
  req(artifacts.total_count===1&&artifacts.artifacts.length===1,"Only one current uploaded artifact");
  const artifact=artifacts.artifacts[0];
  req(artifact.id===17964920078&&artifact.size_in_bytes===2178043270&&artifact.digest==="sha256:dfcafa010b1ac0360c66a40672ee4ccd6bef080c98ec27c9e0ba0d232ca66b48","Exact primary-only metadata");
  req(artifact.workflow_run.id===e.run_id&&artifact.workflow_run.head_sha===e.source_commit&&!artifact.expired,"Primary belongs to genuine current execution");
  req(selection.primary_artifact_id===artifact.id&&selection.primary_archive_sha256===artifact.digest.slice(7),"Selected manifest bound to real primary");
  req(selection.selected_existing_files===700&&selection.regular_files_including_manifest===701&&selection.total_bytes_including_manifest===801298632,"Complete local companion selection counts");
  req(selection.manifest_record.computed_git_blob==="2892572e72b6a8add83ee91ba2f53b4eb35c3eec"&&selection.manifest_record.bytes===416114,"Exact selected-but-not-uploaded manifest identity");
  req(lines.filter(s=>s.includes("##[error]An error occurred trying to start process ")&&s.endsWith("Argument list too long")).length===1,"Genuine optional-upload argument-list failure");
  req(!artifacts.artifacts.some(x=>x.name==="a0-next18-core14-compact-"+e.run_id+"-1"),"No companion artifact inferred from completed selection");
  req(H.current_output_archive_body_requests===0&&H.current_output_archive_bodies_held===false&&H.original_log_acquisition_requests===1,"Closed one LOG; current ZIPs remain unrequested");
  const hostResult=Function(hostSource+";return verifyNext18Actual349HostBoundary;")()(H,U);
  const hostRecord=ident(JSON.stringify(hostResult,null,2)+"\n");
  pin(hostRecord,I.expected_host_output,"Root current host67 exact reproduction once");
  req(hostResult.check_count===67&&hostResult.status==="PASS_GENUINE_CURRENT_HOST_OUTPUT_BOUNDARY_NATIVE_ADMISSION_PENDING","Genuine host boundary67 passes");
  const nativeResult=Function(nativeSource+";return verifyA0Next18Actual;")()(N,U);
  const nativeRecord=ident(JSON.stringify(nativeResult,null,2)+"\n");
  pin(nativeRecord,I.expected_native_output,"Frozen099 genuine output exact reproduction once");
  req(nativeResult.check_count===12&&nativeResult.status==="MATCHED_A0_NEXT18_COMPONENT_ORIGINALS_PENDING_ROOT_HOST_ADMISSION","Frozen actual verifier passes all12 groups");
  req(nativeResult.full_host_or_archive_admission===false&&nativeResult.binary_payloads_acquired_or_authenticated_by_this_verifier===false,"Native verifier does not claim output archive or binary acquisition");
  req(I.acquisition.original_LOG_requests_by_root===1&&I.acquisition.original_LOG_closed===true&&I.acquisition.current_output_archive_requests===0,"Honest closed original acquisition boundary");
  req(Object.values(I.actions).every(x=>x===0),"No native/provider/ref/synthetic operations in review");
  return {schema:"p196-current-gaps-actual349-independent-checks-v1",status:"PASS_INDEPENDENT_GENUINE_NEXT18_ORIGINALS_AND_HOST_BOUNDARY",
    execution:e,checks,check_count:checks.length,
    native_verifier_reproduction:{source:norm(I.native_verifier.record),output:nativeRecord,invocations:1,groups:12},
    host_verifier_reproduction:{source:norm(I.host_verifier.record),output:hostRecord,invocations:1,checks:67},
    raw_files:31,raw_bytes:615609,separate_host_bindings:2,host_binding_bytes:37257,
    current_scope:{new_modules:1,full_endpoints:2,explicit_arguments:18,native_stages:3,compiler_observations:2,retained_objects:26,retained_context_files:63,initial_context_files:65,final_objects:27,final_context_files:66},
    full_statements:row.full_statements,new_object_record:norm(accept.fresh_modules[mod].object),
    object_payload:"ARTIFACT_ONLY_NOT_ACQUIRED_BY_THIS_REVIEW",primary_binding_record:norm(custody.binding_record),primary_binding_body:"ARTIFACT_ONLY_NOT_FETCHED",
    optional_companion:{status:"SELECTION_COMPLETE_UPLOAD_FAILED_ARGUMENT_LIST_TOO_LONG",artifact:null,manifest_record:norm(selection.manifest_record),manifest_body:"NOT_HELD_NOT_IN_PRIMARY",native_reruns_authorized:0},
    current_output_archive_requests:0,original_log_requests_by_root:1,original_log_closed:true,
    exact_wall_lexemes:{compile:lex(P["stages/01-compile/process-result.json"].elapsed_seconds),replay:lex(P["stages/02-replay/process-result.json"].elapsed_seconds),audit:lex(P["stages/03-audit/process-result.json"].elapsed_seconds),acceptance:lex(accept.aggregate_native_wall_seconds),attempt:lex(attempt.aggregate_native_wall_seconds)},
    completed_cpu_measurement:null,canonical_key:null,new_ledger_entries:0,accepted_native_reruns:0,
    root_final_admission_required:true,source_authorship_disclosure:I.disclosure,actions:I.actions,p196:"UNRESOLVED"};
}

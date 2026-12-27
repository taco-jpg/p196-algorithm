function verifyActual378IndependentFailure(I,U){
const checks=[];const req=(x,m)=>{if(!x)throw Error("Actual378 peer: "+m);checks.push(m);};
const eq=(a,b,m)=>req(U.equalLosslessValues(a,b),m);
const pin=r=>({bytes:r.bytes??r.size,computed_git_blob:r.computed_git_blob??r.git_blob,sha256:r.sha256});
function text(w,l){req(w&&typeof w.body==="string",l+" whole body");U.assertIdentity(U.rawIdentity(U.utf8Encode(w.body,33554432)),pin(w.record),l);checks.push(l+" whole byte identity");return w.body;}
function original(w,l){return U.parseLosslessJSON(text(w,l));}
function report(w,l){return JSON.parse(text(w,l));}
req(I.schema==="p196-actual378-independent-failure-input-v1","Exact original-evidence input");
const A=I.artifacts;for(const[k,w]of Object.entries(A))text(w,"Saved "+k);
const oi=report(A.outer_input,"Root outer input"),o=report(A.outer_result,"Root outer747 result"),ni=report(A.native_input,"Root native input"),n=report(A.native_result,"Root native8 result");
const d=report(A.native_decoder,"Original13 extraction"),b=report(A.binding_decoder,"Original binding/copy2 extraction");
const log=text(A.log,"Whole LOG"),job=original(A.jobs,"Terminal jobs").value.jobs[0],run=original(A.run,"Terminal run").value,arts=original(A.artifacts,"Artifact metadata").value;
const intent=report(A.log_intent,"LOG intent"),closure=report(A.log_closure,"LOG closure"),adoption=report(A.outer_adoption,"Root partial-only adoption");
const e={source_commit:"01e4f5675d348f8bebfaace5f9beb3c1348305b2",base_commit:"a9ebddc965e633fd8a1cb03eb2e14853e5468c0a",run_id:52125243745,job_id:161179168473,attempt:1,terminal_outcome:"FAILURE"};
eq(oi.execution,e,"Exact genuine failed execution");eq(o.execution,e,"Outer result execution");
for(const k of ["source_commit","base_commit","run_id","job_id","attempt"])eq(n.execution[k],e[k],"Native result execution "+k);
req(run.id===e.run_id&&run.head_sha===e.source_commit&&run.run_attempt===1&&run.status==="completed"&&run.conclusion==="failure","Terminal run failure");
req(job.id===e.job_id&&job.run_id===e.run_id&&job.head_sha===e.source_commit&&job.run_attempt===1&&job.status==="completed"&&job.conclusion==="failure","Terminal job failure");
for(const [name,wanted]of [["Verify literal ancestry3 and genuine copy authority before any request","success"],["Authenticate one runtime companion copy exact Foundation and run ancestry3","failure"],["Preserve whole companion and complete or partial current originals","success"],["Upload whole runtime companion and current ancestry3 evidence","success"]]){const rows=job.steps.filter(s=>s.name===name);req(rows.length===1&&rows[0].status==="completed"&&rows[0].conclusion===wanted,"Exact observed workflow step "+name);}
eq(intent.execution,e,"Intent exact execution");eq(closure.execution,e,"Closure exact execution");
req(intent.allowed_calls===1&&intent.calls_before_request===0&&closure.actual_calls===1&&closure.retry_allowed===false,"Exactly one initiated LOG request now closed");
eq(pin(closure.intent),pin(A.log_intent.record),"Closure joins original intent");eq(pin(closure.original_log),pin(A.log.record),"Closure joins original whole LOG");
req(closure.status==="SAVED_EXACT_ONCE_ENDPOINT_CLOSED"&&closure.current_output_archive_requests===0&&closure.current_output_archive_bodies_held===false,"No current archive payload acquired");
for(const[role,slot]of [["jobs","terminal_jobs"],["log","original_log"],["native_decoder","native_decoder"],["binding_decoder","binding_decoder"],["artifacts","artifacts_metadata_original"]]){eq(pin(oi[slot].record),pin(A[role].record),"Outer original pin "+role);req(oi[slot].body===A[role].body,"Outer original body unchanged "+role);}
req(o.check_count===747&&o.checks.length===771&&o.status==="OBSERVED_PARTIAL_OR_FAILED_NO_NEW_ANCESTRY_ADMISSION","Original outer747 is diagnostic only");
req(n.check_count===8&&n.checks.length===8&&n.status==="OBSERVED_PARTIAL_OR_FAILED_NO_NEW_ADMISSION","Original native8 is diagnostic only");
req(o.mathematical_admission===false&&o.current_project_object_admission===false&&n.full_component_admission===false,"Zero new proof/object admission");
req(adoption.accepted_delta===0&&adoption.accepted_total===306,"Root accepted counter unchanged");
eq(pin(adoption.host_input),pin(A.outer_input.record),"Root adoption whole input");eq(pin(adoption.host_review),pin(A.outer_result.record),"Root adoption exact outer result");
const scope=JSON.parse(oi.fixed.component_scope.body),hs=JSON.parse(oi.host_spec.body);
req(pin(oi.fixed.component_source.record).computed_git_blob==="b9b2bc84d84000076dd5ae0182e6e7ce0e767464"&&pin(oi.fixed.component_scope.record).computed_git_blob==="e0a1225ace0de40d1951a16058f9a1fc9fba61eb","Literal executed native producer/scope");
req(pin(oi.host_source.record).computed_git_blob==="6c1a5e4e3e27b37e6afd9c981267adbc866980be"&&pin(oi.host_spec.record).computed_git_blob==="acfd6a9f62dc65e6a29bded72f945ec82d1992a3","Literal executed host/spec");
req(pin(oi.source_verifier).computed_git_blob==="cf8b6ad263f7a81d6b9e291d178c2c591dd3f9ba"&&pin(ni.source_verifier).computed_git_blob==="66bcbd42ae96d944edc79f02e3f726e00729099d","Exact selected actual readers, not re-invoked");
const expected=["attempt-result.json","compiler-before-native.json","critical-ancestry3-foundation-validation.json","stage-inputs/01-compile.json","stage-results/01-compile.json"];
for(const name of ["compiler-before-native","01-compile"])for(const tail of ["started.json","process-result.json","stdout.bin","stderr.bin"])expected.push("stages/"+name+"/"+tail);
eq(d.files.map(f=>f.member).sort(),expected.slice().sort(),"Exactly13 genuine failed-prefix originals");
eq(Object.keys(ni.raw_files).sort(),expected.slice().sort(),"Native input same13 originals");
eq(pin(d.original_log),pin(A.log.record),"Native extraction exact LOG");eq(pin(b.original_log),pin(A.log.record),"Separate extraction exact LOG");
req(d.status==="COMPLETE_HASH_JOINED_EXPORTED_MEMBERS"&&d.file_count===13&&d.raw_bytes===31503,"Complete transport of13, not proof success67");
for(const k of ["errors","missing_members","incomplete_transfers"])req(Array.isArray(d[k])&&d[k].length===0,"No native transport "+k);
const clean=s=>s.replace(/\r$/,"").replace(/^[ \t]*(?:\uFEFF[ \t]*)?/,"").replace(/^\d{4}-\d{2}-\d{2}T\d{2}:\d{2}:\d{2}(?:\.\d+)?Z[ \t]+/,"");
const lines=log.split("\n").map(clean),frames=[];
for(let i=0;i<lines.length;i++){const m=/^ORIGINAL18_NATIVE_RAW_(BEGIN|CHUNK|COMPLETE) (\{.*\})$/.exec(lines[i]);if(m)frames.push({kind:m[1],value:U.parseLosslessJSON(m[2]).value,line:i+1});}
req(frames.filter(f=>f.kind==="BEGIN").length===13&&frames.filter(f=>f.kind==="COMPLETE").length===13&&frames.filter(f=>f.kind==="CHUNK").length===11,"Exact13 BEGIN/11 CHUNK/13 COMPLETE; two empty streams");
const raw={},v={},analysis={};
for(const f of d.files){
 const bytes=U.decodeCanonicalBase64(f.base64);U.assertIdentity(U.rawIdentity(bytes),pin(f.record),f.member);checks.push("Raw byte identity "+f.member);
 const nf=ni.raw_files[f.member];eq(pin(nf.record),pin(f.record),"Native input raw pin "+f.member);req(nf.base64===f.base64,"Native input raw bytes "+f.member);
 eq(pin(o.native_raw_records[f.member]),pin(f.record),"Outer raw pin "+f.member);eq(pin(n.raw_records[f.member]),pin(f.record),"Native result raw pin "+f.member);
 const fs=frames.filter(x=>x.value.transfer===f.transfer),beg=fs.filter(x=>x.kind==="BEGIN"),end=fs.filter(x=>x.kind==="COMPLETE"),chunks=fs.filter(x=>x.kind==="CHUNK");
 req(beg.length===1&&end.length===1&&beg[0].line===f.begin_line&&end[0].line===f.complete_line,"Unique original framing "+f.member);
 const h=beg[0].value;eq(h,end[0].value,"Identical begin/complete record "+f.member);
 req(h.member===f.member&&h.chunk_bytes===32768&&h.chunks===Math.ceil(bytes.length/32768)&&chunks.length===h.chunks,"Exact chunk plan "+f.member);eq(pin(h.record),pin(f.record),"Header identity "+f.member);
 const joined=new Uint8Array(bytes.length);let offset=0;
 for(let j=0;j<chunks.length;j++){const x=chunks[j],c=x.value;req(x.line>beg[0].line&&x.line<end[0].line&&c.member===f.member&&c.number===j&&c.offset===offset,"Ordered complete chunk "+f.member+"/"+j);eq(pin(c.file_record),pin(f.record),"Chunk whole pin "+f.member+"/"+j);const z=U.decodeCanonicalBase64(c.base64);U.assertIdentity(U.rawIdentity(z),pin(c.chunk_record),f.member+" chunk");req(z.length===Math.min(32768,bytes.length-offset),"Bounded exact chunk bytes "+f.member+"/"+j);joined.set(z,offset);offset+=z.length;}
 req(offset===bytes.length&&U.equalBytes(joined,bytes),"Complete LOG byte join "+f.member);
 const body=U.utf8Decode(bytes);raw[f.member]={record:pin(f.record),bytes,body};if(f.member.endsWith(".json")){analysis[f.member]=U.parseLosslessJSON(body);v[f.member]=analysis[f.member].value;}
}
req(d.files.filter(f=>f.record.bytes===0).length===2,"Two empty stderr/stdout originals retained");
const bindingName="receipts/current-component-binding.json",copyName="receipts/foundation-copy.original.json";
eq(b.files.map(f=>f.member).sort(),[bindingName,copyName].sort(),"Exactly binding plus Foundation copy originals");
req(b.status==="BOTH_BINDING_AND_FOUNDATION_COPY_ORIGINALS_COMPLETE"&&b.raw_bytes===5204&&b.incomplete.length===0&&b.native_raw_members_added===0&&b.native_acceptance===false&&b.missing_bytes_synthesized===0,"Separate complete original export, no added native/proof content");
const separate={};for(const f of b.files){const value=original(f,"Separate "+f.member).value;separate[f.member]={value,record:pin(f.record)};eq(pin(o.separate_original_records[f.member]),pin(f.record),"Outer separate exact pin "+f.member);}
const binding=separate[bindingName].value,copy=separate[copyName].value;
eq(ni.external_expected,{...o.native_input_bridge,host_actual_output_review:A.outer_result.record.computed_git_blob},"Exact one-field native bridge completion");
{const f=b.files.find(f=>f.member===bindingName);eq(ni.external_expected.component_binding_original,{record:f.record,body:f.body},"Native input whole binding original");}
{const f=b.files.find(f=>f.member===copyName);eq(ni.external_expected.foundation_copy_original,{record:f.record,body:f.body},"Native input whole copy original");}
for(const x of [binding,copy])for(const k of ["source_commit","base_commit","run_id","job_id","attempt"])eq(x[k],e[k],"Original execution "+x.schema+"/"+k);
const temp="/home/runner/work/_temp/";
eq(ni.external_expected.materialization_paths,{input_root:temp+hs.paths.inputs_directory,runtime_root:temp+hs.paths.runtime_directory,whole_current_carrier_custody:temp+hs.paths.output_directory+"/"+hs.paths.archive},"Exact genuine runtime/input/carrier paths");
for(const k of ["input_root","runtime_root","whole_current_carrier_custody"])eq(binding[k],ni.external_expected.materialization_paths[k],"Original binding materialized "+k);
eq(pin(binding.foundation_copy_receipt_record),separate[copyName].record,"Binding authenticates whole original copy receipt");
eq(copy.copied_files,scope.foundation_context,"Exact two copied Foundation source/object identities");
req(copy.project_files_installed===2&&copy.project_objects_installed===1&&copy.other_parent_project_objects_installed===0&&copy.current_carrier_fully_authenticated===true&&copy.compact_fully_authenticated===true,"Only authenticated Foundation pair installed");
for(const k of ["accepted_dependency_audits","accepted_dependency_compiles","accepted_dependency_replays","historical_archive_endpoint_requests","native_processes_by_reader"])req(copy[k]===0,"Copy receipt zero "+k);
eq(pin(copy.current_carrier_record),pin(binding.current_carrier_record),"Same current companion custody");
eq(pin(binding.controller_record),pin(oi.fixed.component_source.record),"Binding exact native source");eq(pin(binding.scope_record),pin(oi.fixed.component_scope.record),"Binding exact native scope");
const parent=v["critical-ancestry3-foundation-validation.json"],stageInput=v["stage-inputs/01-compile.json"],stage=v["stage-results/01-compile.json"],proc=v["stages/01-compile/process-result.json"],start=v["stages/01-compile/started.json"],attempt=v["attempt-result.json"];
const expectedContext={...scope.foundation_context};for(const t of scope.targets){expectedContext[t.context_source]=t.source;expectedContext[t.context_audit]=t.audit;}
eq(Object.keys(parent.initial_context_records).sort(),Object.keys(expectedContext).sort(),"Strict exact8-file initial context");
for(const[k,r]of Object.entries(expectedContext))eq(pin(parent.initial_context_records[k]),pin(r),"Original context exact body "+k);
req(Object.keys(parent.initial_context_records).length===8&&Object.keys(parent.parent_context_epoch).length===2&&parent.retained_objects===1&&parent.retained_context_files===2&&parent.new_source_audit_files===6,"Strict1/2 to1/8 without old25/31 restoration");
eq(parent.initial_context_records,stage.context_before,"Lossless original epoch parent to stage");eq(stageInput.context_before,stage.context_before,"Lossless original stage input epoch");
eq(stage.direct_dependency_objects,parent.parent_object_epoch,"Exact dependency object original epoch");eq(stageInput.direct_dependency_objects,stage.direct_dependency_objects,"Exact stage input dependency epoch");
eq(pin(parent.current_copy_receipt_record),separate[copyName].record,"Native restoration authenticates separate copy");
eq(pin(parent.current_carrier_record),pin(copy.current_carrier_record),"Native restoration same whole companion");
for(const k of ["accepted_dependency_audits","accepted_dependency_compiles","accepted_dependency_replays","other_parent_project_objects_installed","provider_requests_by_component"])req(parent[k]===0,"Native restoration zero "+k);
const first=scope.targets[0];req(first.module==="P196.Direct196Nongrowth.GroupThreeXPrefixPredecessor"&&pin(first.source).computed_git_blob==="e5731216bd821564a1c704d19e0362e6a25922c5","Exact failed first source");
req(stage.status==="FAILED"&&stage.kind==="compile"&&stage.classification==="NEW_SOURCE"&&stage.module===first.module&&stageInput.module===first.module,"Only first fresh source compile failed");
eq(pin(stageInput.source),pin(first.source),"Failed stage exact source identity");
for(const k of ["process","context_after","observed_axioms","mathematical_endpoint_credit","canonical_replay_key"])req(stage[k]===null,"Preserve genuine failed stage NULL "+k);
req(stage.ledger_written===false&&stage.trace_synthesized===false,"No canonical ledger or reconstructed trace");
eq(stage.command,proc.command,"Stage and separate process command");eq(start.command,proc.command,"Started and process command");eq(start.environment,proc.environment,"Whole environment original join");
const context=temp+hs.paths.child_work_directory+"/context",lean=temp+hs.paths.runtime_directory+"/runtime/toolchain/bin/lean";
eq(proc.command,[lean,"-j1","-DautoImplicit=false","-DElab.async=false","-DwarningAsError=true","--root="+context,"-o",first.context_object,first.context_source],"Exact strict current compile command");
req(proc.cwd===context&&proc.source_commit===e.source_commit&&proc.name==="01-compile","Current source and working directory");
req(proc.returncode===1&&proc.status==="FAILED"&&proc.timed_out===false&&proc.stream_limit_exceeded===false&&proc.raw_streams_complete===true&&proc.warning_seen===false,"Observed rc1 without timeout or stream truncation");
req(proc.cleanup_error===null&&proc.interrupted_signal===null&&proc.residual_group_after_leader_exit===false,"No cleanup or residual-group failure");
req(proc.virtual_memory_bytes===8589934592&&proc.default_stack_unchanged===true,"Original8GiB/default-stack limits");eq(proc.cpu_affinity,[0],"Original one-CPU affinity");
req(raw["stages/01-compile/stdout.bin"].body===""&&raw["stages/01-compile/stderr.bin"].body==="INTERNAL PANIC: out of memory\n","Exact empty stdout and compiler OOM stderr");
eq(pin(proc.stdout),raw["stages/01-compile/stdout.bin"].record,"Process authenticates empty stdout");eq(pin(proc.stderr),raw["stages/01-compile/stderr.bin"].record,"Process authenticates OOM stderr");
const compiler=v["compiler-before-native.json"],cp=v["stages/compiler-before-native/process-result.json"];
req(compiler.status==="EXACT_VERSION_PASSED"&&compiler.phase==="before-native"&&compiler.version==="Lean (version 4.19.0, x86_64-unknown-linux-gnu, commit 6caaee842e94, Release)","Genuine exact R95 compiler observation");
eq(compiler.process,cp,"Compiler receipt whole original process");req(cp.returncode===0&&cp.status==="PASS"&&cp.timed_out===false&&cp.raw_streams_complete===true,"Compiler version process passed");
req(compiler.lean_identity.sha256==="92c3d35b5bfaa5e0fea413a775d504cf46cd95e1345df61c2274f76779e7e023","Exact R95 Lean executable identity");
req(raw["stages/compiler-before-native/stdout.bin"].body===compiler.version+"\n"&&raw["stages/compiler-before-native/stderr.bin"].body==="","Exact version streams");
eq(pin(cp.stdout),raw["stages/compiler-before-native/stdout.bin"].record,"Version stdout pin");eq(pin(cp.stderr),raw["stages/compiler-before-native/stderr.bin"].record,"Version stderr pin");
req(!raw["compiler-after-native.json"]&&!raw["critical-ancestry3-acceptance.json"],"No invented after-compiler or acceptance");
req(attempt.status==="FAILED_NO_FULL_ANCESTRY3_ACCEPTANCE"&&attempt.last_started_stage==="01-compile"&&attempt.completed_stage_records.length===1,"Attempt stopped after first compile");
const completed=attempt.completed_stage_records[0];req(completed.name==="01-compile"&&completed.status==="FAILED"&&completed.kind==="compile"&&completed.module===first.module,"Exact single failed stage index");eq(pin(completed.record),raw["stage-results/01-compile.json"].record,"Attempt authenticates failed original stage");
eq(attempt.accepted_fresh_modules,{},"No accepted module");eq(attempt.present_fresh_objects,{},"No present fresh object reported");eq(attempt.raw_export_errors,[],"Native raw export errors empty");
eq(attempt.prior_native_costs,{attempts:0,cpu_seconds:0,wall_seconds:0},"Genuine original prior0");eq(attempt.native_group_caps,{cpu_seconds:1200,wall_seconds:1200},"Unchanged cumulative1200 caps");
for(const k of ["provider_requests_by_component","retained_prefix_native_runs"])req(attempt[k]===0,"Original attempt zero "+k);
req(attempt.canonical_ledger_written===false&&attempt.partial_object_presence_is_not_acceptance===true,"No partial-object proof credit");
function lex(member,path,wanted){const q=analysis[member].number_tokens.filter(t=>JSON.stringify(t.path)===JSON.stringify(path));req(q.length===1&&q[0].source===wanted,"Exact original numeric lexeme "+member+"/"+path.join("."));return q[0].source;}
const costs={current_wall_seconds:lex("attempt-result.json",["native_costs","current_wall_seconds"],"153.95206555099998"),current_measured_child_cpu_seconds:lex("attempt-result.json",["native_costs","current_measured_child_cpu_seconds"],"140.23218999999997"),failed_process_elapsed_seconds:lex("stages/01-compile/process-result.json",["elapsed_seconds"],"140.311872021"),process_aggregate_wall_seconds:lex("stages/01-compile/process-result.json",["aggregate_wall_seconds"],"153.940695522")};
const ceilDecimal=s=>{req(/^\d+\.\d+$/.test(s),"Nonnegative exact decimal for conservative ceiling");const p=s.split(".");return Number(p[0])+(/[1-9]/.test(p[1])?1:0);};
const debit={wall_seconds:ceilDecimal(costs.current_wall_seconds),cpu_seconds:ceilDecimal(costs.current_measured_child_cpu_seconds)};eq(debit,{wall_seconds:154,cpu_seconds:141},"Derived conservative observed-cost ceilings");
req(n.final_cpu_measurement===null&&n.full_component_admission===false&&n.original_acceptance_present===false,"Root diagnostic final CPU placeholder stays NULL, no batch acceptance");
eq(n.attempted_native_stages,["01-compile"],"No replay/audit or later source started");eq(n.compiler_observations,["before-native"],"Only before-compiler observation");eq(n.present_fresh_objects,{},"Native diagnostic no object");eq(n.diagnostic_accepted_fresh_modules,{},"Native diagnostic no accepted prefix");
const markerLines=lines.filter(x=>x.startsWith("ANCESTRY3_RUNTIME_COMPANION_CUSTODY "));req(markerLines.length===1,"Exactly one original custody marker");
const markerText=markerLines[0].slice("ANCESTRY3_RUNTIME_COMPANION_CUSTODY ".length);req(markerText===o.custody_marker.raw,"Whole original custody marker bytes");U.assertIdentity(U.rawIdentity(U.utf8Encode(markerText)),pin(o.custody_marker.record),"Custody marker");checks.push("Custody marker whole identity");
const custody=U.parseLosslessJSON(markerText).value;eq(custody,o.custody_marker.value,"Original custody record parsed exactly");
req(custody.status==="COMPLETE_OUTPUT_INVENTORY"&&custody.files===106&&custody.unverified_files===0&&custody.custody_errors===0&&custody.whole_current_companion_verified===true&&custody.exact_runtime_archive_verified===true&&custody.native_acceptance===false,"Reported complete106 payload custody, zero proof credit");
eq(custody.fallback_upload_paths,[],"No fallback path omission");eq(custody.request_counts,{current_job_metadata_requests:1,parent_archive_endpoint_requests:1,parent_storage_transfers:1},"Original host request counters1/1/1");
req(o.complete_custody===true&&o.native_raw_count===13&&o.complete_native67===false&&o.separate_binding_copy_count===2&&o.complete_binding_copy_export===true&&o.native_verifier_ready===true,"Diagnostic bridge readiness does not imply full67 success");
req(o.current_output_archive_body_requests===0&&o.current_output_archive_bodies_held===false,"Current output archive remains unrequested/unheld");
req(arts.total_count===1&&arts.artifacts.length===1,"Exactly one uploaded current primary");
const art=arts.artifacts[0],want={id:17982840804,name:"critical-ancestry3-runtime-52125243745-1",bytes:1221232920,sha256:"73d5793430abad5f0c33aefce4548fd73d3fe76e07403bcef63ece7c06009202"};
eq(o.current_primary_artifact,want,"Exact output metadata identity");req(art.id===want.id&&art.name===want.name&&art.size_in_bytes===want.bytes&&art.digest==="sha256:"+want.sha256&&art.expired===false&&art.workflow_run.id===e.run_id&&art.workflow_run.head_sha===e.source_commit,"Exact genuine artifact metadata joins failed run");
req(log.includes("17982840804")&&log.includes(want.sha256),"Original upload LOG confirms artifact and digest");
eq(pin(custody.binding_record),{bytes:31784,computed_git_blob:"ae0a55699eef3b18476b2b25ecba56866a8b17e7",sha256:"edd0eecdc5edf039287e9a2b846fc1ddc12ea944e1db9d83f165e77eda93b9f9"},"Exact reported current inventory binding");eq(pin(o.current_complete_binding_record),pin(custody.binding_record),"Same reported binding in Root outer result");
req(o.artifact_only_records.includes("artifact-bindings.json")&&o.artifact_only_records.includes("receipts/host-result.json"),"Inventory/host-result bodies remain artifact-only");
const rr=report(A.root_failure_review,"Root failure diagnostic");
req(rr.status==="ROOT_REVIEWED_NATIVE_OOM_NO_NEW_ADMISSION_INDEPENDENT_PENDING"&&rr.failed_module===first.module&&rr.failed_stage==="01-compile"&&rr.accepted_before===306&&rr.accepted_after===306,"Root diagnostic exact failure/counter qualification");
eq(rr.failed_attempt_cost_lexemes,{wall:costs.current_wall_seconds,measured_child_cpu:costs.current_measured_child_cpu_seconds},"Root exact cost lexemes agree");
req(rr.current_output_archive_requests===0&&rr.current_output_archive_held===false&&rr.independent_actual_review===null,"Root pending independent boundary and unheld archive truthful");
for(const[k,r]of Object.entries(rr.native_originals))eq(pin(r),raw[k].record,"Root raw inventory exact "+k);
eq(I.review_invocations,{generic_decoder:0,separate_decoder:0,outer_actual_verifier:0,native_actual_verifier:0,old_source_gates:0,native_processes:0,original_log_requests:0,archive_requests:0,ref_mutations:0},"No inherited checker, execution or acquisition repeated");
return {schema:"p196-actual378-independent-failure-checks-v1",status:"PASS_GENUINE_FIRST_COMPILE_OOM_NO_ADMISSION",check_count:checks.length,checks,execution:e,original_log:pin(A.log.record),original_native_files:13,separate_originals:2,raw_original_records:Object.fromEntries(Object.entries(raw).map(([k,r])=>[k,r.record])),separate_original_records:Object.fromEntries(Object.entries(separate).map(([k,r])=>[k,r.record])),failure:{module:first.module,source:pin(first.source),stage:"01-compile",returncode:1,timed_out:false,stderr:raw["stages/01-compile/stderr.bin"].record,stderr_text:raw["stages/01-compile/stderr.bin"].body,stdout:raw["stages/01-compile/stdout.bin"].record,stage_process:null,stage_context_after:null,stage_observed_axioms:null,precise_Lean_proof_line:null,peak_resident_memory:null},original_cost_lexemes:costs,derived_conservative_retry_prior:{attempts:1,...debit,basis:"Ceilings of the explicit original attempt wall/child-CPU decimal lexemes; not additional measured values"},same_group_caps:{wall_seconds:1200,cpu_seconds:1200},remaining_after_conservative_debit:{wall_seconds:1200-debit.wall_seconds,cpu_seconds:1200-debit.cpu_seconds},accepted_modules:0,accepted_endpoints:0,fresh_objects_reported:0,complete_batch_admission:false,accepted_counter_before:306,accepted_counter_after:306,reported_custody:{status:custody.status,payload_files:106,binding:pin(custody.binding_record),whole_companion_verified:true,exact_runtime_verified:true},current_primary:want,current_primary_requests:0,current_primary_body_held:false,current_binding_body_held:false,original_host_result_body_held:false,review_invocations:I.review_invocations,authorship_disclosure:"CurrentGaps authored the original native producer and outer source, but not the genuine run, Root diagnostic results or ZeroGap's forthcoming proof repair. This check independently joins immutable original bytes and preserves failed-only scope.",qualification:"Compiler stderr establishes an out-of-memory panic, not a specific proof-line cause or a measured peak-memory value. Complete transport/custody reporting does not grant mathematical acceptance. Whole output archive and inventory binding must still be authenticated during the sole future Root-owned intake."};
}

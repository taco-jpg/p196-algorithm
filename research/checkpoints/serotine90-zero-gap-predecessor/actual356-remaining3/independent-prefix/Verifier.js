function verifyActual356CompletedPrefix(I,U) {
"use strict";
const checks=[],req=(v,m)=>{if(!v)throw Error(m);checks.push(m);};
const own=(o,k)=>Object.prototype.hasOwnProperty.call(o,k);
const norm=r=>({bytes:r.bytes??r.size,sha256:r.sha256,computed_git_blob:r.computed_git_blob??r.git_blob});
const id=body=>U.rawIdentity(U.utf8Encode(body,33554432));
const equal=(a,b)=>U.equalLosslessValues(a,b);
const same=(a,b,label)=>req(equal(a,b),label);
const keys=(o,ks,label)=>same(Object.keys(o).sort(),[...ks].sort(),label);
function pin(a,b,label){U.assertIdentity(norm(a),norm(b),label);}
function auth(item,label){req(item&&typeof item.body==="string",label+" complete original body");pin(id(item.body),item.record,label);checks.push(label+" exact byte identity");return item.body;}
function lex(x){if(typeof x==="number"){if(!Number.isSafeInteger(x)||Object.is(x,-0))throw Error("Rounded numeric input");return String(x);}if(!x||typeof x[U.NUMBER_TAG]!=="string"||typeof x.source!=="string")throw Error("Missing lossless number");return x.source;}
function ratio(x){const t=lex(x),m=/^(-?)(\d+)(?:\.(\d+))?(?:[eE]([+-]?\d+))?$/.exec(t);if(!m||t.length>128)throw Error("Invalid bounded numeric token");const e=Number(m[4]||"0")-(m[3]||"").length;if(Math.abs(e)>128)throw Error("Numeric exponent bound");let n=BigInt(m[2]+(m[3]||""));if(m[1])n=-n;return e>=0?[n*10n**BigInt(e),1n]:[n,10n**BigInt(-e)];}
const cmp=(a,b)=>{const x=ratio(a),y=ratio(b),d=x[0]*y[1]-y[0]*x[1];return d<0n?-1:d>0n?1:0;};
const ceil=x=>{const[n,d]=ratio(x);if(n<0n)throw Error("Negative cost");return Number((n+d-1n)/d);};
function fingerprint(r,label){const expected=["bytes","ctime_ns","device","git_blob","inode","links","mode","mtime_ns","sha256","size"];if(!equal(Object.keys(r).sort(),expected))throw Error(label+" fingerprint schema");if(!Number.isSafeInteger(r.bytes)||r.bytes!==r.size||r.bytes<0||r.bytes>536870912||(r.mode&0o170000)!==0o100000)throw Error(label+" fingerprint size/type");for(const k of ["device","inode","mode","size","mtime_ns","ctime_ns","links"])if(!/^\d+$/.test(lex(r[k])))throw Error(label+" exact numeric "+k);return r;}
req(I.schema==="p196-actual356-completed-prefix-independent-input-v1","Genuine current356 prefix input");
const log=auth(I.original_log,"Whole original356 LOG"),decoded=JSON.parse(auth(I.native_decoder,"Saved native64 decoding"));
req(I.original_log.record.computed_git_blob==="eee1226bfc759f66d53dc39c33d88c355a6c1296"&&I.native_decoder.record.computed_git_blob==="97f8e4e74675a68f2b72736ebee5d884694d0b37","Exact saved original356 identities");
pin(decoded.original_log,I.original_log.record,"Decoder original LOG");
const scope=U.parseLosslessJSON(auth(I.fixed_scope,"Exact executed scope")).value,controller=auth(I.fixed_controller,"Exact executed native controller");
req(I.fixed_scope.record.computed_git_blob==="4ef858ad7e38f75c9e71d2b817b686a5e106c863"&&I.fixed_controller.record.computed_git_blob==="8a297eb8dfb2d31b494dde9c86924941198cf49c","Literal executed3 target controls");
req(decoded.status==="COMPLETE_HASH_JOINED_EXPORTED_MEMBERS"&&decoded.files.length===64&&decoded.file_count===64&&decoded.errors.length===0&&decoded.incomplete_transfers.length===0&&decoded.missing_members.length===0,"Complete authentic64 current native originals");
const transfers=new Map(),processSummaries=[],frames={BEGIN:0,CHUNK:0,COMPLETE:0};
for(const [li,line0]of log.split(/\r?\n/).entries()){
 const line=line0.replace(/^\uFEFF/,"").replace(/^\d{4}-\d{2}-\d{2}T\S+\s/,"");
 const sm=/^ORIGINAL18_PROCESS (\{.*\})$/.exec(line);
 if(sm)processSummaries.push({line:li+1,raw:sm[1],value:U.parseLosslessJSON(sm[1]).value});
 const m=/^ORIGINAL18_NATIVE_RAW_(BEGIN|CHUNK|COMPLETE) (\{.*\})$/.exec(line);if(!m)continue;
 const kind=m[1],v=JSON.parse(m[2]);frames[kind]++;
 if(kind==="BEGIN"){
  if(transfers.has(v.transfer)||v.schema!=="p196-original18-native-raw-export-file-v1"||v.raw_bytes_not_reserialized!==true||![16384,32768].includes(v.chunk_bytes)||v.chunks!==Math.ceil(v.record.bytes/v.chunk_bytes))throw Error("Raw BEGIN contract");
  transfers.set(v.transfer,{begin:v,line:li+1,chunks:new Map(),end:null});continue;
 }
 const t=transfers.get(v.transfer);if(!t||t.end!==null||v.member!==t.begin.member)throw Error("Raw frame order/member");
 if(kind==="CHUNK"){
  if(v.schema!=="p196-original18-native-raw-export-chunk-v1"||!Number.isSafeInteger(v.number)||v.number<0||v.number>=t.begin.chunks||t.chunks.has(v.number)||v.offset!==v.number*t.begin.chunk_bytes)throw Error("Raw CHUNK index");
  pin(v.file_record,t.begin.record,"Chunk whole-file identity");const bytes=U.decodeCanonicalBase64(v.base64);
  if(bytes.length!==Math.min(t.begin.chunk_bytes,t.begin.record.bytes-v.offset))throw Error("Raw chunk extent");
  pin(U.rawIdentity(bytes),v.chunk_record,"Raw chunk identity");t.chunks.set(v.number,bytes);continue;
 }
 if(!equal(v,t.begin)||t.chunks.size!==t.begin.chunks)throw Error("Raw COMPLETE or missing chunks");t.end=li+1;
}
same(frames,{BEGIN:64,CHUNK:87,COMPLETE:64},"Exact64 BEGIN/87 CHUNK/64 COMPLETE original frames");
req(transfers.size===64&&decoded.begin_records===64&&decoded.chunk_records===87&&decoded.complete_records===64,"Original frame counts equal complete decoder counts");
const files={},values={};let rawBytes=0,empty=0;
for(const f of decoded.files){
 req(!own(files,f.member),"Unique authentic raw member "+f.member);
 const t=transfers.get(f.transfer);if(!t||t.end===null||t.begin.member!==f.member||f.begin_line!==t.line||f.complete_line!==t.end)throw Error("Decoder/original line correspondence");
 const raw=new Uint8Array(t.begin.record.bytes);let at=0;
 for(let n=0;n<t.begin.chunks;n++){const b=t.chunks.get(n);if(!b)throw Error("Missing native chunk");raw.set(b,at);at+=b.length;}
 if(at!==raw.length)throw Error("Native assembled length");pin(U.rawIdentity(raw),f.record,f.member);pin(f.record,t.begin.record,"Original frame whole "+f.member);
 if(U.encodeCanonicalBase64(raw)!==f.base64)throw Error("Decoder canonical base64 body differs");
 const body=U.utf8Decode(raw);if(!U.equalBytes(U.utf8Encode(body),raw))throw Error("Original UTF8 round trip");
 files[f.member]={body,record:f.record};rawBytes+=raw.length;if(raw.length===0)empty++;
 if(f.member.endsWith(".json"))values[f.member]=U.parseLosslessJSON(body).value;
}
req(rawBytes===1400938&&decoded.raw_bytes===rawBytes&&empty===10&&decoded.empty_members.length===10,"All original raw bytes and empty files accounted for");
const expected=[];
for(let n=1;n<=9;n++){const name=String(n).padStart(2,"0")+"-"+["compile","replay","audit"][(n-1)%3];expected.push("stage-inputs/"+name+".json","stage-results/"+name+".json");for(const leaf of ["started.json","process-result.json","stdout.bin","stderr.bin"])expected.push("stages/"+name+"/"+leaf);}
for(const leaf of ["started.json","process-result.json","stdout.bin","stderr.bin"])expected.push("stages/compiler-before-native/"+leaf);
expected.push("compiler-before-native.json","compact25-validation.json","accepted28-validation.json","accepted29-prefix340-validation.json","accepted31-prefix352-validation.json","attempt-result.json");
keys(files,expected,"Exact actual64 prefix/failure member set");
req(!own(files,"compiler-after-native.json")&&!own(files,"original18-remaining3-acceptance.json"),"Absent after-native observation and whole3 acceptance are not synthesized");
const targets=scope.targets;
same(targets.map(r=>r.full_statements.map(x=>x.explicit_arguments)),[[0,6,18],[18],[18]],"Executed full interface0+6+18/18/18 scope");
req(I.target_files.length===3,"All three literal source/audit pairs retained");
for(let n=0;n<3;n++){
 const row=targets[n],pair=I.target_files[n];req(pair.module===row.module,"Exact target source selection"+n);
 for(const kind of ["source","audit"]){const body=auth(pair[kind],"Literal "+kind+" "+row.module);pin(pair[kind].record,row[kind],"Scoped source/audit identity");}
 for(const f of row.full_statements){
  req(pair.source.body.includes(f.public_header),"Literal full public header "+f.endpoint);
  req(pair.audit.body.includes(f.full_header)&&pair.audit.body.includes(f.full_call),"Complete imported caller "+f.endpoint);
  req(f.argument_names.length===f.explicit_arguments&&f.argument_types.length===f.explicit_arguments,"Complete explicit argument list "+f.endpoint);
 }
}
const hostInput=JSON.parse(auth(I.root_current_host_input,"Root actual host input")),hostResult=JSON.parse(auth(I.root_current_host_result,"Root actual host result"));
const nativeInput=JSON.parse(auth(I.root_current_native_input,"Root actual native input")),nativeResult=JSON.parse(auth(I.root_current_native_result,"Root actual native result"));
same(hostInput.execution,I.execution,"Independent expected execution equals actual host input");
pin(hostInput.original_log.record,I.original_log.record,"Host whole LOG");req(hostInput.original_log.body===log,"Host input preserves whole original LOG bytes");
pin(hostInput.native_decoder.record,I.native_decoder.record,"Host native64 decoding");req(hostInput.native_decoder.body===I.native_decoder.body,"Host input preserves exact native64 decoding");
req(hostResult.status==="PASS_GENUINE_CURRENT_REMAINING3_HOST_OUTPUT_BOUNDARY_NATIVE_ADMISSION_PENDING"&&hostResult.native_admission===false,"Current host boundary passes without mathematics admission");
req(nativeResult.status==="OBSERVED_PARTIAL_OR_FAILED_NO_NEW_ADMISSION"&&nativeResult.full_component_admission===false,"Whole3 current native verifier remains partial failure, without admission");
const jobs=JSON.parse(auth(hostInput.terminal_jobs,"Original terminal jobs")).jobs;
req(jobs.length===1&&jobs[0].id===I.execution.job_id&&jobs[0].run_id===I.execution.run_id&&jobs[0].head_sha===I.execution.source_commit&&jobs[0].run_attempt===1&&jobs[0].status==="completed"&&jobs[0].conclusion==="failure","Genuine sole terminal356 failure and exact execution");
const bindings=JSON.parse(auth(hostInput.binding_decoder,"Two original host bindings"));
req(bindings.status==="BOTH_ORIGINAL_BINDINGS_COMPLETE"&&bindings.files.length===2&&bindings.incomplete.length===0&&bindings.native31_files_added===0,"Two actual current original bindings remain separate");
pin(bindings.original_log,I.original_log.record,"Separate bindings use same whole LOG");
const bv={};
for(const f of bindings.files){pin(id(f.body),f.record,"Original current binding bytes");bv[f.member]=U.parseLosslessJSON(f.body).value;}
const rootBinding=bv["receipts/current-component-binding.json"],effective=bv["receipts/materialized-component-binding.json"];
req(rootBinding&&effective,"Exact root/effective original binding member pair");
for(const b of [rootBinding,effective]){
 for(const k of ["source_commit","base_commit","run_id","job_id","attempt"])same(b[k],I.execution[k],"Actual original binding "+k);
 pin(b.controller_record,I.fixed_controller.record,"Bound native controller");pin(b.scope_record,I.fixed_scope.record,"Bound native scope");
}
same(bindings.reports[0].report.native_raw_members_added,0,"Genuine strict report counter");
req(bindings.reports[0].report.status==="ALL_TWO_ORIGINAL_BINDINGS_EXPORTED"&&bindings.reports[0].report.export_errors.length===0&&bindings.reports[0].report.missing_originals.length===0,"Both original bindings completely exported");
const e=nativeInput.external_expected;
for(const k of ["source_commit","base_commit","run_id","job_id","attempt"])same(e[k],I.execution[k],"Native actual expected "+k);
req(e.terminal_outcome==="FAILURE"&&I.execution.terminal_outcome==="FAILURE","No full-success fixture or classification");
const cwd=e.runner_temp+"/"+scope.work_directory+"/context",runtime=effective.runtime_root;
req(e.runner_temp==="/home/runner/work/_temp"&&runtime===e.runner_temp+"/"+scope.paths.runtime_directory,"Genuine owned execution/runtime roots");
const lean=runtime+"/"+scope.runtime.lean_relative_path,checker=runtime+"/"+scope.runtime.checker_relative_path,flags=["-j1","-DautoImplicit=false","-DElab.async=false","-DwarningAsError=true"];
const commandFor=(name,row,kind)=>kind==="compile"?[lean,...flags,"--root="+cwd,"-o",row.context_object,row.context_source]:kind==="replay"?[checker,"-v",row.module]:kind==="audit"?[lean,...flags,"--root="+cwd,row.context_audit]:[lean,"--version"];
let environment=null,affinity=null,lastAggregate=0;
function process(name,expectedCommand,passing){
 const pre="stages/"+name+"/",start=values[pre+"started.json"],p=values[pre+"process-result.json"];
 req(start.schema==="p196-original18-owned-stage-start-v1"&&start.status==="STARTED"&&p.schema==="p196-original18-owned-stage-result-v1","Original started/process schemas "+name);
 keys(start,["schema","status","name","command","cwd","environment","timeout_seconds","overall_remaining_seconds","cpu_remaining_seconds","cpu_affinity","virtual_memory_bytes","default_stack_unchanged","source_commit","raw_stdout","raw_stderr"],"Exact started fields "+name);
 keys(p,[...Object.keys(start),"returncode","timed_out","interrupted_signal","stream_limit_exceeded","raw_streams_complete","residual_group_after_leader_exit","cleanup_error","failure","warning_seen","stdout","stderr","elapsed_seconds","aggregate_wall_seconds"],"Exact original process fields "+name);
 for(const k of Object.keys(start))if(!["schema","status"].includes(k)&&!equal(start[k],p[k]))throw Error("Original started/process mismatch "+name+"/"+k);
 req(start.name===name&&start.source_commit===e.source_commit&&start.cwd===cwd&&start.raw_stdout==="stdout.bin"&&start.raw_stderr==="stderr.bin","Exact process identity/owned paths "+name);
 same(start.command,expectedCommand,"Exact strict native command "+name);
 const env=start.environment;
 req(env.LEAN_PATH===cwd&&env.LEAN_SYSROOT===runtime+"/runtime/toolchain"&&env.PATH===runtime+"/runtime/toolchain/bin:"+e.os_defpath&&env.LC_ALL==="C"&&env.LEAN_NUM_THREADS==="1"&&env.KERNEL_REPLAY_JOBS==="1"&&env.KERNEL_REPLAY_BATCH_SIZE==="1"&&env.TMPDIR===e.runner_temp,"Exact controlled process environment "+name);
 if(environment===null)environment=env;else same(env,environment,"Unchanged environment "+name);
 req(start.cpu_affinity.length===1&&Number.isSafeInteger(start.cpu_affinity[0])&&start.cpu_affinity[0]>=0&&start.virtual_memory_bytes===8589934592&&start.default_stack_unchanged===true,"One CPU and unchanged memory/stack controls "+name);
 if(affinity===null)affinity=start.cpu_affinity;else same(start.cpu_affinity,affinity,"Same CPU affinity "+name);
 req(cmp(start.overall_remaining_seconds,0)>0&&cmp(start.overall_remaining_seconds,538)<=0&&cmp(start.cpu_remaining_seconds,1)>=0&&cmp(start.cpu_remaining_seconds,595)<=0,"Remaining finite cumulative group budget "+name);
 const cap=name.startsWith("compiler-")?30:name.endsWith("-audit")?60:1800,min=cmp(start.overall_remaining_seconds,cap)<0?start.overall_remaining_seconds:cap;
 req(cmp(start.timeout_seconds,min)===0&&cmp(p.elapsed_seconds,0)>=0&&cmp(p.aggregate_wall_seconds,lastAggregate)>=0,"Exact per-process timeout and monotone aggregate "+name);lastAggregate=p.aggregate_wall_seconds;
 for(const [k,leaf]of [["stdout","stdout.bin"],["stderr","stderr.bin"]]){fingerprint(p[k],name+" "+k);pin(p[k],files[pre+leaf].record,"Exact original process raw stream "+name+"/"+k);}
 req(p.timed_out===false&&p.interrupted_signal===null&&p.stream_limit_exceeded===false&&p.raw_streams_complete===true&&p.residual_group_after_leader_exit===false&&p.cleanup_error===null&&p.failure===null&&p.warning_seen===false,"No timeout/warning/residual/cleanup/stream failure "+name);
 req(p.status===(passing?"PASS":"FAILED")&&p.returncode===(passing?0:1),"Actual process outcome "+name);
 if(passing)req(!/\bwarning\s*:|declaration uses ['"]sorry|sorryAx/.test(files[pre+"stdout.bin"].body+"\n"+files[pre+"stderr.bin"].body),"No warning or sorry in successful output "+name);
 const summary=processSummaries.filter(s=>s.value.name===name);req(summary.length===1,"Unique original process console summary "+name);
 for(const k of ["name","status","returncode","stdout","stderr"])same(summary[0].value[k],p[k],"Original console/process lossless "+name+"/"+k);
 return p;
}
function axiomMap(name,row,kind){
 const text=files["stages/"+name+"/stdout.bin"].body+"\n"+files["stages/"+name+"/stderr.bin"].body,found=[];
 for(const m of text.matchAll(/'([^']+)' depends on axioms:\s*\[([^\]]*)\]/g))found.push({offset:m.index,endpoint:m[1],axioms:m[2].split(",").map(s=>s.trim()).filter(Boolean)});
 for(const m of text.matchAll(/'([^']+)' does not depend on any axioms/g))found.push({offset:m.index,endpoint:m[1],axioms:[]});
 found.sort((a,b)=>a.offset-b.offset);const want=kind==="compile"?row.source_axiom_endpoints:row.endpoints;
 req(found.length===want.length&&new Set(found.map(f=>f.endpoint)).size===found.length,"All unique axiom observations "+name);
 same(found.map(f=>f.endpoint).sort(),[...want].sort(),"Exact complete endpoint axiom set "+name);
 const out={};for(const f of found){req(new Set(f.axioms).size===f.axioms.length&&f.axioms.every(a=>scope.allowed_axioms.includes(a)),"Only permitted standard axioms "+name+"/"+f.endpoint);out[f.endpoint]=f.axioms.sort();}return out;
}
const beforeCompiler=values["compiler-before-native.json"],cp=process("compiler-before-native",[lean,"--version"],true);
req(beforeCompiler.schema==="p196-original18-exact-compiler-observation-v1"&&beforeCompiler.phase==="before-native"&&beforeCompiler.status==="EXACT_VERSION_PASSED"&&beforeCompiler.stderr_used_for_version===false,"Genuine before-native exact R95 observation");
same(beforeCompiler.process,cp,"Embedded compiler process equals original");
same(beforeCompiler.command,[lean,"--version"],"Exact version command");
req(beforeCompiler.version===scope.runtime.expected_version&&files["stages/compiler-before-native/stdout.bin"].body.trim()===scope.runtime.expected_version&&files["stages/compiler-before-native/stderr.bin"].body==="","Strict original compiler version streams");
fingerprint(beforeCompiler.lean_identity,"Exact original compiler");req(beforeCompiler.lean_identity.sha256===scope.runtime.lean_sha256,"Exact retained R95 compiler bytes");
const base=values["compact25-validation.json"],merged=values["accepted28-validation.json"],prefix340=values["accepted29-prefix340-validation.json"],parent=values["accepted31-prefix352-validation.json"];
req(base.status==="EXACT25_PARENT_OBJECTS_AND_FULL60_CONTEXT_RESTORED"&&merged.status==="EXACT28_ACCEPTED_OBJECTS_AND71_CONTEXT_FILES_RESTORED"&&prefix340.status==="EXACT29_ACCEPTED_OBJECTS_AND74_CONTEXT_FILES_RESTORED"&&parent.status==="EXACT31_ACCEPTED_OBJECTS_AND80_CONTEXT_FILES_RESTORED","Four genuine accepted restoration receipts");
function epoch(epoch,want,label){keys(epoch,Object.keys(want),label+" complete membership");for(const [path,r]of Object.entries(epoch)){fingerprint(r,label+"/"+path);pin(r,want[path],label+"/"+path);}checks.push(label+" all exact byte identities");}
function objectMap(epoch,objects,label){const names=Object.keys(epoch).filter(p=>p.endsWith(".olean")).map(p=>p.slice(0,-6).replace(/\//g,"."));keys(objects,names,label+" complete object set");for(const m of names)if(!equal(objects[m],epoch[m.replace(/\./g,"/")+".olean"]))throw Error(label+" object fingerprint");}
epoch(base.parent_context_epoch,scope.parent_context,"Current restored25/60");
epoch(merged.merged_context,scope.merged_parent_context,"Current restored28/71");
epoch(prefix340.current_context_epoch,scope.accepted340.restored_context,"Current restored29/74");
epoch(parent.current_context_epoch,scope.accepted352.restored_context,"Current restored31/80");
objectMap(base.parent_context_epoch,base.parent_object_epoch,"Base25");objectMap(merged.merged_context,merged.merged_objects,"Merged28");objectMap(prefix340.current_context_epoch,prefix340.current_object_epoch,"Accepted29");objectMap(parent.current_context_epoch,parent.current_object_epoch,"Accepted31");
req(Object.keys(base.parent_context_epoch).length===60&&Object.keys(merged.merged_context).length===71&&Object.keys(prefix340.current_context_epoch).length===74&&Object.keys(parent.current_context_epoch).length===80,"Exact restored context counts");
same(merged.base_parent_context,base.parent_context_epoch,"Base25 epoch reused in accepted supplier merge");
for(const [path,r]of Object.entries(base.parent_context_epoch))if(!equal(r,parent.current_context_epoch[path]))throw Error("Current base25 changed across restoration");
for(const [path,r]of Object.entries(merged.merged_context))if(!equal(r,parent.current_context_epoch[path]))throw Error("Current accepted28 changed across restoration");
for(const [path,r]of Object.entries(prefix340.current_context_epoch))if(!equal(r,parent.current_context_epoch[path]))throw Error("Current accepted29 changed across restoration");
checks.push("All restored accepted dependencies preserve the current stat epoch");
req(base.accepted_object_recompilations===0&&base.accepted_object_replays===0&&base.canonical_ledger_written===false&&merged.accepted_source_compiles===0&&merged.accepted_object_replays===0&&merged.accepted_audit_reruns===0&&merged.canonical_entries_added===0,"No accepted base/supplier native repetition or ledger credit");
for(const r of [prefix340,parent])req(r.accepted_prefix_compiles===0&&r.accepted_prefix_replays===0&&r.accepted_prefix_audits===0&&r.canonical_ledger_entries_added===0&&r.historical_epoch_relabelled===false&&r.provider_requests===0&&r.new_mathematical_credit===0,"Retained prefix restoration only "+r.status);
same(parent.authority,scope.accepted352.authority,"Exact final original352 scoped authority");
same(parent.original_execution,scope.accepted352.execution,"Original352 execution remains historical");
same(parent.current_carrier,effective.accepted352_objects,"Restoration binds current accepted352 supplier delivery");
same(prefix340.current_carrier,effective.accepted340_object,"Restoration binds current accepted340 supplier delivery");
req(parent.failed_stage07_object_installed===false&&parent.original_full86_preserved_as_raw===true,"Old failed PrefixAge object excluded while full prior raw preserved");
pin(base.whole_genuine_ledger,scope.parent_contract.genuine_current295_ledger,"Whole genuine old ledger preserved");
const attempt=values["attempt-result.json"];
for(const k of ["source_commit","base_commit","run_id","job_id","attempt"])same(attempt[k],I.execution[k],"Actual356 attempt execution "+k);
req(attempt.schema==="p196-original18-remaining3-after352-attempt-v1"&&attempt.status==="FAILED_NO_FULL_THREE_MODULE_ACCEPTANCE"&&attempt.last_started_stage==="09-audit"&&attempt.failure!==null,"Genuine whole3 failure at audit09");
req(attempt.canonical_ledger_written===false&&attempt.provider_requests_by_component===0&&attempt.retained_prefix_native_runs===0&&attempt.raw_export_errors.length===0,"No ledger or accepted prefix work and no raw export errors");
req(attempt.completed_stage_records.length===9,"All nine actual attempted stage records retained");
let previous=null;const stages={},processes={},parsedAxioms={};
const initialExpected={...scope.accepted352.restored_context};
for(const row of targets){initialExpected[row.context_source]=row.source;initialExpected[row.context_audit]=row.audit;}
for(let n=1;n<=9;n++){
 const kind=["compile","replay","audit"][(n-1)%3],name=String(n).padStart(2,"0")+"-"+kind,row=targets[Math.floor((n-1)/3)];
 const r=values["stage-results/"+name+".json"],si=values["stage-inputs/"+name+".json"],p=process(name,commandFor(name,row,kind),n<9);
 stages[name]=r;processes[name]=p;
 req(r.schema==="p196-original18-native-stage-v1"&&r.module===row.module&&r.kind===kind&&r.classification==="NEW_SOURCE"&&r.status===(n<9?"PASS":"FAILED"),"Exact current stage target/kind/outcome "+name);
 req(r.canonical_replay_key===null&&r.ledger_written===false&&r.trace_synthesized===false&&r.mathematical_endpoint_credit===null,"No fabricated canonical stage credit "+name);
 same(r.command,p.command,"Stage/process complete command "+name);
 req(si.module===row.module&&si.classification==="NEW_SOURCE"&&si.full_interface_count===(kind==="audit"?row.endpoints.length:null)&&si.new_mathematical_credit===null,"Input source/full audit scope "+name);
 same(si.context_before,r.context_before,"Whole input/before context "+name);
 same(si.direct_dependency_objects,r.direct_dependency_objects,"Input/direct dependency original "+name);
 keys(r.direct_dependency_objects,row.imports,"All direct imported objects "+name);
 for(const dep of row.imports)same(r.direct_dependency_objects[dep],r.context_before[dep.replace(/\./g,"/")+".olean"],"Same direct dependency fingerprint "+name+"/"+dep);
 same(si.source,r.context_before[row.context_source],"Exact input source epoch "+name);
 pin(si.source,row.source,"Selected exact source "+name);pin(r.context_before[row.context_audit],row.audit,"Selected full audit "+name);
 for(const [path,rec]of Object.entries(r.context_before))fingerprint(rec,name+" before "+path);
 if(previous!==null)same(r.context_before,previous,"Serial complete stage epoch "+name);else epoch(r.context_before,initialExpected,"Initial31/86");
 if(n===1){for(const [path,rec]of Object.entries(parent.current_context_epoch))if(!equal(rec,r.context_before[path]))throw Error("Restored31 modified before native");checks.push("All31 restored objects and80 context files are unchanged before current compile");}
 const sr=attempt.completed_stage_records[n-1];
 req(sr.name===name&&sr.module===row.module&&sr.kind===kind&&sr.status===r.status&&sr.classification==="NEW_SOURCE","Attempt refers to exact stage "+name);pin(sr.record,files["stage-results/"+name+".json"].record,"Original attempt stage identity");
 if(n<9){
  req(r.context_after!==null&&r.process!==null&&r.error===null,"Complete successful stage evidence "+name);
  same(r.process,p,"Embedded process equals separate genuine process "+name);
  for(const [path,rec]of Object.entries(r.context_after))fingerprint(rec,name+" after "+path);
  if(kind==="compile"){
   keys(r.context_after,[...Object.keys(r.context_before),row.context_object],"Compile adds exactly one object "+name);
   req(!own(r.context_before,row.context_object),"Fresh object was absent before compile "+name);
   for(const [path,rec]of Object.entries(r.context_before))if(!equal(rec,r.context_after[path]))throw Error("Compile rewrote protected context "+name+"/"+path);
   pin(r.context_after[row.context_object],I.expected_objects[row.module],"Exact produced object "+row.module);
   checks.push("Every pre-existing context fingerprint preserved "+name);
  }else same(r.context_after,r.context_before,"Replay/audit exact whole same-object epoch "+name);
  if(kind==="replay"){req(r.observed_axioms===null,"Replay does not fabricate axiom maps "+name);req(files["stages/"+name+"/stdout.bin"].body==="replaying "+row.module+"\n"&&files["stages/"+name+"/stderr.bin"].body==="","Exact replay acknowledgement "+name);}
  else{const map=axiomMap(name,row,kind);same(r.observed_axioms,map,"Original raw/record axiom map "+name);parsedAxioms[name]=map;}
  previous=r.context_after;
 }else{
  req(r.context_after===null&&r.process===null&&r.observed_axioms===null&&r.error!==null,"Failed audit has genuine NULL after/process/axioms; no invented post-state");
 }
}
const completed={};
for(let n=0;n<2;n++){
 const row=targets[n],ns=[1,2,3].map((j)=>String(n*3+j).padStart(2,"0")+"-"+["compile","replay","audit"][j-1]),a=attempt.accepted_fresh_modules[row.module];
 req(a&&a.status==="STANDALONE_EXACT_SOURCE_SAME_OBJECT_FULL_INTERFACE_ACCEPTED"&&a.canonical_replay_key===null&&a.ledger_written===false&&a.trace===null,"Explicit completed standalone module "+row.module);
 same(a.full_statements,row.full_statements,"Every original full statement retained "+row.module);same(a.endpoints,row.endpoints,"Complete accepted endpoint set "+row.module);pin(a.source,row.source,"Accepted exact source");
 same(parsedAxioms[ns[0]],parsedAxioms[ns[2]],"Compile/full audit same permitted axiom sets "+row.module);
 same(a.observed_axioms,parsedAxioms[ns[2]],"Accepted module exact axiom observations "+row.module);
 for(const name of ns)same(a.object,stages[name].context_after[row.context_object],"Identical accepted object through triple "+name);
 same(a.object,attempt.present_fresh_objects[row.module],"Same accepted object observed at failed attempt close "+row.module);
 completed[row.module]={source:row.source,audit:row.audit,object:norm(a.object),endpoints:row.endpoints,full_statements:row.full_statements,observed_axioms:a.observed_axioms,native_stages:ns,canonical_replay_key:null,ledger_written:false,trace:null};
}
keys(attempt.accepted_fresh_modules,targets.slice(0,2).map(r=>r.module),"Exactly two completed modules accepted by producer; Oldest excluded");
req(Object.values(completed).reduce((n,x)=>n+x.endpoints.length,0)===4&&Object.values(completed).flatMap(x=>x.full_statements).reduce((n,x)=>n+x.explicit_arguments,0)===42,"Two modules/four complete endpoints/42 explicit arguments");
const full88=stages["06-audit"].context_after,pending=targets[2],accepted86={...full88};
req(Object.keys(full88).length===88&&Object.keys(full88).filter(p=>p.endsWith(".olean")).length===33&&!own(full88,pending.context_object),"Genuine completed-prefix context33/88 excludes provisional Oldest object");
for(const path of [pending.context_source,pending.context_audit]){req(own(accepted86,path),"Only pending Oldest text omitted "+path);delete accepted86[path];}
req(Object.keys(accepted86).length===86&&Object.keys(accepted86).filter(p=>p.endsWith(".olean")).length===33,"Derived accepted-only context33/86");
const provisional=stages["07-compile"].context_after[pending.context_object];
same(provisional,stages["08-replay"].context_before[pending.context_object],"Oldest compiled object equals replay input");
same(provisional,stages["08-replay"].context_after[pending.context_object],"Oldest replay output is exactly the compiled object");
same(provisional,stages["09-audit"].context_before[pending.context_object],"Oldest pre-failed-audit object remains identical");
same(provisional,attempt.present_fresh_objects[pending.module],"Oldest object still present with exact fingerprint at attempt close");
pin(provisional,I.expected_objects[pending.module],"Provisional Oldest exact byte identity");
req(!own(attempt.accepted_fresh_modules,pending.module),"Oldest full18 remains unadmitted");
const failedStdout=files["stages/09-audit/stdout.bin"].body;
req(failedStdout.includes(":6:5: error: unknown namespace 'ZeroGapGrowingNineCorridorFirstDeparture'")&&failedStdout.includes(":7:5: error: unknown namespace 'ZeroGapGrowingNineMirrorTailForcesHighCut'"),"Genuine Oldest audit failure is the two unqualified namespace openings");
req(processes["09-audit"].timed_out===false&&processes["09-audit"].returncode===1,"Audit09 failure is not timeout or budget exhaustion");
const cost=attempt.retry_cumulative_costs;
req(cost.schema==="p196-original18-remaining3-original352-cumulative-cost-v1","Original current cumulative cost schema");
same(cost.conservative_prior_debit,{wall_seconds:662,cpu_seconds:605},"Actual356 uses exact prior cumulative debit once");
same(cost.unchanged_aggregate_caps,{wall_seconds:1800,cpu_seconds:1800},"Recorded original1800 caps retained");
same(scope.retry_budget.cumulative_native_group_caps,{wall_seconds:1200,cpu_seconds:1200},"Current cumulative1200 cap remains authoritative");
same({current_wall:lex(cost.current_attempt_wall_seconds),current_cpu:lex(cost.current_measured_child_cpu_seconds),charged_wall:lex(cost.cumulative_charged_wall_seconds),charged_cpu:lex(cost.cumulative_charged_cpu_seconds)},{current_wall:"337.46326997899996",current_cpu:"288.140388",charged_wall:"999.463269979",charged_cpu:"893.140388"},"Exact original measured and charged decimal lexemes preserved");
req(cost.prior_debit_is_measurement===false&&cost.prior_completed_child_cpu_is_measured===true&&cost.prior_completed_child_cpu_seconds==="402.38713199999995"&&cost.older329_completed_cpu_seconds===null,"Conservative prior versus measured CPU and older unknown CPU remain distinct");
same(cost.original_execution,scope.accepted352.execution,"Prior352 cost provenance");
const ceilAdded=(prior,value)=>{const[n,d]=ratio(value);return Number((BigInt(prior)*d+n+d-1n)/d);};
req(ceil(cost.cumulative_charged_wall_seconds)===1000&&ceil(cost.cumulative_charged_cpu_seconds)===894&&ceilAdded(662,cost.current_attempt_wall_seconds)===1000&&ceilAdded(605,cost.current_measured_child_cpu_seconds)===894,"Reported and exact rational prior-plus-current costs yield conservative1000/894");
req(cmp(cost.cumulative_charged_wall_seconds,1200)<0&&cmp(cost.cumulative_charged_cpu_seconds,1200)<0,"Failed audit stays within cumulative native group caps");
const savedIndex=JSON.parse(auth(I.raw_index,"Complete original64 publication index"));
req(I.raw_index.record.computed_git_blob==="2deeba330177d1ae0b1ec4f79e2801914eb6d099","Exact original64 index locator");
req(savedIndex.status==="COMPLETE_GENUINE64_EXPORTED_MEMBERS"&&savedIndex.count===64&&savedIndex.unique_blob_count===53&&savedIndex.raw_bytes===rawBytes,"Saved original64 index exact membership/counts");
pin(savedIndex.original_log,I.original_log.record,"Original index whole LOG");pin(savedIndex.decoder,I.native_decoder.record,"Original index native decoding");
for(const k of ["source_commit","run_id","job_id","attempt"])same(savedIndex[k],I.execution[k],"Original index actual execution "+k);
req(savedIndex.files.length===64&&new Set(savedIndex.files.map(f=>f.member)).size===64,"Original index64 bijective rows");
same(savedIndex.files.map(f=>f.member).sort(),Object.keys(files).sort(),"All original index members equal independently decoded originals");
for(const f of savedIndex.files){pin(f.record,files[f.member].record,"Published original identity "+f.member);req(f.path==="research/checkpoints/serotine90-zero-gap-predecessor/actual356-remaining3/native-originals/"+f.member&&f.record.readback==="EXACT","Exact saved original path/readback "+f.member);}
const rootPrefix=JSON.parse(auth(I.root_prefix_result,"Root independently completed scoped-prefix result"));
req(I.root_prefix_result.record.computed_git_blob==="e8d3d40b53339bfb39c493e8ade25a5a23bd66bf"&&rootPrefix.status==="PASS_ROOT_COMPLETED_PREFIX_PENDING_INDEPENDENT","Root scoped result is distinct prior evidence, not rerun");
for(const k of ["source_commit","base_commit","run_id","job_id","attempt"])same(rootPrefix.execution[k],I.execution[k],"Root scoped actual execution "+k);
same(rootPrefix.new_modules,Object.keys(completed),"Independently derived completed modules agree");
same(rootPrefix.full_endpoints,Object.values(completed).flatMap(x=>x.endpoints),"Independently derived four endpoint set agrees");
same(rootPrefix.full_statements,Object.values(completed).flatMap(x=>x.full_statements),"All original full public types/callers agree");
req(rootPrefix.explicit_arguments===42&&rootPrefix.native_stages===6,"Root scoped full42/six-stage count agreement");
same(rootPrefix.objects,Object.fromEntries(Object.entries(completed).map(([m,r])=>[m,r.object])),"All independently checked completed object identities agree");
same(rootPrefix.original_post_six_context,full88,"Whole genuine33/88 epoch agrees with separate Root review");
same(rootPrefix.accepted_context_projection,accepted86,"Derived accepted33/86 epoch agrees without rewriting originals");
same(rootPrefix.projection_omissions.map(r=>r.path),[pending.context_source,pending.context_audit],"Exactly two pending text omissions agree");
for(const r of rootPrefix.projection_omissions)same(r.record,full88[r.path],"Omitted pending text fingerprint remains literal");
same(rootPrefix.original_provisional_post_eight_context,stages["08-replay"].context_after,"Whole provisional34/89 epoch agrees");
pin(rootPrefix.provisional_object.record,provisional,"Root provisional object exact same bytes");
same(rootPrefix.prior_native_costs,cost,"All original cumulative-cost lexemes agree");
same(rootPrefix.next_conservative_debit,{wall_seconds:1000,cpu_seconds:894},"Independent conservative ceilings agree");
for(const [member,record]of Object.entries(rootPrefix.original_records))pin(record,files[member].record,"Root referenced genuine original "+member);
pin(rootPrefix.host_review,I.root_current_host_result.record,"Root scoped host-boundary reference");pin(rootPrefix.actual_verifier_result,I.root_current_native_result.record,"Root scoped whole3 partial-result reference");
req(rootPrefix.original_log_requests===1&&rootPrefix.original_log_status==="CLOSED"&&rootPrefix.current_output_archive_requests===0&&rootPrefix.canonical_ledger_entries_added===0,"Closed sole original LOG, no current binary acquisition or synthetic ledger");

req(Object.values(I.operations).every(v=>v===0),"No provider/original/native/ref or old-suite actions");
req(I.authorship.reviewer==="/root/zero_gap_review"&&I.authorship.disclosure.length>100,"Prior plumbing and output-verifier authorship disclosed");
const acceptedBytes=Object.fromEntries(Object.entries(accepted86).map(([path,r])=>[path,norm(r)]));
const originalRefs=Object.fromEntries(Object.entries(files).map(([path,f])=>[path,f.record]));
return {
 schema:"p196-actual356-independent-scoped-prefix-checks-v1",
 status:"PASS_SCOPED_TWO_MODULES_FOUR_ENDPOINTS42_WITH_OLDEST_PROVISIONAL_ONLY",
 check_count:checks.length,checks,execution:I.execution,
 source_scope:I.fixed_scope.record,source_controller:I.fixed_controller.record,
 original_log:I.original_log.record,native_decoder:I.native_decoder.record,original_index:I.raw_index.record,
 root_host_check:I.root_current_host_result.record,root_native_check:I.root_current_native_result.record,root_scoped_prefix_check:I.root_prefix_result.record,
 complete_originals:originalRefs,
 scope:{completed_modules:2,completed_endpoints:4,explicit_arguments:42,successful_prefix_native_stages:6,oldest_compile_replay_only_stages:2,failed_audit_stage:"09-audit"},
 completed_modules:completed,
 accepted_context:{classification:"DERIVED_ACCEPTED_ONLY_SUBSET_NOT_A_REWRITTEN_ORIGINAL",objects:33,files:86,
   original_full_context_files:88,original_stage06:files["stage-results/06-audit.json"].record,
   omitted_only:[pending.context_source,pending.context_audit],bytes:acceptedBytes,lossless_current_epoch:accepted86},
 oldest_provisional:{module:pending.module,source:pending.source,original_failed_audit:pending.audit,object:norm(provisional),
   compile:files["stage-results/07-compile.json"].record,replay:files["stage-results/08-replay.json"].record,
   failed_audit:files["stage-results/09-audit.json"].record,failed_process:files["stages/09-audit/process-result.json"].record,
   stdout:files["stages/09-audit/stdout.bin"].record,compile_and_kernel_replay_passed:true,full_endpoint_admitted:false,
   retry_eligibility:"Exact original object may be reused for a separately reviewed audit-only continuation after live byte authentication; no object acquisition or new execution is performed here.",
   after_failed_audit_context:null,canonical_replay_key:null,ledger_written:false},
 cumulative_costs:{original_lossless:cost,next_conservative_debit:{wall_seconds:1000,cpu_seconds:894},remaining_under1200:{wall_seconds:200,cpu_seconds:306},ceilings_are_not_measurements:true},
 qualification:{whole_job:"FAILURE",full_three_module_acceptance:false,after_native_compiler_observation:null,
   accepted_prefix_basis:"Six complete compile/replay/full-audit records and unchanged original context epochs, with genuine before-native strict compiler observation.",
   current_binary_bodies:"ARTIFACT_ONLY_NOT_ACQUIRED",no_failed_audit_poststate_invented:true,no_missing_raw_reconstructed:true},
 operations:I.operations,authorship:I.authorship,P196:"UNRESOLVED"
};
}

/* Genuine actual376 independent review. No native, provider, fixture, decoder, or historical gate invocation. */
function verifyActual376Independent(I,U){
const checks=[],ok=(v,m)=>{if(!v)throw Error("actual376: "+m);checks.push(m);},eq=(a,b,m)=>ok(U.equalLosslessValues(a,b),m),own=(o,k)=>Object.prototype.hasOwnProperty.call(o,k);
const pin=r=>{const g=r.computed_git_blob||r.git_blob;if(!Number.isSafeInteger(r.bytes)||r.bytes<0||!/^[0-9a-f]{40}$/.test(g)||!/^[0-9a-f]{64}$/.test(r.sha256)||(r.git_blob&&r.computed_git_blob&&r.git_blob!==r.computed_git_blob))throw Error("Invalid byte record");return{bytes:r.bytes,sha256:r.sha256,computed_git_blob:g};};
const id=(a,b,m)=>{U.assertIdentity(pin(a),pin(b),m);checks.push(m);};
const body=(w,m)=>{ok(typeof w.body==="string",m+" whole body");id(U.rawIdentity(U.utf8Encode(w.body,33554432)),w.record,m+" exact bytes");return w.body;};
const j=(w,m)=>JSON.parse(body(w,m)),o=(w,m)=>U.parseLosslessJSON(body(w,m)).value;
const keys=(v,k,m)=>eq(Object.keys(v).sort(),k.slice().sort(),m);
const lex=x=>{if(typeof x==="number"){if(!Number.isSafeInteger(x)||Object.is(x,-0))throw Error("Rounded number");return String(x);}if(!x||typeof x.source!=="string"||typeof x[U.NUMBER_TAG]!=="string")throw Error("Missing numeric lexeme");return x.source;};
const rat=x=>{const s=lex(x),m=/^(-?)(\d+)(?:\.(\d+))?(?:[eE]([+-]?\d+))?$/.exec(s);if(!m||s.length>128)throw Error("Invalid bounded number");const p=Number(m[4]||0)-(m[3]||"").length;if(Math.abs(p)>128)throw Error("Exponent bound");let n=BigInt(m[2]+(m[3]||""));if(m[1])n=-n;return p<0?[n,10n**BigInt(-p)]:[n*10n**BigInt(p),1n];};
const cmp=(a,b)=>{const x=rat(a),y=rat(b),z=x[0]*y[1]-y[0]*x[1];return z<0n?-1:z>0n?1:0;};
const bound=(x,l,h,m)=>ok(cmp(x,l)>=0&&cmp(x,h)<=0,m);
const fp=(r,m)=>{keys(r,["bytes","sha256","git_blob","device","inode","mode","size","mtime_ns","ctime_ns","links"],m+" fields");pin(r);ok(r.bytes===r.size&&r.bytes<=536870912&&r.links===1&&(r.mode&0o170000)===0o100000,m+" regular bounded file");for(const k of["device","inode","mode","size","mtime_ns","ctime_ns","links"])ok(/^\d+$/.test(lex(r[k])),m+" exact "+k);};
const E={source_commit:"b966b92ce697b154df10f020e3bef3b7d739b009",base_commit:"21bc79f10bd21aa147a27621f6d991bc1aa21132",run_id:52120507222,job_id:161164041588,attempt:1,terminal_outcome:"SUCCESS"};
eq(I.execution,E,"Literal current execution");ok(I.schema==="p196-actual376-independent-complete-input-v1","Review schema");
const D=j(I.decoder_input,"Saved decoder input"),N=j(I.native_decoder_result,"Saved49 result"),B=j(I.binding_decoder_result,"Saved2 binding result");
const log=body(D.original_log,"Genuine original LOG"),S=o(I.scope,"Fixed full93 scope"),T=o(I.binding_template,"Fixed native binding template");


for(const[k,g]of Object.entries({decoder_input:"1f2b3ba6c8c63b688d607f654bb748152bbb8532",native_decoder_result:"1d114f6b21a84e763765e37cb471d0e7e308a628",binding_decoder_result:"5e195e6f995537efa192b92c7e98165e11a238c4",scope:"7e1852c933a6c9db6e76d712cbcadd9e88443432",binding_template:"b7835502248a22725001c504a094659da27df04d",root_host_input:"dc1d5afa183b4bd96205b86100819e4347eb6335",root_host_result:"b54a522a4865b371ae363e9db8292ad8eaf53d25",root_native_input:"2dc18f60cde89c8b69e8c40d0a5939bdd45377c9",root_native_result:"93f8dfece23211f9c631df6672f0accdc11134dc"}))eq(pin(I[k].record).computed_git_blob,g,"Exact selected "+k);
id(D.original_log.record,{bytes:1193336,computed_git_blob:"1f45682067d3fee558c024df356856d5d5b3e588",sha256:"914ff495403282c4eb8886ff964ae500eee8c12032876e0797d64f15c8cce412"},"Whole current LOG");
eq(D.execution,E,"Decoder current execution");
ok(D.source_only_fixture===false&&D.generic_decoder==="f0b23dd08e96aaad9b3dd705396340ac211bfee1"&&D.binding_decoder==="99f6cc9474da1d3d281b824473691db15113f241","Genuine selected decoder provenance");
id(N.original_log,D.original_log.record,"Native LOG identity");id(B.original_log,D.original_log.record,"Binding LOG identity");
eq([N.status,N.file_count,N.files.length,N.raw_bytes],["COMPLETE_HASH_JOINED_EXPORTED_MEMBERS",49,49,753567],"Complete genuine49 originals");
for(const k of["errors","missing_members","incomplete_transfers"])eq(N[k],[],"Empty native decoder "+k);
eq([N.begin_records,N.chunk_records,N.complete_records],[49,52,49],"Observed49/52/49 frames");
ok(N.provider_requests===0&&N.archive_requests===0&&N.native_acceptance===false,"Decoder no acquisition or native admission");
const targets=S.targets,mods=targets.map(t=>t.module),allowed=["Classical.choice","Quot.sound","propext"];
eq(targets.map(t=>t.full_statements.map(s=>s.explicit_arguments)),[[24],[25,44]],"Full24 then25+44");
eq(S.native_group_caps,{wall_seconds:1200,cpu_seconds:1200},"Group1200 wall/CPU");
eq(S.prior_native_costs,{attempts:0,wall_seconds:0,cpu_seconds:0},"Zero prior native cost");
eq(S.allowed_axioms.slice().sort(),allowed,"Permitted axioms");
const stages=targets.flatMap((row,i)=>["compile","replay","audit"].map((kind,k)=>({name:String(3*i+k+1).padStart(2,"0")+"-"+kind,kind,row,index:3*i+k})));
const procNames=["compiler-before-native",...stages.map(s=>s.name),"compiler-after-native"];
const expected=["foundation-full93-parent-validation.json","foundation-full93-acceptance.json","attempt-result.json"];
for(const n of procNames){for(const t of["started.json","process-result.json","stdout.bin","stderr.bin"])expected.push("stages/"+n+"/"+t);if(n.startsWith("compiler-"))expected.push(n+".json");else expected.push("stage-inputs/"+n+".json","stage-results/"+n+".json");}
ok(new Set(N.files.map(f=>f.member)).size===49,"Unique49 native member names");
keys(Object.fromEntries(N.files.map(f=>[f.member,1])),expected,"Exact49 success set");
const raw={},V={},A={},R={};let total=0;
for(const f of N.files){const b=U.decodeCanonicalBase64(f.base64,16777216);id(U.rawIdentity(b),f.record,f.member+" complete original");eq(U.encodeCanonicalBase64(b),f.base64,f.member+" canonical base64");total+=b.length;raw[f.member]=U.utf8Decode(b,16777216);R[f.member]=pin(f.record);if(f.member.endsWith(".json")){A[f.member]=U.parseLosslessJSON(raw[f.member]);V[f.member]=A[f.member].value;}}
eq(total,N.raw_bytes,"All decoded bytes accounted");eq(N.empty_members.slice().sort(),Object.keys(raw).filter(n=>raw[n]==="").sort(),"Exact empty originals");
keys(I.selected_lean,targets.flatMap(t=>[t.context_source,t.context_audit]),"Four complete selected Lean bodies");
for(const row of targets){const src=body(I.selected_lean[row.context_source],row.module+" source"),aud=body(I.selected_lean[row.context_audit],row.module+" audit");id(I.selected_lean[row.context_source].record,row.source,"Source identity "+row.module);id(I.selected_lean[row.context_audit].record,row.audit,"Audit identity "+row.module);eq(row.imports,["P196.Foundations.LychrelDigitSums"],"Foundation-only "+row.module);ok(!S.parent_contract.modules.includes(row.module),"New target "+row.module);for(const f of row.full_statements){ok(src.includes(f.public_header),"Literal complete public header "+f.endpoint);ok(aud.includes(f.full_block)&&aud.includes(f.full_call),"Literal complete imported caller "+f.endpoint);eq(f.argument_names.length,f.explicit_arguments,"Explicit binder count "+f.endpoint);eq(f.audit_git_blob,row.audit.git_blob,"Complete audit pin "+f.endpoint);}}


const H=j(I.root_host_input,"Root host input"),HR=j(I.root_host_result,"Root host result"),NI=j(I.root_native_input,"Root native input"),NR=j(I.root_native_result,"Root native result"),XE=NI.external_expected;
eq(H.execution,E,"Host input execution");for(const k of Object.keys(E))eq(XE[k],E[k],"Native expected "+k);
eq(H.original_log.body,log,"Identical host LOG");id(H.original_log.record,D.original_log.record,"Host LOG pin");
ok(H.original_log_acquisition_requests===1&&H.current_output_archive_body_requests===0&&H.current_output_archive_bodies_held===false,"LOG1 and output payload0");
eq(NI.fixed_scope.body,I.scope.body,"Native scope body");eq(NI.fixed_binding_template.body,I.binding_template.body,"Native template body");
id(XE.decoder_record,I.native_decoder_result.record,"Native decoder pin");id(XE.original_job_log_record,D.original_log.record,"Native LOG pin");
eq(XE.host_actual_output_review,pin(I.root_host_result.record).computed_git_blob,"Native/host review join");
eq(HR.status,"PASS_GENUINE_FOUNDATION_FULL93_RECOVERY372_HOST_OUTPUT_BOUNDARY_NATIVE_ADMISSION_PENDING","Root host qualified PASS");eq(HR.check_count,470,"Root470 preserved without rerun");
eq(NR.status,"MATCHED_FOUNDATION_FULL93_COMPONENT_ORIGINALS_PENDING_ROOT_HOST_ADMISSION","Root native qualified PASS");eq(NR.check_count,15,"Root15 preserved without rerun");
ok(NR.full_component_originals_matched===true&&NR.full_host_or_archive_admission===false,"Root native-only qualification");
keys(NI.raw_files,expected,"Native input49");keys(NR.raw_records,expected,"Root result49");
for(const m of expected){id(XE.raw_file_records[m],R[m],"Native external pin "+m);id(NI.raw_files[m].record,R[m],"Native input pin "+m);id(NR.raw_records[m],R[m],"Root output pin "+m);eq(U.utf8Decode(U.decodeCanonicalBase64(NI.raw_files[m].base64,16777216),16777216),raw[m],"Identical Root raw body "+m);}


ok(B.status==="BOTH_ORIGINAL_BINDINGS_COMPLETE"&&B.files.length===2&&B.incomplete.length===0&&B.native_raw_members_added===0&&B.native_acceptance===false&&B.missing_bytes_synthesized===0,"Two complete binding originals");
eq(B.files.map(f=>f.member),["receipts/current-component-binding.json","receipts/materialized-component-binding.json"],"Separate binding member order");
eq(B.files.map(f=>f.transfer_id),[8900000000,8900000001],"Binding transfer IDs");
const roots=B.files.map(f=>o(f,"Binding "+f.member)),root=roots[0],effective=roots[1];
eq(root,o(XE.root_component_binding,"Native Root binding"),"Native Root binding equality");eq(effective,o(XE.effective_component_binding,"Native effective binding"),"Native effective binding equality");
keys(root,Object.keys(T),"Fixed binding field set");keys(effective,Object.keys(root),"Same effective fields");
for(const k of Object.keys(E).filter(k=>k!=="terminal_outcome")){eq(root[k],E[k],"Root binding "+k);eq(effective[k],E[k],"Effective "+k);}
for(const k of["workflow_name","job_name"])eq(root[k],XE[k],"Actual "+k);
eq(root.state,"ROOT_BOUND_AUTHENTICATED_COMPACT25_FOR_FOUNDATION_FULL93","Bound native state");eq(root.supplier_mode,"RESTORE_ACCEPTED25_BUILD_FOUNDATION_FULL93","Supplier mode");
eq(root.controller_record.git_blob,"a02502cb75274abeedab9f8bde82592fed8675a0","Literal native controller");id(root.scope_record,I.scope.record,"Native scope");
eq(root.parent,S.admitted_parent,"Historical admitted317");eq(root.compact_parent,XE.compact_parent_expected,"Exact compact authority");
for(const k of Object.keys(root)){if(["input_root","runtime_root","whole_current_carrier_custody"].includes(k))eq(root[k],null,"Original NULL "+k);else eq(effective[k],root[k],"Unchanged binding "+k);}
const tmp=H.runner_temp,cwd=tmp+"/p196-original18-standalone/context",runtime=effective.runtime_root;
eq(tmp,XE.runner_temp,"Actual runner temp");eq(effective.input_root,tmp+"/"+S.paths.input_directory,"Input materialization");eq(runtime,tmp+"/"+S.paths.runtime_directory,"Runtime materialization");eq(effective.whole_current_carrier_custody,root.whole_compact_carrier_custody,"Whole compact protection");
eq(root.root_input_review,pin(H.root_source_review.record).computed_git_blob,"Native source authority");
eq(B.reports.length,1,"One binding export report");const report=B.reports[0].report;
eq(report.status,"ALL_TWO_ORIGINAL_BINDINGS_EXPORTED","Complete binding report");eq(report.native_raw_members_added,0,"Genuine native_raw_members_added");
eq(report.missing_originals,[],"No missing bindings");eq(report.export_errors,[],"No export errors");eq(report.source_commit,E.source_commit,"Binding source");eq(String(report.run_id),String(E.run_id),"Binding run");eq(String(report.attempt),"1","Binding attempt");
for(const k of["provider_requests","native_processes","missing_originals_synthesized","original_bytes_rewritten"])eq(report[k],0,"Report zero "+k);
for(const f of B.files)id(report.files[f.member],f.record,"Report whole pin "+f.member);
eq(report.raw_original_bytes_read,7599,"Complete original binding bytes");


const lean=runtime+"/"+S.runtime.lean_relative_path,checker=runtime+"/"+S.runtime.checker_relative_path,flags=["-j1","-DautoImplicit=false","-DElab.async=false","-DwarningAsError=true"];
const commands={"compiler-before-native":[lean,"--version"],"compiler-after-native":[lean,"--version"]};
for(const s of stages)commands[s.name]=s.kind==="compile"?[lean,...flags,"--root="+cwd,"-o",s.row.context_object,s.row.context_source]:s.kind==="replay"?[checker,"-v",s.row.module]:[lean,...flags,"--root="+cwd,s.row.context_audit];
const P={};let env=null,affinity=null,priorAggregate=0,priorCPU=1200;
for(const n of procNames){
 const pre="stages/"+n+"/",st=V[pre+"started.json"],p=V[pre+"process-result.json"];P[n]=p;
 eq(st.schema,"p196-original18-owned-stage-start-v1",n+" start schema");eq(st.status,"STARTED",n+" started");
 eq(p.schema,"p196-original18-owned-stage-result-v1",n+" result schema");
 keys(st,["schema","status","name","command","cwd","environment","timeout_seconds","overall_remaining_seconds","cpu_remaining_seconds","cpu_affinity","virtual_memory_bytes","default_stack_unchanged","source_commit","raw_stdout","raw_stderr"],n+" start field set");
 keys(p,[...Object.keys(st),"returncode","timed_out","interrupted_signal","stream_limit_exceeded","raw_streams_complete","residual_group_after_leader_exit","cleanup_error","failure","warning_seen","stdout","stderr","elapsed_seconds","aggregate_wall_seconds"],n+" result field set");
 for(const k of Object.keys(st))if(!["schema","status"].includes(k))eq(p[k],st[k],n+" start/result "+k);
 eq(st.name,n,n+" name");eq(st.source_commit,E.source_commit,n+" source");eq(st.cwd,cwd,n+" cwd");eq(st.command,commands[n],n+" exact strict command");
 eq([p.status,p.returncode,p.timed_out,p.interrupted_signal,p.stream_limit_exceeded,p.raw_streams_complete,p.residual_group_after_leader_exit,p.cleanup_error,p.failure,p.warning_seen],["PASS",0,false,null,false,true,false,null,null,false],n+" complete clean process");
 eq(st.virtual_memory_bytes,8589934592,n+" 8GiB");eq(st.default_stack_unchanged,true,n+" default stack");
 ok(Array.isArray(st.cpu_affinity)&&st.cpu_affinity.length===1&&Number.isSafeInteger(st.cpu_affinity[0])&&st.cpu_affinity[0]>=0,n+" one CPU");
 if(affinity===null)affinity=st.cpu_affinity;else eq(st.cpu_affinity,affinity,n+" fixed affinity");
 if(env===null)env=st.environment;else eq(st.environment,env,n+" unchanged environment");
 const x=st.environment;eq(x.LEAN_PATH,cwd,n+" LEAN_PATH");eq(x.LEAN_SYSROOT,runtime+"/runtime/toolchain",n+" LEAN_SYSROOT");
 eq(x.PATH,runtime+"/runtime/toolchain/bin:"+XE.os_defpath,n+" PATH");
 eq([x.LC_ALL,x.LEAN_NUM_THREADS,x.KERNEL_REPLAY_JOBS,x.KERNEL_REPLAY_BATCH_SIZE,x.TMPDIR],["C","1","1","1",tmp],n+" strict environment");
 bound(st.overall_remaining_seconds,0,1200,n+" cumulative wall remaining");ok(cmp(st.overall_remaining_seconds,0)>0,n+" positive wall");
 bound(st.cpu_remaining_seconds,1,1200,n+" cumulative CPU remaining");ok(cmp(st.cpu_remaining_seconds,priorCPU)<=0,n+" CPU budget does not reset");priorCPU=st.cpu_remaining_seconds;
 const cap=n.startsWith("compiler-")?30:n.endsWith("-audit")?60:1800;
 eq(cmp(st.timeout_seconds,cmp(st.overall_remaining_seconds,cap)<0?st.overall_remaining_seconds:cap),0,n+" exact min timeout");
 bound(p.aggregate_wall_seconds,0,1200,n+" aggregate wall");ok(cmp(p.aggregate_wall_seconds,priorAggregate)>=0,n+" serial aggregate time");priorAggregate=p.aggregate_wall_seconds;
 bound(p.elapsed_seconds,0,st.timeout_seconds,n+" observed elapsed within timeout");
 for(const t of["stdout","stderr"]){fp(p[t],n+" "+t);id(p[t],R[pre+t+".bin"],n+" exact "+t+" bytes");}
 eq(st.raw_stdout,"stdout.bin",n+" stdout path");eq(st.raw_stderr,"stderr.bin",n+" stderr path");
 eq(raw[pre+"stderr.bin"],"",n+" literal empty stderr");
 ok(!/\bwarning\s*:|\bsorryAx\b|declaration uses ['"]sorry|\berror:/im.test(raw[pre+"stdout.bin"]),n+" no warning/error/sorry");
}
eq(env.PATH.slice((runtime+"/runtime/toolchain/bin:").length),"/bin:/usr/bin","Actual os_defpath derives from genuine PATH");
const C={};
for(const phase of["before-native","after-native"]){const n="compiler-"+phase,c=V[n+".json"];C[phase]=c;
 eq(c.schema,"p196-original18-exact-compiler-observation-v1",phase+" compiler schema");
 eq([c.status,c.phase,c.version,c.stderr_used_for_version],["EXACT_VERSION_PASSED",phase,S.runtime.expected_version,false],phase+" strict compiler observation");
 eq(c.process,P[n],phase+" whole compiler process");eq(c.command,commands[n],phase+" compiler command");
 eq(raw["stages/"+n+"/stdout.bin"].trim(),S.runtime.expected_version,phase+" exact stdout version");
 fp(c.lean_identity,phase+" compiler file");eq(c.lean_identity.sha256,S.runtime.lean_sha256,phase+" R95 Lean identity");
}
eq(C["before-native"].lean_identity,C["after-native"].lean_identity,"Exact compiler epoch unchanged");


const parent=V["foundation-full93-parent-validation.json"],attempt=V["attempt-result.json"],accept=V["foundation-full93-acceptance.json"];
eq(parent.schema,"p196-compact25-foundation-full93-parent-validation-v1","Parent validation schema");eq(parent.status,"EXACT25_PARENT_OBJECTS_AND_FULL60_CONTEXT_RESTORED","Exact restored25/60");
eq(parent.native_parent,S.admitted_parent,"Parent admitted317 descriptor");eq(parent.compact_carrier,root.compact_parent,"Parent compact descriptor");
for(const[k,v]of Object.entries({retained_objects:25,retained_context_files:60,new_source_audit_files:4,new_source_compilations:0,accepted_object_recompilations:0,accepted_object_replays:0,runtime_provider_requests:0,provider_requests_by_component:0,canonical_ledger_written:false,trace_synthesized:false}))eq(parent[k],v,"Parent "+k);
eq(parent.whole_genuine_ledger,S.parent_contract.genuine_current295_ledger,"Whole genuine ledger unchanged");
const base=parent.parent_context_epoch;
keys(base,Object.keys(S.parent_context),"Complete literal60 parent paths");
for(const [path,p]of Object.entries(base)){fp(p,"Restored "+path);id(p,S.parent_context[path],"Restored byte identity "+path);}
keys(parent.parent_object_epoch,S.parent_contract.modules,"Exactly25 restored objects");
for(const m of S.parent_contract.modules)eq(parent.parent_object_epoch[m],base[m.replace(/\./g,"/")+".olean"],"Restored object epoch "+m);
const initial=V["stage-results/01-compile.json"].context_before;
keys(initial,[...Object.keys(base),...targets.flatMap(t=>[t.context_source,t.context_audit])],"Initial exact25/64");
for(const path of Object.keys(base))eq(initial[path],base[path],"Unchanged parent epoch "+path);
for(const t of targets){id(initial[t.context_source],t.source,"Initial source "+t.module);id(initial[t.context_audit],t.audit,"Initial audit "+t.module);fp(initial[t.context_source],t.module+" initial source");fp(initial[t.context_audit],t.module+" initial audit");}
let epoch=initial;const sr={},maps={};
for(const s of stages){
 const n=s.name,t=s.row,r=V["stage-results/"+n+".json"],si=V["stage-inputs/"+n+".json"];sr[n]=r;
 eq([r.schema,r.status,r.kind,r.classification,r.module,r.error],["p196-original18-native-stage-v1","PASS",s.kind,"NEW_SOURCE",t.module,null],n+" stage identity/PASS");
 eq([r.canonical_replay_key,r.ledger_written,r.trace_synthesized,r.mathematical_endpoint_credit],[null,false,false,null],n+" no canonical/trace invention");
 eq(r.command,commands[n],n+" stage command");eq(r.process,P[n],n+" whole embedded process");
 eq(si.module,t.module,n+" input module");eq(si.classification,"NEW_SOURCE",n+" input class");eq(si.full_interface_count,s.kind==="audit"?t.endpoints.length:null,n+" complete interface count");eq(si.new_mathematical_credit,null,n+" no input credit");
 eq(si.context_before,r.context_before,n+" whole input/context equality");eq(r.context_before,epoch,n+" exact serial before epoch");
 eq(si.direct_dependency_objects,r.direct_dependency_objects,n+" dependency input join");keys(r.direct_dependency_objects,t.imports,n+" exact direct dependency set");
 for(const dep of t.imports)eq(r.direct_dependency_objects[dep],epoch[dep.replace(/\./g,"/")+".olean"],n+" same accepted dependency "+dep);
 eq(si.source,epoch[t.context_source],n+" source fingerprint");id(si.source,t.source,n+" selected source bytes");id(epoch[t.context_audit],t.audit,n+" full audit bytes");
 if(s.kind==="compile"){
   ok(!own(epoch,t.context_object),n+" new object was absent");keys(r.context_after,[...Object.keys(epoch),t.context_object],n+" only one new object");
   for(const path of Object.keys(epoch))eq(r.context_after[path],epoch[path],n+" preserves "+path);
   fp(r.context_after[t.context_object],n+" new object");ok(r.context_after[t.context_object].bytes>0,n+" nonempty object");epoch=r.context_after;
 }else eq(r.context_after,epoch,n+" same complete context and object");
 if(s.kind==="replay"){eq(r.observed_axioms,null,n+" replay has no fabricated axioms");eq(raw["stages/"+n+"/stdout.bin"],"replaying "+t.module+"\n",n+" exact kernel replay output");}
 else {
   const out=raw["stages/"+n+"/stdout.bin"],map={};let residue=out;
   for(const m of out.matchAll(/'([^']+)' depends on axioms:\s*\[([^\]]*)\]/g)){ok(!own(map,m[1]),n+" unique print "+m[1]);map[m[1]]=m[2].split(",").map(x=>x.trim()).filter(Boolean).sort();residue=residue.replace(m[0],"");}
   keys(map,t.endpoints,n+" exact qualified endpoints");for(const[k,v]of Object.entries(map))eq(v,allowed,n+" allowed axioms "+k);
   eq(residue.trim(),"",n+" stdout contains only complete axiom reports");eq(r.observed_axioms,map,n+" raw/receipt axiom maps");maps[n]=map;
 }
 const ref=attempt.completed_stage_records[s.index];eq([ref.name,ref.kind,ref.module,ref.classification,ref.status],[n,s.kind,t.module,"NEW_SOURCE","PASS"],n+" actual attempt reference");id(ref.record,R["stage-results/"+n+".json"],n+" entire stage receipt pin");
}
eq(Object.keys(epoch).length,66,"Final66 complete context");eq(Object.keys(epoch).filter(p=>p.endsWith(".olean")).length,27,"Final27 exact objects");
for(let i=0;i<2;i++){const compile=stages[3*i].name,audit=stages[3*i+2].name;eq(maps[compile],maps[audit],targets[i].module+" same source/full audit axiom map");}


eq(accept.schema,"p196-compact25-foundation-full93-scoped-acceptance-v1","Acceptance schema");eq(attempt.schema,"p196-compact25-foundation-full93-attempt-v1","Attempt schema");
eq(accept.status,"FOUNDATION_TWO_MODULES_THREE_FULL_ENDPOINTS93_ACCEPTED","Complete actual scope accepted");eq(attempt.status,accept.status,"Attempt/acceptance status");
for(const k of Object.keys(E).filter(k=>k!=="terminal_outcome")){eq(accept[k],E[k],"Acceptance "+k);eq(attempt[k],E[k],"Attempt "+k);}
const counts={fresh_module_count:2,fresh_full_endpoint_count:3,fresh_explicit_arguments:93,fresh_primary_explicit_arguments:93,fresh_supplemental_explicit_arguments:0,fresh_full_audit_examples:3,fresh_source_compilations:2,fresh_same_object_replays:2,fresh_full_imported_audits:2,retained_parent_objects:25,retained_parent_context_files:60,retained_prefix_recompilations:0,retained_prefix_replays:0,retained_prefix_audit_reruns:0,infrastructure_new_mathematical_credit:0,final_context_objects:27,final_context_files:66,canonical_ledger_entries_added:0,provider_requests_by_component:0};
for(const[k,v]of Object.entries(counts))eq(accept[k],v,"Acceptance exact "+k);
eq(accept.native_parent,root.parent,"Acceptance historical authority");eq(accept.compact_carrier,root.compact_parent,"Acceptance compact authority");eq(accept.parent_context_epoch,base,"Acceptance original parent epoch");eq(accept.final_context_records,epoch,"Acceptance final66 exact epoch");
eq(accept.current_stage_records,attempt.completed_stage_records,"Acceptance/attempt all six stage references");eq(accept.compiler_observations,C,"Both whole compiler originals in acceptance");
eq(accept.whole_compact_preserved,parent.whole_compact_record,"Whole compact preserved epoch");eq(parent.whole_compact_record.bytes,root.compact_parent.archive_record.bytes,"Compact bytes");eq(parent.whole_compact_record.sha256,root.compact_parent.archive_record.sha256,"Compact SHA");
eq(accept.whole_genuine_current295_ledger,S.parent_contract.genuine_current295_ledger,"Whole genuine ledger pin");ok(accept.whole_genuine_ledger_unchanged===true,"Genuine ledger unchanged");
eq([accept.canonical_replay_key,accept.canonical_ledger_written,accept.trace_synthesized,accept.historical_full_custody_relocated_or_relabelled],[null,false,false,false],"No canonical key/ledger/trace/relabel");
for(const q of[accept,attempt]){eq(q.native_group_caps,S.native_group_caps,"Recorded group caps");eq(q.prior_native_costs,S.prior_native_costs,"Recorded zero prior costs");bound(q.aggregate_native_wall_seconds,0,1200,"Aggregate full93 wall under1200");}
eq(lex(accept.aggregate_native_wall_seconds),"77.111899021","Genuine acceptance wall lexeme");ok(cmp(attempt.aggregate_native_wall_seconds,accept.aggregate_native_wall_seconds)>=0,"Attempt follows acceptance");eq(attempt.failure,null,"No actual batch failure");
eq(attempt.last_started_stage,"compiler-after-native","Last compiler observation");eq(attempt.raw_export_errors,[],"No export errors");eq(attempt.retained_prefix_native_runs,0,"No accepted prefix reruns");eq(attempt.provider_requests_by_component,0,"No component provider request");eq(attempt.canonical_ledger_written,false,"No attempt ledger");eq(attempt.partial_object_presence_is_not_acceptance,true,"Presence alone remains non-admission");
keys(accept.fresh_modules,mods,"Only two fresh accepted modules");eq(attempt.accepted_fresh_modules,accept.fresh_modules,"Exact attempt accepted map");keys(attempt.present_fresh_objects,mods,"Only exact two fresh objects");
const newObjects={};
for(const [i,t]of targets.entries()){
 const f=accept.fresh_modules[t.module];eq(f.status,"STANDALONE_EXACT_SOURCE_SAME_OBJECT_FULL_INTERFACE_ACCEPTED","Three-stage exact acceptance "+t.module);
 id(f.source,t.source,"Accepted literal source "+t.module);eq(f.object,epoch[t.context_object],"Same final audited object "+t.module);eq(attempt.present_fresh_objects[t.module],f.object,"Attempt same object "+t.module);
 eq(f.endpoints,t.endpoints,"Qualified endpoint names "+t.module);eq(f.full_statements,t.full_statements,"Complete public types/callers "+t.module);eq(f.supplemental_statements,[],"No added supplemental interface "+t.module);
 eq([f.primary_explicit_arguments,f.supplemental_explicit_arguments,f.full_audit_example_count,f.source_axiom_query_count,f.source_axiom_query_status],[t.primary_explicit_arguments,0,t.audit_examples,t.source_axiom_endpoints.length,t.source_axiom_query_status],"Full interface/source-query counts "+t.module);
 eq(f.source_observed_axioms,maps[stages[3*i].name],"Source axiom map "+t.module);eq(f.observed_axioms,maps[stages[3*i+2].name],"Audit axiom map "+t.module);
 eq([f.canonical_replay_key,f.ledger_written,f.trace],[null,false,null],"No canonical claim "+t.module);
 newObjects[t.module]=pin(f.object);
}
eq(newObjects,NR.new_object_records,"Independently derived exact object identities match Root");
for(const[m,a]of Object.entries(A)){id(NR.all_original_number_tokens[m].record,R[m],"Lossless record "+m);eq(NR.all_original_number_tokens[m].tokens,a.number_tokens,"All exact number lexemes "+m);}
eq(NR.final_cpu_measurement,null,"No invented final measured CPU");


const HS=o(H.host_spec,"Selected host spec"),act=o(H.activation,"Actual activation"),inactive=o(H.inactive_activation,"Inactive activation"),jobs=o(H.terminal_jobs,"Original terminal jobs"),meta=o(H.artifacts_metadata_original,"Original artifact metadata");
body(H.host_source,"Selected host source");body(H.host_workflow,"Selected workflow");body(H.host_selector,"Selected optional selector");body(H.root_source_review,"Whole source authority");const clearance=o(H.fresh_clearance,"Whole fresh clearance");
eq(pin(H.host_source.record).computed_git_blob,"87c136d33c3abeecda996620f6e0ad76cbe92203","Reviewed host selected");eq(pin(H.host_spec.record).computed_git_blob,"2274947371eea72022898e8610eee7705e14880f","Reviewed spec selected");eq(pin(H.host_workflow.record).computed_git_blob,"f55f0110401a983375cb064e9ee33133526c4b66","Reviewed workflow selected");eq(pin(H.host_selector.record).computed_git_blob,"8c742785f74958b282a58c90c81f0ad21bd3f3fe","Reviewed optional selector selected");
eq(jobs.total_count,1,"One actual job");eq(jobs.jobs.length,1,"One actual job record");const job=jobs.jobs[0];
eq([job.id,job.run_id,job.run_attempt,job.head_sha,job.status,job.conclusion],[E.job_id,E.run_id,1,E.source_commit,"completed","success"],"Genuine terminal successful job");
eq(job.workflow_name,HS.workflow.name,"Actual workflow name");eq(job.name,HS.workflow.job_name,"Actual job name");
for(const n of[3,4,5,6,7,8]){const s=job.steps.find(s=>s.number===n);ok(s&&s.status==="completed"&&s.conclusion==="success","Actual source/native/preserve/upload/companion step "+n);}
eq(act.base_commit,E.base_commit,"Actual activation base");eq(act.parent_artifact_id,17977269883,"Only new failed372 input");
eq(act.root_host_review,pin(H.root_source_review.record).computed_git_blob,"Activation source authority");eq(act.fresh_carrier_clearance,pin(H.fresh_clearance.record).computed_git_blob,"Activation fresh clearance");
for(const k of Object.keys(inactive))if(!["state","base_commit","root_host_review","fresh_carrier_clearance"].includes(k))eq(act[k],inactive[k],"Unchanged reviewed activation field "+k);
eq(act.state,"ROOT_BOUND_ONE_FAILED372_PRIMARY_FOR_FOUNDATION_FULL93","Exact active state");
eq(H.activation_delta.length,2,"Only two actual activation paths");
eq(H.activation_delta.map(x=>x.path).sort(),[HS.workflow.active_path,HS.workflow.activation_path].sort(),"Exact workflow plus activation paths");
for(const x of H.activation_delta){eq(x.after.type,"blob","Activation leaf type");eq(x.after.mode,"100644","Activation file mode");if(x.path===HS.workflow.active_path){eq(x.before,null,"Inactive workflow creation");eq(x.after.sha,pin(H.host_workflow.record).computed_git_blob,"Exact selected workflow activation");}else{id(H.activation.record,XE.host_run_binding_record,"Native expected original activation");eq(x.before.sha,pin(H.inactive_activation.record).computed_git_blob,"Original inactive body");eq(x.after.sha,pin(H.activation.record).computed_git_blob,"Exact active body");}}
eq(clearance.artifact.id,17977269883,"Fresh clearance genuine input artifact");eq(HS.current372.artifact.id,17977269883,"Spec current372 remains distinct from retained369");
const marker=tag=>{const a=[];for(const line of log.split(/\r?\n/)){const p=line.indexOf(tag+" ");if(p<0)continue;const s=line.slice(p+tag.length+1);if(!s.startsWith("{"))continue;const v=U.parseLosslessJSON(s).value;a.push({raw:s,record:U.rawIdentity(U.utf8Encode(s,33554432)),value:v});}return a;};
const source=marker("FOUNDATION93_RECOVERY372_SOURCE"),cust=marker("FOUNDATION93_RECOVERY372_CUSTODY"),sel=marker("FOUNDATION93_RUNTIME_COMPACT"),fail=marker("FOUNDATION93_RECOVERY372_HOST_FAILURE"),am=marker("FOUNDATION_FULL93_ATTEMPT");
eq([source.length,cust.length,sel.length,fail.length,am.length],[1,1,1,0,1],"Exact observed source/custody/companion/attempt markers");
eq(source[0],HR.original_markers.source,"Whole original source marker");eq(cust[0],HR.original_markers.custody,"Whole original custody marker");
eq(source[0].value,{explicit_arguments:93,full_audits:2,object_replays:2,provider_requests:0,selected_files:21,source_commit:E.source_commit,source_compiles:2,status:"EXACT_SOURCE_GATE_PASSED"},"Exact21 source gate and current native scope");
const cv=cust[0].value,sv=sel[0].value;
eq([cv.status,cv.files,cv.custody_errors,cv.unverified_files,cv.whole_current372_verified,cv.retained_compact320_verified,cv.native_acceptance],["COMPLETE_OUTPUT_INVENTORY",642,0,0,true,true,false],"Complete current output inventory, custody-only marker");
eq(cv.fallback_upload_paths,[],"No fallback omissions");eq(cv.request_counts,{current_job_metadata_requests:1,parent_archive_endpoint_requests:1,parent_storage_transfers:1},"One current372 endpoint/storage and separate metadata read");
eq(am[0].value.status,accept.status,"Current attempt console status");eq(am[0].value.stages,6,"Current attempt all six stages");eq(am[0].value.accepted_fresh_modules.slice().sort(),mods.slice().sort(),"Current accepted module console");eq(am[0].value.failure,null,"No current attempt failure");
eq(meta,H.artifacts_metadata,"Metadata original exact projection");eq(meta.total_count,2,"Two original artifacts");eq(meta.artifacts.length,2,"Primary and optional companion only");
const primary=meta.artifacts.find(x=>x.id===17980569407),companion=meta.artifacts.find(x=>x.id===17981385223);ok(primary&&companion,"Both genuine artifact descriptors");
for(const a of[primary,companion]){eq(a.workflow_run.id,E.run_id,"Current artifact run "+a.id);eq(a.workflow_run.head_sha,E.source_commit,"Current artifact source "+a.id);eq(a.expired,false,"Artifact observed unexpired "+a.id);}
eq([primary.name,primary.size_in_bytes,primary.digest],["foundation-full93-recovery372-52120507222-1",10399673700,"sha256:1dac065673ca1300ce74d382e6ee42a0ac1637fbdc87b17cbe90a057c2d9ba40"],"Exact primary descriptor");
eq([companion.name,companion.size_in_bytes,companion.digest],["foundation-full93-runtime-52120507222-1",622667940,"sha256:6eed7fd0379bfab3565953467bc2acf56e48343e7c197b10c5deadecf47100a4"],"Exact optional companion descriptor");
eq(primary,HR.primary_artifact,"Root primary metadata join");eq(companion,HR.optional_companion.artifact,"Root optional metadata join");
eq(sel[0],HR.optional_companion.selection_marker,"Whole original selector marker");
eq([sv.status,sv.complete_artifact_regular_files,sv.complete_uncompressed_bytes,sv.primary_artifact_id,sv.primary_retained,sv.provider_requests,sv.native_processes,sv.native_acceptance],["SELECTED_COMPLETE_RUNTIME_COMPANION",3,622667490,17980569407,true,0,0,false],"Optional3 reported complete, no native credit");
id(sv.primary_binding_record,cv.binding_record,"Companion original primary-binding pin");
eq(sv.compact_record.bytes+sv.primary_binding_record.bytes+sv.manifest_record.bytes,sv.complete_uncompressed_bytes,"All three reported original byte sizes");
eq([sv.compact_record.bytes,sv.compact_record.computed_git_blob,sv.compact_record.sha256],[622486777,"23b23a543042e4c1725fe5554f66bb1b58b9f63f","5f130206584b02d846e1f8cba1adbcba82095bae6e1a15538a3f13d7b3d599a3"],"Literal compact320 byte pin");
ok(HR.optional_companion.manifest_body_held===false&&HR.optional_companion.manifest_body_in_primary===false&&HR.optional_companion.artifact_payload_acquired===false&&HR.optional_companion.exact_member_bijection_verified_from_archive===false,"Manifest and companion payload remain unheld; no fabricated original");
eq(HR.primary_binding_body,"ARTIFACT_ONLY","Whole primary binding remains artifact-only");eq(HR.object_payload,"ARTIFACT_ONLY_NOT_ACQUIRED","Object binary bodies remain artifact-only");


body(I.utility,"Whole selected byte utility");eq(pin(I.utility.record).computed_git_blob,"1d78ea55b85fed2cc301e3a398b0a5569ad07dfa","Literal selected byte utility pin");
return {
schema:"p196-actual376-independent-original-review-v1",status:"PASS_INDEPENDENT_GENUINE_FULL93_ORIGINALS",
execution:E,check_count:checks.length,checks,
source_scope:{controller:root.controller_record,scope:pin(I.scope.record),modules:2,full_endpoints:3,explicit_arguments:93,native_stages:6,compiler_observations:2},
raw_native_file_count:49,separate_original_binding_count:2,raw_native_records:R,
bindings:B.files.map(f=>({member:f.member,record:pin(f.record)})),
actual_acceptance_record:R["foundation-full93-acceptance.json"],actual_attempt_record:R["attempt-result.json"],
full_statements:targets.flatMap(t=>t.full_statements),new_object_records:newObjects,
parent_context_epoch:base,final_context_epoch:epoch,context_counts:{parent_objects:25,parent_files:60,initial_objects:25,initial_files:64,final_objects:27,final_files:66},
stage_names:stages.map(s=>s.name),source_and_audit_axioms:maps,
aggregate_native_wall_lexeme:lex(accept.aggregate_native_wall_seconds),attempt_wall_lexeme:lex(attempt.aggregate_native_wall_seconds),
current_process_costs:Object.fromEntries(procNames.map(n=>[n,{elapsed:lex(P[n].elapsed_seconds),aggregate_wall:lex(P[n].aggregate_wall_seconds),cpu_remaining:lex(P[n].cpu_remaining_seconds)}])),
prior_native_costs:S.prior_native_costs,native_group_caps:S.native_group_caps,final_cpu_measurement:null,
numeric_lexemes_verified_against_root_result:true,numeric_statistics:Object.fromEntries(Object.entries(A).map(([m,a])=>[m,a.statistics])),
original_log_record:pin(D.original_log.record),root_host_result:pin(I.root_host_result.record),root_native_result:pin(I.root_native_result.record),
root_checks_reused_without_rerun:{host:470,native:15},decoder_invocations_by_reviewer:0,
old_source_or_proof_suites_invoked:0,provider_original_requests:0,native_processes_by_reviewer:0,
custody_marker:cust[0],primary_artifact:primary,runtime_companion:{artifact:companion,selector_report:sel[0],manifest_body_held:false,archive_payload_held:false,exact_members_not_yet_acquired:true},
primary_binding_body_held:false,object_binary_payloads_held:false,output_archive_requests:0,
canonical_replay_key:null,canonical_ledger_entries_added:0,trace_synthesized:false,
qualification:"Current complete original receipts, commands, full callers, same-object epochs, and host metadata independently matched. Root admission remains a separate act. Binary/archive member bodies remain artifact-only; no proof of the general P196 problem is asserted.",
authorship_disclosure:I.authorship_disclosure
};
}

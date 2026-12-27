"use strict";
function verifyActual408CompletedPrefixIndependent(I,U) {
 const checks=[],raw={},parsed={},numbers={};
 const ck=(n,v)=>{if(!v){const e=new Error(n);e.completed_checks=checks;throw e;}checks.push(n);};
 const ks=o=>Object.keys(o).sort(),same=(a,b)=>U.equalLosslessValues(a,b);
 const eq=(n,a,b)=>ck(n,same(a,b));
 const pin=r=>{
  ck("Identity record",r&&typeof r==="object");
  const bytes=r.bytes===undefined?r.size:r.bytes,g=r.computed_git_blob===undefined?r.git_blob:r.computed_git_blob;
  ck("Exact full byte identity",Number.isSafeInteger(bytes)&&bytes>=0&&/^[0-9a-f]{40}$/.test(g)&&/^[0-9a-f]{64}$/.test(r.sha256));
  if(r.bytes!==undefined&&r.size!==undefined)ck("Byte aliases agree",r.bytes===r.size);
  if(r.git_blob!==undefined&&r.computed_git_blob!==undefined)ck("Git aliases agree",r.git_blob===r.computed_git_blob);
  return {bytes,computed_git_blob:g,sha256:r.sha256};
 };
 const peq=(n,a,b)=>eq(n,pin(a),pin(b));
 const auth=(w,n,g)=>{ck(n+" complete body",w&&typeof w.body==="string"&&w.record);const r=U.rawIdentity(U.utf8Encode(w.body,33554432));peq(n+" bytes",r,w.record);if(g)ck(n+" Git",r.computed_git_blob===g);return w.body;};
 const doc=(w,n,g)=>JSON.parse(auth(w,n,g));
 const lit=v=>{if(Number.isSafeInteger(v))return String(v);ck("Lossless original number",v&&typeof v.source==="string"&&typeof v.$p196_json_number==="string");return v.source;};
 const rat=v=>{const s=typeof v==="string"?v:lit(v),m=/^(-?)(\d+)(?:\.(\d+))?(?:[eE]([+-]?\d+))?$/.exec(s);ck("Exact decimal syntax",!!m);const f=m[3]||"",x=Number(m[4]||0)-f.length;ck("Bounded decimal exponent",Number.isSafeInteger(x)&&Math.abs(x)<100);let n=BigInt(m[2]+f)*(m[1]?-1n:1n),d=1n;if(x>=0)n*=10n**BigInt(x);else d=10n**BigInt(-x);return{n,d};};
 const cmp=(a,b)=>{const x=rat(a),y=rat(b),z=x.n*y.d-y.n*x.d;return z<0n?-1:z>0n?1:0;};
 const ceil=v=>{const x=rat(v);ck("Nonnegative measured cost",x.n>=0n);return String((x.n+x.d-1n)/x.d);};
 const ex=I.expected_execution;
 eq("Fixed actual408 execution",ex,{source_commit:"5c08bf8f919dd12bba65891002bbec311220dff7",base_commit:"73f785b116691bb17902476c4450cae83824829c",run_id:52176035254,job_id:161342168130,attempt:1});
 ck("Genuine-only input",I.schema==="p196-actual408-completed-prefix-independent-input-v1");
 auth(I.utility,"utility","1d78ea55b85fed2cc301e3a398b0a5569ad07dfa");
 const P=doc(I.prepared_review,"prepared review","bccfa5236b862e163a1f08e56b93f6b86f262994");
 auth(I.selected_verifiers.native,"frozen native reader","4118b7eb964043d9d51eb055e49aa0d3c87964e9");
 auth(I.selected_verifiers.outer,"frozen outer reader","a207a45c18cdd48d6dff4247f0ea988ab1fe5d02");
 const pins={log:"0137a03893e311584745bff2da2cafe4397f7ec3",native_decoder:"bfc45364135631b16726d34528d38dcb8d650658",binding_decoder:"13fe322abcda53d8de8db48c725cd0b4cb69d599",run:"63e13fb67e94b289d3d469c6b066310433927ad0",jobs:"530135eb7ca1148f37276149280968f12cdda07c",artifacts:"ae5a52ff37cc1497c675ebc5ea5444a89ac3bb8d",outer_input:"39a8b7ac9831dba035152958382cd7770f1066e2",outer_result:"94e7343af9ac7b869c0a0d4998d61a0752f1e42c",native_input:"febff74bb36a358e6d0aead42e90893f662f47a2",native_result:"d33859c6fa9b6152d50998cfa43357956e80798c"};
 const E={};for(const[k,g]of Object.entries(pins)){const b=auth(I.evidence[k],"saved "+k,g);E[k]=k==="log"?b:JSON.parse(b);}
 const OI=E.outer_input,OR=E.outer_result,NI=E.native_input,NR=E.native_result,D=E.native_decoder,BD=E.binding_decoder,X=NI.external_expected;
 const S=doc(NI.fixed_scope,"scope","3f6d9baed545a434669d22cdf5c7a9120bd1bebd");
 doc(NI.fixed_binding_template,"inactive native binding","77352204b40ecda1ee3faba765414ac8c6964351");
 doc(NI.fixed_foundation_authority,"Foundation authority","13e2d761d4eebec5942198e0fe67983e635ff06e");
 doc(NI.fixed_admitted25_root,"prior Foundation Root");doc(NI.fixed_admitted25_peer,"prior Foundation peer");
 for(const[k,w]of Object.entries(OI.fixed))auth(w,"outer fixed "+k);
 peq("Root invoked frozen native source",NI.source_verifier,I.selected_verifiers.native.record);
 peq("Root invoked frozen outer source",OI.source_verifier,I.selected_verifiers.outer.record);
 ck("Saved Root failed-whole-batch verdicts",OR.status==="OBSERVED_PARTIAL_OR_FAILED_NO_NEW_ADMISSION"&&NR.status===OR.status&&NR.full_component_admission===false);
 ck("Saved Root check counts",OR.check_count===1727&&OR.checks.length===1727&&NR.check_count===17&&NR.checks.length===17);
 ck("Root custody ready does not mean full native success",OR.complete_custody&&OR.native_verifier_ready&&OR.complete_native121===false);
 ck("OriginalLOG once and output archives unrequested",OI.original_log_acquisition_requests===1&&OR.original_log_acquisition_requests===1&&OI.current_output_archive_body_requests===0&&OR.current_output_archive_body_requests===0&&OI.current_output_archive_bodies_held===false&&OR.current_output_archive_bodies_held===false);
 peq("Outer originalLOG identity",OR.original_job_log_record,I.evidence.log.record);peq("Native originalLOG identity",NR.original_log_record,I.evidence.log.record);
 ck("Native joins saved outer actual review",X.host_actual_output_review===pins.outer_result);
 for(const[k,v]of Object.entries(ex))eq("Actual native execution "+k,X[k],v);
 ck("Actual terminal failure",X.terminal_outcome==="FAILURE");
 for(const[k,v]of Object.entries(OR.native_input_bridge))if(k!=="host_actual_output_review")eq("Exact native bridge "+k,X[k],v);
 peq("Native decoder bridge",X.decoder_record,I.evidence.native_decoder.record);peq("Binding decoder bridge",X.binding_decoder_record,I.evidence.binding_decoder.record);
 ck("Saved native decode complete67",D.status==="COMPLETE_HASH_JOINED_EXPORTED_MEMBERS"&&D.file_count===67&&D.files.length===67&&D.errors.length===0&&D.incomplete_transfers.length===0&&D.missing_members.length===0);
 peq("Native decode originalLOG",D.original_log,I.evidence.log.record);
 for(const f of D.files){ck("Unique native member "+f.member,!raw[f.member]);const bytes=U.decodeCanonicalBase64(f.base64),id=U.rawIdentity(bytes);peq("Native original "+f.member,id,f.record);raw[f.member]={body:U.utf8Decode(bytes),record:id};if(f.member.endsWith(".json")){const p=U.parseLosslessJSON(raw[f.member].body);parsed[f.member]=p.value;numbers[f.member]=p.number_tokens;}}
 ck("Saved separate decoder complete2",BD.status==="BOTH_BINDING_AND_FOUNDATION_COPY_ORIGINALS_COMPLETE"&&BD.files.length===2&&BD.incomplete.length===0&&BD.native_raw_members_added===0&&BD.native_acceptance===false&&BD.missing_bytes_synthesized===0);
 peq("Separate decode originalLOG",BD.original_log,I.evidence.log.record);
 const separate={};for(const f of BD.files){ck("Unique separate member",!separate[f.member]);const b=U.utf8Encode(f.body,33554432);peq("Separate original "+f.member,U.rawIdentity(b),f.record);separate[f.member]={body:U.utf8Decode(b),record:pin(f.record)};}
 eq("Separate membership",ks(separate),["receipts/current-component-binding.json","receipts/foundation-copy.original.json"].sort());
 const B=U.parseLosslessJSON(separate["receipts/current-component-binding.json"].body).value,C=U.parseLosslessJSON(separate["receipts/foundation-copy.original.json"].body).value;
 for(const[k,v]of Object.entries(ex)){eq("Original current binding "+k,B[k],v);eq("Original current copy "+k,C[k],v);}
 eq("Exact binding body bridge",X.component_binding_original,separate["receipts/current-component-binding.json"]);eq("Exact copy body bridge",X.foundation_copy_original,separate["receipts/foundation-copy.original.json"]);
 peq("Copy bound in component receipt",B.foundation_copy_receipt_record,separate["receipts/foundation-copy.original.json"].record);
 peq("Binding controller",B.controller_record,OI.fixed.native_controller.record);peq("Binding scope",B.scope_record,NI.fixed_scope.record);peq("Binding Foundation authority",B.foundation_authority,NI.fixed_foundation_authority.record);
 ck("Binding exact current paths and source review",B.root_input_review===X.host_source_review&&B.current_host_source_review===X.host_source_review&&B.input_root===X.materialization_paths.input_root&&B.runtime_root===X.materialization_paths.runtime_root&&B.whole_current_carrier_custody===X.materialization_paths.whole_current_carrier_custody&&B.job_name===X.job_name&&B.workflow_name===X.workflow_name);
 peq("Binding physical carrier",B.current_carrier_record,X.current_carrier_expected);peq("Copy physical carrier",C.current_carrier_record,X.current_carrier_expected);
 ck("Foundation only1/2 copied",C.project_files_installed===2&&C.project_objects_installed===1&&C.other_parent_project_objects_installed===0&&C.current_carrier_fully_authenticated&&C.current_context_fully_authenticated&&C.current_runtime_fully_authenticated);
 for(const k of["accepted_dependency_audits","accepted_dependency_compiles","accepted_dependency_replays","historical_archive_endpoint_requests","historical_archive_extractions","native_processes_by_reader","current_native_prior_attempts"])ck("No copy native operation "+k,C[k]===0);
 ck("No copy-only proof admission",C.native_acceptance_claimed===false);
 eq("Prior0",S.prior_native_costs,{attempts:0,wall_seconds:0,cpu_seconds:0});eq("Effective group1200",S.native_group_caps,{wall_seconds:1200,cpu_seconds:1200});
 ck("Inherited1800 distinguished from effective1200",S.limits.overall_wall_seconds===1800&&S.limits.overall_cpu_seconds===1800);
 const nc=OI.fixed.native_controller.body;
 ck("Literal cumulative min cap implementation",nc.includes('wall = min(wall, caps["wall_seconds"] - (self.limits["overall_wall_seconds"] - wall))')&&nc.includes('cpu = min(cpu, caps["cpu_seconds"] - (self.limits["overall_cpu_seconds"] - cpu))'));
 eq("Prepared target identities",S.targets.map(t=>t.module),P.targets.map(t=>t.module));
 ck("Full scope6/12/177 unchanged",S.targets.length===6&&S.targets.reduce((a,t)=>a+t.endpoints.length,0)===12&&S.targets.reduce((a,t)=>a+t.primary_explicit_arguments,0)===177);
 const names=S.output_contract.native_stage_prefixes.slice(0,10),expected=[];
 for(const n of names)expected.push("stages/"+n+"/started.json","stages/"+n+"/process-result.json","stages/"+n+"/stdout.bin","stages/"+n+"/stderr.bin","stage-inputs/"+n+".json","stage-results/"+n+".json");
 expected.push("stages/compiler-before-native/started.json","stages/compiler-before-native/process-result.json","stages/compiler-before-native/stdout.bin","stages/compiler-before-native/stderr.bin","compiler-before-native.json","foundation177-relaxed-foundation-validation.json","attempt-result.json");
 eq("Exact original67 membership",ks(raw),expected.sort());eq("External original index membership",ks(X.raw_file_records),ks(raw));eq("Native actual input membership",ks(NI.raw_files),ks(raw));
 for(const k of ks(raw)){peq("External original record "+k,X.raw_file_records[k],raw[k].record);peq("Root result original record "+k,NR.raw_records[k],raw[k].record);peq("Root input original record "+k,NI.raw_files[k].record,raw[k].record);ck("Original payload unchanged "+k,NI.raw_files[k].base64===D.files.find(f=>f.member===k).base64);}
 const missing=P.exact_native_members.filter(k=>!raw[k]).sort();
 eq("Complete54 absent success members explicit",NR.successful_output_missing_members.slice().sort(),missing);
 ck("Missing after-compiler and whole acceptance not synthesized",missing.length===54&&!raw["compiler-after-native.json"]&&!raw["foundation177-relaxed-acceptance.json"]);
 const V=parsed["foundation177-relaxed-foundation-validation.json"],A=parsed["attempt-result.json"],CB=parsed["compiler-before-native.json"];
 eq("Attempt execution",Object.fromEntries(Object.keys(ex).map(k=>[k,A[k]])),ex);
 ck("Explicit failed attempt and separate prefix requirement",A.status==="FAILED_NO_FULL_177_RELAXED_WITNESS_ACCEPTANCE"&&A.last_started_stage==="10-compile"&&A.completed_prefix_requires_separate_root_and_peer_admission===true&&A.partial_object_presence_is_not_acceptance===true);
 ck("Attempt no ledger/provider/accepted rerun",A.canonical_ledger_written===false&&A.provider_requests_by_component===0&&A.retained_prefix_native_runs===0&&A.raw_export_errors.length===0);
 eq("Attempt group caps",A.native_group_caps,S.native_group_caps);eq("Attempt prior",A.prior_native_costs,S.prior_native_costs);
 ck("Foundation validation1/2 to1/14",V.status==="EXACT_ONE_FOUNDATION_SOURCE_OBJECT_RESTORED_ONLY"&&V.retained_objects===1&&V.retained_context_files===2&&V.new_source_audit_files===12&&V.other_parent_project_objects_installed===0);
 for(const k of["accepted_dependency_audits","accepted_dependency_compiles","accepted_dependency_replays","provider_requests_by_component"])ck("Foundation zero operation "+k,V[k]===0);
 ck("Foundation no trace or ledger",V.canonical_ledger_written===false&&V.trace_synthesized===false);
 peq("Foundation copy receipt join",V.current_copy_receipt_record,separate["receipts/foundation-copy.original.json"].record);peq("Foundation physical carrier join",V.current_carrier_record,X.current_carrier_expected);
 eq("Foundation original parent pair",ks(V.parent_context_epoch),ks(S.foundation_context));
 for(const k of ks(S.foundation_context)){peq("Original Foundation identity "+k,V.parent_context_epoch[k],S.foundation_context[k]);peq("Copied Foundation identity "+k,C.copied_files[k],S.foundation_context[k]);}
 eq("Foundation metadata exact",V.foundation,S.foundation);
 const fpcheck=(r,n)=>{ck(n+" complete fingerprint",r&&["bytes","ctime_ns","device","git_blob","inode","links","mode","mtime_ns","sha256","size"].every(k=>r[k]!==undefined));pin(r);ck(n+" regular read-only single-link",(r.mode&61440)===32768&&(r.mode&146)===0&&r.links===1);for(const k of["ctime_ns","mtime_ns"])ck(n+" lossless "+k,/^\d+$/.test(lit(r[k])));};
 const ctx=(m,n)=>{ck(n+" context map",m&&typeof m==="object"&&!Array.isArray(m));for(const[p,r]of Object.entries(m)){ck(n+" safe file path "+p,!p.startsWith("/")&&!p.split("/").includes("..")&&/\.(lean|olean)$/.test(p)&&!p.endsWith(".ilean"));fpcheck(r,n+" "+p);}};
 const initial={...S.foundation_context};for(const t of S.targets){initial[t.context_source]=t.source;initial[t.context_audit]=t.audit;}
 eq("Exact initial14 files",ks(V.initial_context_records),ks(initial));ck("Initial1 object",ks(V.initial_context_records).filter(p=>p.endsWith(".olean")).length===1);
 for(const k of ks(initial))peq("Initial exact bytes "+k,V.initial_context_records[k],initial[k]);

 const cwd=X.runner_temp+"/"+S.paths.work_directory+"/context",rt=X.materialization_paths.runtime_root,lean=rt+"/"+S.runtime.lean_relative_path,checker=rt+"/"+S.runtime.checker_relative_path;
 const env=parsed["stages/compiler-before-native/started.json"].environment;
 eq("Exact runtime environment paths",Object.fromEntries(["LEAN_PATH","LEAN_SYSROOT","PATH","TMPDIR"].map(k=>[k,env[k]])),{LEAN_PATH:cwd,LEAN_SYSROOT:rt+"/runtime/toolchain",PATH:rt+"/runtime/toolchain/bin:"+X.os_defpath,TMPDIR:X.runner_temp});
 for(const k of["KERNEL_REPLAY_BATCH_SIZE","KERNEL_REPLAY_JOBS","LEAN_NUM_THREADS"])ck("Single worker "+k,env[k]==="1");
 ck("Exact locale and observed tracking",env.LC_ALL==="C"&&typeof env.RUNNER_TRACKING_ID==="string"&&env.RUNNER_TRACKING_ID.length>0);
 let lastAggregate="0";const processes=[];
 const process=(name,command,success)=>{
  const p=parsed["stages/"+name+"/process-result.json"],s=parsed["stages/"+name+"/started.json"];ck(name+" complete original pair",p&&s);
  ck(name+" actual source/name",p.source_commit===ex.source_commit&&s.source_commit===ex.source_commit&&p.name===name&&s.name===name);
  for(const k of["command","cwd","environment","cpu_affinity","virtual_memory_bytes","default_stack_unchanged","timeout_seconds","overall_remaining_seconds","cpu_remaining_seconds","raw_stdout","raw_stderr"])eq(name+" original start/result "+k,p[k],s[k]);
  eq(name+" exact command",p.command,command);eq(name+" exact environment",p.environment,env);
  ck(name+" exact cwd/memory/single CPU",p.cwd===cwd&&p.virtual_memory_bytes===8589934592&&p.default_stack_unchanged===true&&p.cpu_affinity.length===1&&p.cpu_affinity[0]===0);
  ck(name+" literal stream names",p.raw_stdout==="stdout.bin"&&p.raw_stderr==="stderr.bin");
  peq(name+" stdout original bytes",p.stdout,raw["stages/"+name+"/stdout.bin"].record);peq(name+" stderr original bytes",p.stderr,raw["stages/"+name+"/stderr.bin"].record);
  ck(name+" clean process controls",p.stream_limit_exceeded===false&&p.warning_seen===false&&p.cleanup_error===null&&p.interrupted_signal===null&&p.residual_group_after_leader_exit===false&&p.failure===null);
  ck(name+" positive cumulative remaining budgets",cmp(p.timeout_seconds,0)>0&&cmp(p.overall_remaining_seconds,0)>0&&cmp(p.cpu_remaining_seconds,0)>0);
  ck(name+" assigned timeout inside cumulative budgets",cmp(p.timeout_seconds,p.overall_remaining_seconds)<=0&&cmp(p.timeout_seconds,p.cpu_remaining_seconds)<=0&&cmp(p.timeout_seconds,1200)<=0);
  ck(name+" monotonic whole-group wall",cmp(p.aggregate_wall_seconds,lastAggregate)>=0);lastAggregate=lit(p.aggregate_wall_seconds);
  if(success){ck(name+" complete successful process",p.status==="PASS"&&p.returncode===0&&p.timed_out===false&&p.raw_streams_complete===true);ck(name+" elapsed within assigned budget",cmp(p.elapsed_seconds,0)>=0&&cmp(p.elapsed_seconds,p.timeout_seconds)<=0);ck(name+" aggregate inside1200",cmp(p.aggregate_wall_seconds,1200)<0);ck(name+" empty successful stderr",raw["stages/"+name+"/stderr.bin"].body==="");ck(name+" no sorry or errors",!/sorryAx|INTERNAL PANIC|(?:^|\n).*?(?:warning:|error:)/.test(raw["stages/"+name+"/stdout.bin"].body));}
  processes.push({name,process_record:raw["stages/"+name+"/process-result.json"].record,started_record:raw["stages/"+name+"/started.json"].record,elapsed_seconds:p.elapsed_seconds,timeout_seconds:p.timeout_seconds,aggregate_wall_seconds:p.aggregate_wall_seconds,cpu_remaining_seconds:p.cpu_remaining_seconds,status:p.status,raw_streams_complete:p.raw_streams_complete});return p;
 };
 const cp=process("compiler-before-native",[lean,"--version"],true);eq("Compiler original process equality",CB.process,cp);
 ck("Exact original before compiler observation",CB.phase==="before-native"&&CB.status==="EXACT_VERSION_PASSED"&&CB.version===S.runtime.expected_version&&CB.stderr_used_for_version===false);
 ck("Exact original compiler version output",raw["stages/compiler-before-native/stdout.bin"].body===S.runtime.expected_version+"\n");
 ck("Original compiler core SHA and timeout",CB.lean_identity.sha256===S.runtime.lean_sha256&&cp.timeout_seconds===30);
 const prefix=S.targets.slice(0,3),modules=prefix.map(t=>t.module),accepted={},endpoints=[],observations={};
 let previous=V.initial_context_records;
 const axioms=(body,expected,n)=>{
  const out={},re=/'([^'\r\n]+)' depends on axioms:\s*\[([^\]]*)\]/g;let end=0,m;
  while((m=re.exec(body))){ck(n+" no skipped stream text",body.slice(end,m.index).trim()==="");ck(n+" unique qualified endpoint",!Object.prototype.hasOwnProperty.call(out,m[1]));const a=m[2].trim()===""?[]:m[2].split(",").map(x=>x.trim());ck(n+" original allowed axiom subset",a.every(x=>S.allowed_axioms.includes(x))&&new Set(a).size===a.length);out[m[1]]=a.slice().sort();end=re.lastIndex;}
  ck(n+" complete stream consumed",body.slice(end).trim()==="");eq(n+" exact observation endpoints",ks(out),expected.slice().sort());return out;
 };
 for(let j=0;j<9;j++){
  const t=prefix[Math.floor(j/3)],kind=["compile","replay","audit"][j%3],n=names[j],r=parsed["stage-results/"+n+".json"],s=parsed["stage-inputs/"+n+".json"];
  ck(n+" source/module/status/classification",r.module===t.module&&s.module===t.module&&r.status==="PASS"&&r.kind===kind&&r.classification==="NEW_SOURCE"&&s.classification==="NEW_SOURCE");
  ck(n+" original no ledger/synthetic credit",r.canonical_replay_key===null&&r.ledger_written===false&&r.trace_synthesized===false&&r.mathematical_endpoint_credit===null&&s.new_mathematical_credit===null&&r.error===null);
  ck(n+" audit-only full interface count",s.full_interface_count===(kind==="audit"?t.endpoints.length:null));
  eq(n+" original input/before epoch",s.context_before,r.context_before);eq(n+" serial original context",r.context_before,previous);
  ctx(r.context_before,n+" before");ctx(r.context_after,n+" after");
  peq(n+" exact selected source",s.source,t.source);eq(n+" source fingerprint in original epoch",s.source,r.context_before[t.context_source]);
  eq(n+" only Foundation dependency",ks(r.direct_dependency_objects),[S.foundation.module]);
  eq(n+" dependency input/result epoch",s.direct_dependency_objects,r.direct_dependency_objects);
  eq(n+" immutable accepted Foundation object",r.direct_dependency_objects[S.foundation.module],V.parent_object_epoch[S.foundation.module]);
  for(const[k,v]of Object.entries(r.context_before))eq(n+" immutable prior file "+k,r.context_after[k],v);
  eq(n+" only permitted new object",ks(r.context_after).filter(k=>!Object.prototype.hasOwnProperty.call(r.context_before,k)),kind==="compile"?[t.context_object]:[]);
  ck(n+" exact files/objects",ks(r.context_after).length===15+Math.floor(j/3)&&ks(r.context_after).filter(k=>k.endsWith(".olean")).length===2+Math.floor(j/3));
  const cmd=kind==="replay"?[checker,"-v",t.module]:[lean,"-j1","-DautoImplicit=false","-DElab.async=false","-DwarningAsError=true","--root="+cwd,...(kind==="compile"?["-o",t.context_object,t.context_source]:[t.context_audit])];
  const p=process(n,cmd,true);eq(n+" complete original process embedded",r.process,p);eq(n+" stage command embedded",r.command,cmd);
  if(kind==="audit")ck(n+" exact audit60",p.timeout_seconds===60);
  const out=raw["stages/"+n+"/stdout.bin"].body;let obs=null;
  if(kind==="replay"){ck(n+" official replay trace exact",out==="replaying "+t.module+"\n");ck(n+" no invented replay axiom observation",r.observed_axioms===null);}
  else{obs=axioms(out,kind==="compile"?t.source_print_names:t.audit_axiom_endpoints,n);eq(n+" original observed map",r.observed_axioms,obs);}
  observations[n]=obs;
  const a=A.completed_stage_records[j];ck(n+" ordered attempt stage entry",a.name===n&&a.module===t.module&&a.kind===kind&&a.status==="PASS"&&a.classification==="NEW_SOURCE");peq(n+" attempt full original stage reference",a.record,raw["stage-results/"+n+".json"].record);
  previous=r.context_after;
 }
 eq("Exactly3 accepted modules in original attempt",ks(A.accepted_fresh_modules),modules.slice().sort());eq("Exactly3 present fresh objects",ks(A.present_fresh_objects),modules.slice().sort());
 for(let j=0;j<3;j++){
  const t=prefix[j],p=P.targets[j],a=A.accepted_fresh_modules[t.module],compile=names[j*3],replay=names[j*3+1],audit=names[j*3+2];
  const sb=auth(I.sources[t.source.git_blob],"source "+t.module,t.source.git_blob),ab=auth(I.sources[t.audit.git_blob],"audit "+t.module,t.audit.git_blob);
  peq(t.module+" literal source bytes",I.sources[t.source.git_blob].record,t.source);peq(t.module+" literal audit bytes",I.sources[t.audit.git_blob].record,t.audit);
  eq(t.module+" complete frozen types",t.full_statements,p.full_statements);eq(t.module+" frozen endpoints",t.endpoints,p.endpoints);
  eq(t.module+" original accepted types",a.full_statements,t.full_statements);eq(t.module+" original accepted endpoints",a.endpoints,t.endpoints);
  ck(t.module+" explicit standalone original status",a.status==="STANDALONE_EXACT_SOURCE_SAME_OBJECT_FULL_INTERFACE_ACCEPTED"&&a.ledger_written===false&&a.canonical_replay_key===null&&a.trace===null);
  peq(t.module+" accepted exact source",a.source,t.source);
  const object=parsed["stage-results/"+compile+".json"].context_after[t.context_object];
  for(const n of[replay,audit]){eq(t.module+" same object before "+n,parsed["stage-results/"+n+".json"].context_before[t.context_object],object);eq(t.module+" same object after "+n,parsed["stage-results/"+n+".json"].context_after[t.context_object],object);}
  eq(t.module+" accepted fingerprint",a.object,object);eq(t.module+" attempt present fingerprint",A.present_fresh_objects[t.module],object);eq(t.module+" completed prefix fingerprint",previous[t.context_object],object);
  ck(t.module+" observed full audit after same-object replay",a.observed_axioms_origin==="FULL_IMPORTED_AUDIT_AFTER_SAME_OBJECT_KERNEL_REPLAY");
  eq(t.module+" accepted axiom observation",a.observed_axioms,observations[audit]);
  ck(t.module+" full caller count and arity",a.full_audit_example_count===t.full_statements.length&&a.primary_explicit_arguments===t.primary_explicit_arguments&&a.supplemental_explicit_arguments===0&&a.supplemental_statements.length===0);
  eq(t.module+" literal source query tokens",[...sb.matchAll(/^\s*#print\s+axioms\s+(\S+)\s*$/gm)].map(m=>m[1]),t.source_query_tokens);
  eq(t.module+" complete qualified imported audit queries",[...ab.matchAll(/^\s*#print\s+axioms\s+(\S+)\s*$/gm)].map(m=>m[1]),t.audit_axiom_endpoints);
  eq(t.module+" literal direct imports",[...sb.matchAll(/^import\s+(\S+)\s*$/gm)].map(m=>m[1]),t.imports);
  ck(t.module+" audit imports selected module",ab.includes("import "+t.module+"\n"));
  ck(t.module+" no source or audit sorry/axiom declaration",!/\bsorry\b|\bsorryAx\b|^\s*axiom\s/m.test(sb+"\n"+ab));
  ck(t.module+" all full audit examples",(ab.match(/^\s*example(?:\s|$)/gm)||[]).length===t.full_statements.length);
  for(const f of t.full_statements){
   ck(f.endpoint+" public header byte-literal",sb.includes(f.public_header+f.header_delimiter));
   ck(f.endpoint+" full imported caller byte-literal",ab.includes(f.full_block));
   ck(f.endpoint+" complete exact caller",f.full_call.replace(/^@/,"")===f.endpoint+" "+f.argument_names.join(" "));
   ck(f.endpoint+" all explicit binders",f.explicit_arguments===f.argument_names.length&&f.arguments.length===f.explicit_arguments&&same(f.arguments.map(a=>a.name),f.argument_names));
   ck(f.endpoint+" resolved full endpoint and audit",f.full_call_resolved_endpoint===f.endpoint&&f.audit_git_blob===t.audit.git_blob);
   endpoints.push({module:t.module,endpoint:f.endpoint,explicit_arguments:f.explicit_arguments,public_header:f.public_header,full_header:f.full_header,full_call:f.full_call,return_type:f.return_type,source_record:pin(t.source),audit_record:pin(t.audit),object_record:pin(object),observed_axioms:observations[audit][f.endpoint]});
  }
  ck(t.module+" source query status and count truthful",a.source_axiom_query_count===t.source_print_names.length&&a.source_axiom_query_status===t.source_axiom_query_status);
  eq(t.module+" original source prints",a.source_print_observations,observations[compile]);
  if(j===2)ck("NG7 genuinely NOT_QUERIED, no axiom-free claim",a.source_axiom_query_status==="NOT_QUERIED"&&a.source_observed_axioms===null&&same(a.source_print_observations,{})&&raw["stages/"+compile+"/stdout.bin"].body==="");
  else{eq(t.module+" compile/imported full audit maps",observations[compile],observations[audit]);eq(t.module+" source observations retained",a.source_observed_axioms,observations[compile]);}
  accepted[t.module]={source:pin(t.source),audit:pin(t.audit),object:pin(object),object_fingerprint:object,endpoints:t.endpoints,full_explicit_arguments:t.primary_explicit_arguments,completed_stages:[compile,replay,audit],source_query_status:a.source_axiom_query_status,source_observed_axioms:a.source_observed_axioms,full_imported_audit_observed_axioms:a.observed_axioms};
 }
 ck("Exact3 modules7 full endpoints90 arguments9 stages",prefix.length===3&&endpoints.length===7&&endpoints.reduce((n,f)=>n+f.explicit_arguments,0)===90);
 const failed=parsed["stage-results/10-compile.json"],fi=parsed["stage-inputs/10-compile.json"],ft=S.targets[3];
 eq("Failed compile original pre-context",failed.context_before,previous);eq("Failed compile input pre-context",fi.context_before,previous);
 ck("Failed compile has original NULL post-context/process",failed.context_after===null&&failed.process===null&&failed.status==="FAILED"&&failed.kind==="compile"&&failed.module===ft.module);
 peq("Failed selected source exact",fi.source,ft.source);eq("Failed source fingerprint unchanged",fi.source,previous[ft.context_source]);
 const failedCommand=[lean,"-j1","-DautoImplicit=false","-DElab.async=false","-DwarningAsError=true","--root="+cwd,"-o",ft.context_object,ft.context_source],fp=process("10-compile",failedCommand,false);
 ck("Observed timeout rejection",fp.status==="FAILED"&&fp.timed_out===true&&fp.returncode===-9&&fp.raw_streams_complete===false);
 ck("Empty incomplete failed streams",raw["stages/10-compile/stdout.bin"].record.bytes===0&&raw["stages/10-compile/stderr.bin"].record.bytes===0);
 ck("Exact original timeout lexemes",lit(fp.elapsed_seconds)==="1163.761142829"&&lit(fp.timeout_seconds)==="1163.7522657279999"&&lit(fp.aggregate_wall_seconds)==="1200.008947032");
 ck("No failed object or theorem credit",!A.accepted_fresh_modules[ft.module]&&!A.present_fresh_objects[ft.module]&&!previous[ft.context_object]&&failed.observed_axioms===null&&failed.mathematical_endpoint_credit===null);
 ck("Exact failed ordered attempt entry",A.completed_stage_records.length===10&&A.completed_stage_records[9].name==="10-compile"&&A.completed_stage_records[9].status==="FAILED");
 peq("Failed stage original reference",A.completed_stage_records[9].record,raw["stage-results/10-compile.json"].record);eq("Original batch rejection message",A.failure,{message:"Native stage rejected: 10-compile",type:"RuntimeError"});eq("Original inner process rejection message",failed.error,{message:"Native process failed; exact raw/partial streams are retained: 10-compile",type:"RuntimeError"});
 const omitted=S.targets.slice(3).flatMap(t=>[t.context_source,t.context_audit]).sort();
 ck("Exactly6 existing pending text omissions",omitted.length===6&&new Set(omitted).size===6&&omitted.every(k=>Object.prototype.hasOwnProperty.call(previous,k)));
 const retained=Object.fromEntries(Object.entries(previous).filter(([k])=>!omitted.includes(k))),retainedPaths=[S.foundation.context_source,S.foundation.context_object,...prefix.flatMap(t=>[t.context_source,t.context_audit,t.context_object])].sort();
 eq("Exact derived accepted11 paths",ks(retained),retainedPaths);ck("Derived exact4 objects",ks(retained).filter(k=>k.endsWith(".olean")).length===4);
 for(const k of ks(retained))eq("Derived original full fingerprint "+k,retained[k],previous[k]);
 ck("Original stage09 stays17 files4 objects",ks(previous).length===17&&ks(previous).filter(k=>k.endsWith(".olean")).length===4);
 const costs=A.native_costs;
 ck("Exact whole-attempt cost lexemes",lit(costs.current_wall_seconds)==="1200.017829201"&&lit(costs.current_measured_child_cpu_seconds)==="1172.3779299999999");
 ck("Prior and cap measurement distinction",costs.prior_wall_seconds===0&&costs.prior_cpu_seconds===0&&costs.wall_cap_seconds===1200&&costs.cpu_cap_seconds===1200);
 ck("Wall group exhausted after timeout",cmp(costs.current_wall_seconds,1200)>0&&cmp(costs.current_wall_seconds,fp.aggregate_wall_seconds)>=0&&cmp(costs.current_measured_child_cpu_seconds,1200)<0);
 ck("Completed prefix audit inside original1200 group",cmp(parsed["stages/09-audit/process-result.json"].aggregate_wall_seconds,1200)<0);
 ck("Conservative exact ceilings1201/1173",ceil(costs.current_wall_seconds)==="1201"&&ceil(costs.current_measured_child_cpu_seconds)==="1173");

 const R=E.run,J=E.jobs,AR=E.artifacts;
 ck("Terminal run failure original",R.id===ex.run_id&&R.head_sha===ex.source_commit&&R.run_attempt===ex.attempt&&R.status==="completed"&&R.conclusion==="failure");
 ck("One terminal job original",J.total_count===1&&J.jobs.length===1);const job=J.jobs[0];
 ck("Terminal job exact execution",job.id===ex.job_id&&job.run_id===ex.run_id&&job.head_sha===ex.source_commit&&job.status==="completed"&&job.conclusion==="failure");
 for(const[n,c]of[[3,"success"],[4,"failure"],[5,"success"],[6,"success"],[7,"success"],[8,"success"]])ck("Original step "+n+" "+c,job.steps.find(s=>s.number===n)?.conclusion===c);
 peq("Outer exact terminal job original",OI.terminal_jobs.record,I.evidence.jobs.record);ck("Outer job bytes exact",OI.terminal_jobs.body===I.evidence.jobs.body);
 peq("Outer exact artifact metadata original",OI.artifacts_metadata_original.record,I.evidence.artifacts.record);
 const activation=doc(OI.activation,"current activation"),sourceApproval=doc(OI.root_source_review,"current Root source approval"),clearance=doc(OI.fresh_clearance,"current Root clearance");
 ck("Activation source/base exact",activation.base_commit===ex.base_commit&&activation.controller_git_blob===pin(OI.fixed.host_source.record).computed_git_blob&&activation.spec_git_blob===pin(OI.fixed.host_spec.record).computed_git_blob&&activation.workflow_git_blob===pin(OI.fixed.host_workflow.record).computed_git_blob);
 ck("Activation Root review/clearance exact",activation.root_host_review===pin(OI.root_source_review.record).computed_git_blob&&activation.fresh_carrier_clearance===pin(OI.fresh_clearance.record).computed_git_blob&&activation.root_host_review===X.host_source_review&&clearance.base_commit===ex.base_commit);
 ck("Exact two-path current activation",OI.activation_delta.source_commit===ex.source_commit&&OI.activation_delta.parents.length===1&&OI.activation_delta.parents[0]===ex.base_commit&&OI.activation_delta.changes.length===2);
 const markers={},mp={source_marker:"FOUNDATION177_SOURCE",custody_marker:"FOUNDATION177_CUSTODY",host_failure_marker:"FOUNDATION177_HOST_FAILURE",native_attempt_marker:"FOUNDATION177_RELAXED_WITNESS_ATTEMPT",optional_compact_marker:"FOUNDATION177_REUSABLE_COMPACT"},loglines=E.log.split(/\r?\n/);
 for(const[k,p]of Object.entries(mp)){const w=OR[k];ck(k+" complete original payload",w&&typeof w.raw==="string");peq(k+" exact payload identity",U.rawIdentity(U.utf8Encode(w.raw,33554432)),w.record);ck(k+" unique literal originalLOG occurrence",loglines.filter(l=>l.endsWith(p+" "+w.raw)).length===1);const v=U.parseLosslessJSON(w.raw).value;eq(k+" original JSON equality",v,w.value);markers[k]=v;}
 const sm=markers.source_marker,cm=markers.custody_marker,om=markers.optional_compact_marker;
 ck("Original source preflight exact fullscope",sm.status==="EXACT_SOURCE_GATE_PASSED"&&sm.source_commit===ex.source_commit&&sm.selected_files===47&&sm.full_endpoints===12&&sm.explicit_arguments===177&&sm.new_source_compiles===6&&sm.same_object_replays===6&&sm.full_audits===6&&sm.provider_requests===0&&sm.accepted_dependency_native_runs===0);
 ck("Original primary complete-custody observation",cm.status==="COMPLETE_OUTPUT_INVENTORY"&&cm.files===695&&cm.custody_errors===0&&cm.unverified_files===0&&cm.fallback_upload_paths.length===0&&cm.whole_current403_verified===true&&cm.exact_runtime_archive_verified===true);
 eq("Original current parent single-intake counts",cm.request_counts,{current_job_metadata_requests:1,parent_archive_endpoint_requests:1,parent_storage_transfers:1});
 ck("Custody does not claim failed-batch admission",cm.native_acceptance===false&&cm.parent_target_native_admission===false);
 ck("Created/usable compact original observation",om.created===true&&om.usable_compact===true&&om.failure===null&&om.status==="CREATED_EXACT_REUSABLE_COMPACT_PENDING_ARTIFACT_METADATA");
 ck("Compact actual execution string fields",om.source_commit===ex.source_commit&&om.run_id===String(ex.run_id)&&om.attempt===String(ex.attempt));
 ck("Compact reported exact selection and cap",om.selected_files===692&&om.selected_payload_bytes===634283643&&om.whole_parent_members_selected===0&&om.archive_record.bytes===634716605&&om.archive_record.bytes<=2147483648);
 eq("Compact selected completed modules exactly",om.selected_completed_prefix_modules,modules.slice().sort());
 ck("Compact no theorem credit or altered native outcome",om.native_verdict_changed===false&&om.new_mathematical_credit===0&&om.current_artifact_metadata_binding_pending===true);
 peq("Compact/primary original binding join",om.primary_binding_record,cm.binding_record);peq("Compact/primary retirement observation join",om.runtime_retirement_record,cm.observed_runtime_retirement);
 const RA=doc(I.runtime_authority,"Root runtime-only authority","d5859cc839e912ab66d96e0088408d56180ffa9d");
 ck("Runtime-only authority scope",RA.status==="ROOT_OBSERVED_USABLE_FOUNDATION177_COMPACT_RUNTIME_ONLY"&&RA.parent_native_adoption_record===null&&RA.qualification.only_runtime_and_existing_foundation_authorized===true&&RA.qualification.parent_native_admission_required===false);
 for(const[k,v]of Object.entries(ex))eq("Runtime-only actual execution "+k,RA.execution[k],v);
 ck("Runtime-only preserves native failure",RA.execution.terminal_conclusion==="failure");
 peq("Runtime Root actual custody record",RA.root_custody_review_record,I.evidence.outer_result.record);peq("Runtime originalLOG record",RA.original_job_log_record,I.evidence.log.record);peq("Runtime jobs record",RA.terminal_jobs_record,I.evidence.jobs.record);peq("Runtime artifacts record",RA.artifact_metadata_record,I.evidence.artifacts.record);
 eq("Runtime full original compact observation",RA.compact_marker_observation,om);
 for(const[a,b]of[["creation_record","creation_record"],["inner_archive_record","archive_record"],["compact_binding_record","compact_binding_record"],["primary_binding_record","primary_binding_record"],["runtime_retirement_record","runtime_retirement_record"]])peq("Runtime record join "+a,RA[a],om[b]);
 ck("Exactly two current observed artifacts",AR.total_count===2&&AR.artifacts.length===2);
 for(const[label,a]of[["primary",RA.primary_artifact],["compact",RA.compact_artifact]]){const rows=AR.artifacts.filter(x=>x.id===a.id);ck(label+" unique metadata row",rows.length===1);const m=rows[0];ck(label+" exact name/bytes/digest",m.name===a.name&&m.size_in_bytes===a.bytes&&m.digest==="sha256:"+a.sha256&&m.expired===false);ck(label+" exact source/run metadata",m.workflow_run.id===ex.run_id&&m.workflow_run.head_sha===ex.source_commit);}
 ck("Wrapper and inner ZIP remain distinct",RA.compact_artifact.bytes===634719345&&RA.compact_artifact.sha256==="fd4dbcb1814da695263cb95f59b4f74372d76a8896c28eb246d10902e124ec89"&&RA.compact_artifact.bytes!==RA.inner_archive_record.bytes);
 for(const k of["archive_body_held","compact_binding_body_held","creation_body_held"])ck("Runtime unheld payload qualification "+k,RA.qualification[k]===false);
 ck("Future first intake authentication remains required",RA.qualification.physical_wrapper_and_inner_payloads_require_first_intake_authentication===true&&RA.qualification.reported_usable_compact_observation_only===true&&RA.qualification.current_intake_requests===0);
 ck("No member-bijection or archive-byte claim by existing outer",OR.optional_compact_observation.archive_body_held===false&&OR.optional_compact_observation.creation_body_held===false&&OR.optional_compact_observation.compact_binding_body_held===false&&OR.optional_compact_observation.member_bijection_checked_by_this_reader===false);
 ck("Saved-data-only independent operations",I.operations.root_actual_readers_reexecuted===0&&I.operations.framed_decoders_reexecuted===0&&I.operations.native_processes===0&&I.operations.synthetic_observed_fixtures===0&&I.operations.original_log_requests===0&&I.operations.current_or_historical_archive_requests===0&&I.operations.ref_mutations===0);
 return {
  schema:"p196-actual408-completed-prefix-independent-result-v1",
  status:"PASS_INDEPENDENT_COMPLETED_PREFIX_THREE_MODULES_SEVEN_FULL_ENDPOINTS_90_ARGUMENTS_PENDING_ROOT_ADMISSION",
  execution:ex,whole_native_outcome:"FAILED_NO_FULL_177_RELAXED_WITNESS_ACCEPTANCE",full_component_admission:false,
  scope:{new_modules:3,full_endpoints:7,explicit_arguments:90,successful_native_stages:9,observed_attempted_stages:10,native_original_files:67,separate_host_originals:2},
  accepted_modules:accepted,full_endpoints:endpoints,successful_stage_processes:processes.filter(p=>p.name!=="10-compile"),
  completed_prefix_epoch:{record:raw["stage-results/09-audit.json"].record,context:previous,files:17,objects:4},
  derived_accepted_context:{origin:"EXACT_SUBSET_OF_ORIGINAL_STAGE09_AFTER_CONTEXT",omitted_pending_source_audit_paths:omitted,context:retained,files:11,objects:4,original_epoch_unmodified:true,physical_copy_performed:false},
  original_failure:{stage:"10-compile",stage_result_record:raw["stage-results/10-compile.json"].record,process_record:raw["stages/10-compile/process-result.json"].record,timed_out:true,returncode:-9,raw_streams_complete:false,stdout_bytes:0,stderr_bytes:0,elapsed_seconds:fp.elapsed_seconds,aggregate_wall_seconds:fp.aggregate_wall_seconds,context_after:null,object_accepted:false,mathematical_error_inferred:false},
  whole_group_costs:{original_attempt_record:raw["attempt-result.json"].record,current_wall_seconds:costs.current_wall_seconds,current_measured_child_cpu_seconds:costs.current_measured_child_cpu_seconds,prior:S.prior_native_costs,caps:S.native_group_caps,conservative_ceilings:{wall_seconds:"1201",cpu_seconds:"1173"},ceilings_are_measurements:false,wall_budget_exhausted:true,remaining_wall_budget_authorized:0,budget_reset_or_cap_increase_authorized:false},
  compiler_qualification:{before_original_present:true,before_original_record:raw["compiler-before-native.json"].record,after_original_present:false,missing_after_not_synthesized:true,scoped_completed_prefix_only:true,full_six_success_gate_weakened:false},
  runtime_custody_verdict:{status:"PASS_INDEPENDENT_REPORTED_USABLE_COMPACT_RUNTIME_AND_EXISTING_FOUNDATION_ONLY",root_runtime_authority_record:I.runtime_authority.record,primary_artifact:RA.primary_artifact,compact_artifact:RA.compact_artifact,creation_record:RA.creation_record,inner_archive_record:RA.inner_archive_record,compact_binding_record:RA.compact_binding_record,primary_binding_record:RA.primary_binding_record,runtime_retirement_record:RA.runtime_retirement_record,primary_payload_files_reported:695,compact_selected_files_reported:692,compact_selected_payload_bytes_reported:634283643,parent_native_outcome:"failure",archive_payloads_held:false,member_bijection_verified_by_peer:false,physical_wrapper_inner_zip_binding_runtime_authentication_required_on_first_intake:true,proof_credit_from_runtime_custody:0,foundation_pair:S.foundation_context,runtime:S.runtime},
  original_records:Object.fromEntries(Object.entries(raw).map(([k,v])=>[k,v.record])),separate_original_records:Object.fromEntries(Object.entries(separate).map(([k,v])=>[k,v.record])),
  lossless_original_number_tokens:numbers,missing_full_success_members:missing,independence_disclosure:I.authorship_disclosure,
  operations:{selected_checker_invocations:1,total_independent_checker_attempts:4,prior_actual_reader_invocations:0,framed_decoder_invocations:0,native_processes:0,synthetic_fixture_invocations:0,original_provider_requests:0,archive_requests:0,ref_mutations:0},
  qualified_limitations:["Binary project objects and all current archives remain artifact-only. This review authenticates saved original records and observations, not unheld payloads.","No endpoints from modules4-6 or the failed compile are admitted.","The full six-module batch failed; the original final compiler observation and full acceptance are absent.","The effective1200 wall group is exhausted; no renewed native budget is granted.","Runtime-only custody can support a separately reviewed first intake without requiring prefix theorem admission."],
  checks,check_count:checks.length
 };
}

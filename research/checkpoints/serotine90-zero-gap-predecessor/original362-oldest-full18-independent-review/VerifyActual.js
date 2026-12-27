function reviewOriginal362OldestCompletion(I,U){
 const checks=[];
 const require=(v,m)=>{if(!v)throw Error("Independent original362: "+m);checks.push(m);};
 const eq=(a,b)=>U.equalLosslessValues(a,b);
 const same=(a,b,m)=>require(eq(a,b),m);
 const keys=(a,b,m)=>same(Object.keys(a).sort(),[...b].sort(),m);
 const pin=r=>{require(r&&Number.isSafeInteger(r.bytes)&&r.bytes>=0&&/^[0-9a-f]{64}$/.test(r.sha256),"Complete byte record");const g=r.git_blob||r.computed_git_blob;require(/^[0-9a-f]{40}$/.test(g)&&(!r.git_blob||!r.computed_git_blob||r.git_blob===r.computed_git_blob),"Consistent Git identity");return{bytes:r.bytes,computed_git_blob:g,sha256:r.sha256};};
 const identity=b=>U.rawIdentity(b);
 const rawText=x=>U.utf8Encode(x,U.LIMITS.logical_record_bytes);
 const bound=(a,b,m)=>{U.assertIdentity(pin(a),pin(b),m);checks.push(m);};
 const wrapper=(x,label,lossless=false)=>{require(x&&typeof x.body==="string",label+" complete body");bound(identity(rawText(x.body)),x.record,label+" raw identity");return lossless?U.parseLosslessJSON(x.body).value:JSON.parse(x.body);};
 const lex=x=>{if(typeof x==="number"){require(Number.isSafeInteger(x)&&!Object.is(x,-0),"Unrounded integer number");return String(x);}require(x&&typeof x.source==="string"&&typeof x[U.NUMBER_TAG]==="string","Lossless numeric token");return x.source;};
 const ratio=x=>{const t=lex(x),m=/^(-?)(\d+)(?:\.(\d+))?(?:[eE]([+-]?\d+))?$/.exec(t);require(m&&t.length<=128,"Bounded exact decimal");let n=BigInt(m[2]+(m[3]||""));if(m[1])n=-n;const e=Number(m[4]||0)-(m[3]||"").length;require(Math.abs(e)<=128,"Bounded decimal exponent");return e>=0?[n*10n**BigInt(e),1n]:[n,10n**BigInt(-e)];};
 const compare=(a,b)=>{const x=ratio(a),y=ratio(b),d=x[0]*y[1]-y[0]*x[1];return d<0n?-1:d>0n?1:0;};
 const fingerprint=(r,label,max=536870912)=>{keys(r,["bytes","sha256","git_blob","device","inode","mode","size","mtime_ns","ctime_ns","links"],label+" full epoch fields");pin(r);require(r.bytes===r.size&&r.bytes<=max&&Number.isSafeInteger(r.mode)&&(r.mode&0o170000)===0o100000,label+" regular exact size");for(const k of["device","inode","mtime_ns","ctime_ns","links"])require(/^\d+$/.test(lex(r[k])),label+" lossless "+k);};
 const nativePin=r=>{const p=pin(r);return{bytes:p.bytes,sha256:p.sha256,git_blob:p.computed_git_blob};};
 const decodeEmbedded=(item,expected,label)=>{
   bound(item.record,expected,label+" declared identity");let b;
   if(Object.hasOwn(item,"base64")){require(!Object.hasOwn(item,"parts"),label+" one transport");b=U.decodeCanonicalBase64(item.base64);}
   else{require(Array.isArray(item.parts),label+" complete parts");b=new Uint8Array(expected.bytes);let at=0;for(const part of item.parts){require(part.offset===at,label+" contiguous part");const piece=U.decodeCanonicalBase64(part.base64);bound(identity(piece),part.record,label+" exact part");require(piece.length>0&&piece.length<=32768&&at+piece.length<=b.length,label+" bounded part");b.set(piece,at);at+=piece.length;}require(at===b.length,label+" complete total");}
   bound(identity(b),expected,label+" complete original bytes");return b;
 };
 require(I.schema==="p196-original362-oldest-full18-independent-actual-input-v1","Exact independent actual input schema");
 bound(identity(rawText(I.utility.body)),I.utility.record,"Literal byte utility");
 for(const [k,x]of Object.entries(I.source_authority))bound(identity(rawText(x.body)),x.record,"Fixed source authority "+k);
 const NI=wrapper(I.originals.native_input,"Root native actual input"),NR=wrapper(I.originals.native_result,"Root native actual result"),
 HI=wrapper(I.originals.host_input,"Root outer actual input"),HR=wrapper(I.originals.host_result,"Root outer actual result");
 const fixedPins={native_input:"369552480bcc3e5585a0207144af9bdc8c040dc9",native_result:"ee95216539ded665464232daec2faed8b03875ab",host_input:"976d4f762c9039340bb0e7e0d94c25a819731e3e",host_result:"cd82882fe84ecf36401b145d5f67c4a74f135808"};
 for(const [k,g]of Object.entries(fixedPins))require(pin(I.originals[k].record).computed_git_blob===g,"Exact Root-supplied "+k);
 require(pin(I.source_authority.index.record).computed_git_blob==="74e28c11c2bee8be1443590690b904832d4f575c","Independent source peer287 pinned");
 require(pin(I.source_authority.native_verifier.record).computed_git_blob==="8ee6ee513ccfdb400e4a9c3b5ef9f1a05173fe9f"&&pin(I.source_authority.outer_verifier.record).computed_git_blob==="98372479cfd2267eff80c64081c22a6b52fd7ac5","Reviewed author functions held without invocation");
 const e=NI.external_expected,execution={source_commit:"b8e77bc94d7a58942edf8ff66046d86feb5cba95",base_commit:"4eaf785e427a71e05d4cbab10458183a0bb9c3bc",run_id:52097674970,job_id:161091030492,attempt:1};
 same(I.expected_execution,{...execution,terminal_outcome:"SUCCESS"},"Exact observed362 execution");
 for(const [k,v]of Object.entries(execution)){same(e[k],v,"Native external execution "+k);same(NR.execution[k],v,"Native result execution "+k);same(HI.execution[k],v,"Host input execution "+k);same(HR.execution[k],v,"Host result execution "+k);}
 require(e.terminal_outcome==="SUCCESS"&&HI.execution.terminal_outcome==="SUCCESS"&&HR.execution.terminal_outcome==="SUCCESS","Actual terminal success consistently bound");
 require(NR.status==="MATCHED_OLDEST_FULL18_AUDIT_ONLY_ORIGINALS_PENDING_ROOT_HOST_ADMISSION"&&NR.candidate_completed_endpoint_count===1&&NR.check_groups===7&&NR.checks.length===7&&NR.root_full18_admission===false,"Root native result is one qualified full18 candidate");
 require(HR.status==="PASS_GENUINE_CURRENT_OLDEST_AUDIT_HOST_OUTPUT_BOUNDARY_NATIVE_ADMISSION_PENDING"&&HR.check_count===78&&HR.checks.length===78&&HR.native_admission===false,"Root host78 establishes outer boundary only");
 require(e.host_actual_output_review===pin(I.originals.host_result.record).computed_git_blob,"Native input bound to genuine host result");
 const scope=wrapper(NI.fixed_scope,"Pinned native scope",true),hs=wrapper(NI.fixed_host_spec,"Pinned host scope",true);
 require(pin(NI.fixed_scope.record).computed_git_blob==="164b834247ad4e7163eb16ce0d80c6c763670dd0"&&pin(NI.fixed_host_spec.record).computed_git_blob==="a9e8247264858468b771513e954f2660f15f9950","Exact reviewed scope pins");
 const row=scope.targets[0],prior=scope.original356,endpoint=row.endpoints[0];
 require(scope.targets.length===1&&row.full_statements.length===1&&row.full_statements[0].explicit_arguments===18&&scope.counts.source_compiles===0&&scope.counts.same_object_replays===0&&scope.counts.new_object_files===0,"One existing full18 endpoint, zero compile/replay/new object");
 require(row.source.git_blob==="9a4afcdee918bf435a4b7f03c88b5c27d1ff2167"&&row.audit.git_blob==="6ddfbd6fa6c44aaef4e22f26887d9a8a6e1237ea"&&prior.compiled_replayed_object.git_blob==="3840a85245f47c491d7218bfc60d121015e8277a","Exact old source/object and corrected audit");
 same(scope.native_group_caps,{wall_seconds:1200,cpu_seconds:1200},"Original cumulative1200 limits");same(scope.prior_native_costs,{wall_seconds:1000,cpu_seconds:894},"Prior costs charged once");
 const authority=wrapper(NI.historical_authority.root,"Historical authored Root356"),peer=wrapper(NI.historical_authority.peer,"Historical authored peer356");
 require(pin(NI.historical_authority.root.record).computed_git_blob==="86b414d686f7201720f2277c8a6e2da1998b8ef0"&&pin(NI.historical_authority.peer.record).computed_git_blob==="7714a8420c5842cbae920e18a913a8d61069045b","Final historical authorities fixed");
 same(authority.execution,{...prior.execution,terminal_outcome:"FAILURE"},"Original Root terminal failure preserved");same(peer.execution,authority.execution,"Original peer terminal failure preserved");
 require(authority.provisional_oldest.full_endpoint_admitted===false&&peer.oldest.full_endpoint_admitted===false&&peer.oldest.compile_and_kernel_replay_passed===true,"Oldest was compile/replay passed and audit pending");
 const oldBytes={},old={},oldRecords={};
 keys(NI.historical_original356,scope.original_files.map(x=>x.member),"All64 exact historical member names");
 for(const f of scope.original_files){const b=decodeEmbedded(NI.historical_original356[f.member],f.record,"Historical "+f.member);oldBytes[f.member]=b;oldRecords[f.member]=identity(b);if(f.member.endsWith(".json"))old[f.member]=U.parseLosslessJSON(U.utf8Decode(b)).value;}
 require(Object.keys(oldBytes).length===64&&Object.values(oldBytes).reduce((n,b)=>n+b.length,0)===1400938,"Original64 full byte total preserved");
 const oldAttempt=old["attempt-result.json"],oc=old["stage-results/07-compile.json"],or=old["stage-results/08-replay.json"],of=old["stage-results/09-audit.json"];
 require(oldAttempt.status==="FAILED_NO_FULL_THREE_MODULE_ACCEPTANCE"&&oldAttempt.last_started_stage==="09-audit"&&!Object.hasOwn(oldAttempt.accepted_fresh_modules,row.module),"No historical whole-batch or Oldest audit admission");
 for(const [k,v]of Object.entries(prior.execution))same(oldAttempt[k],v,"Original attempt execution "+k);
 same(oldAttempt.completed_stage_records.map(x=>[x.name,x.status]),["01-compile","02-replay","03-audit","04-compile","05-replay","06-audit","07-compile","08-replay","09-audit"].map((n,i)=>[n,i===8?"FAILED":"PASS"]),"Original eight-pass then failed-audit disposition");
 for(const ref of oldAttempt.completed_stage_records)bound(ref.record,oldRecords["stage-results/"+ref.name+".json"],"Original stage reference "+ref.name);
 for(const [name,kind,r]of [["07-compile","compile",oc],["08-replay","replay",or]]){
   const p=old["stages/"+name+"/process-result.json"],st=old["stages/"+name+"/started.json"],si=old["stage-inputs/"+name+".json"];
   require(r.status==="PASS"&&r.module===row.module&&r.kind===kind&&r.error===null&&r.classification==="NEW_SOURCE","Original completed "+name);
   same(r.process,p,"Original separate process "+name);same(si.context_before,r.context_before,"Original input epoch "+name);
   require(p.status==="PASS"&&p.returncode===0&&p.timed_out===false&&p.raw_streams_complete===true&&p.warning_seen===false&&p.stream_limit_exceeded===false&&p.residual_group_after_leader_exit===false&&p.cleanup_error===null&&p.failure===null&&p.interrupted_signal===null,"Original clean process "+name);
   for(const k of Object.keys(st))if(!["schema","status"].includes(k))same(st[k],p[k],"Original start/result "+name+" "+k);
   for(const stream of ["stdout","stderr"])bound(p[stream],oldRecords["stages/"+name+"/"+stream+".bin"],"Original "+name+" "+stream);
   same(r.command,p.command,"Original process command "+name);
   require(r.canonical_replay_key===null&&r.ledger_written===false&&r.trace_synthesized===false,"Original no fabricated ledger "+name);
 }
 same(oc.command.slice(-3),["-o",row.context_object,row.context_source],"Original source compile output and source");
 same(oc.command.slice(1,5),["-j1","-DautoImplicit=false","-DElab.async=false","-DwarningAsError=true"],"Original strict source options");
 same(or.command.slice(-2),["-v",row.module],"Original official same-object replay");
 same(oc.context_after,or.context_before,"Original compile/replay full epoch");same(or.context_before,or.context_after,"Original replay preserves full epoch");same(or.context_after,of.context_before,"Original failed audit before epoch");
 keys(oc.context_after,[...Object.keys(oc.context_before),row.context_object],"Only original new object appended");
 for(const k of Object.keys(oc.context_before))same(oc.context_before[k],oc.context_after[k],"Original compile retained "+k);
 const originalEpoch=or.context_after;
 require(Object.keys(originalEpoch).length===89&&Object.keys(originalEpoch).filter(x=>x.endsWith(".olean")).length===34,"Original provisional34/89");
 for(const [name,r]of Object.entries(scope.original_context_projection))bound(originalEpoch[name],r,"Original byte projection "+name);
 bound(originalEpoch[row.context_object],prior.compiled_replayed_object,"Original14MB compiled object");bound(originalEpoch[row.context_source],row.source,"Original full18 source");bound(originalEpoch[row.context_audit],prior.failed_audit,"Original rejected audit");
 require(of.status==="FAILED"&&of.process===null&&of.context_after===null&&of.observed_axioms===null&&old["stages/09-audit/process-result.json"].returncode===1,"Failed09 NULL evidence preserved");
 require(!Object.hasOwn(old,"compiler-after-native.json")&&!Object.hasOwn(old,"original18-remaining3-acceptance.json"),"No fabricated historical completion");
 function axioms(bytesA,bytesB,label){
   const text=U.utf8Decode(bytesA)+"\n"+U.utf8Decode(bytesB),found=[];
   for(const m of text.matchAll(/'([^']+)' depends on axioms:\s*\[([^\]]*)\]/g))found.push([m[1],m[2].split(",").map(x=>x.trim()).filter(Boolean)]);
   for(const m of text.matchAll(/'([^']+)' does not depend on any axioms/g))found.push([m[1],[]]);
   require(found.length===1&&found[0][0]===endpoint&&new Set(found[0][1]).size===found[0][1].length&&found[0][1].every(x=>scope.allowed_axioms.includes(x)),label+" one exact allowed observation");
   return{[endpoint]:found[0][1].slice().sort()};
 }
 const oldAxioms=axioms(oldBytes["stages/07-compile/stdout.bin"],oldBytes["stages/07-compile/stderr.bin"],"Original07");
 same(oldAxioms,oc.observed_axioms,"Original raw source axioms");same(oldAxioms,prior.compile_observed_axioms,"Scope original compile observations");require(or.observed_axioms===null,"Official replay does not invent printed axioms");
 const oldCosts=oldAttempt.retry_cumulative_costs;
 same(oldCosts.conservative_prior_debit,prior.previous_debit,"Prior352 charge remains included once");
 for(const [k,v]of Object.entries(prior.observed_cost_decimal_literals))require(lex(oldCosts[k])===v,"Exact original cost lexeme "+k);
 for(const [k,n]of [["cumulative_charged_wall_seconds",1000],["cumulative_charged_cpu_seconds",894]]){const [a,b]=ratio(oldCosts[k]);require((a+b-1n)/b===BigInt(n),"Exact prior upward ceiling "+k);}
 const LOG=HI.original_log;
 bound(identity(rawText(LOG.body)),LOG.record,"Whole saved original362 LOG identity only, no frame decoding");bound(LOG.record,I.expected_original_log,"Exact one Root-supplied original LOG");bound(HR.original_log,LOG.record,"Host result LOG");bound(e.original_job_log_record,LOG.record,"Native input LOG");bound(NR.original_log,LOG.record,"Native result LOG");
 const ND=wrapper(HI.native_decoder,"Saved native19 decoder result"),BD=wrapper(HI.binding_decoder,"Saved two-binding decoder result");
 bound(e.decoder_record,HI.native_decoder.record,"Native decoder record joined");bound(e.binding_decoder_record,HI.binding_decoder.record,"Binding decoder record joined");
 bound(ND.original_log,LOG.record,"Native decoder original LOG");bound(BD.original_log,LOG.record,"Binding decoder original LOG");
 require(ND.status==="COMPLETE_HASH_JOINED_EXPORTED_MEMBERS"&&ND.files.length===19&&ND.errors.length===0&&ND.missing_members.length===0&&ND.incomplete_transfers.length===0,"Complete genuine native19 framing result reused");
 require(BD.status==="BOTH_ORIGINAL_BINDINGS_COMPLETE"&&BD.files.length===2&&BD.incomplete.length===0&&BD.native31_files_added===0,"Both separately decoded binding originals reused");
 const BC=JSON.parse(I.source_authority.native_contract.body),expected=BC.native_raw.success_members;
 keys(NI.raw_files,expected,"Exact current19 member names");keys(e.raw_file_records,expected,"Exact externally pinned current19 names");
 same(ND.files.map(x=>x.member).sort(),expected.slice().sort(),"Decoded native19 names match current input");
 const raw={},now={},records={};
 for(const name of expected){
   const b=decodeEmbedded(NI.raw_files[name],e.raw_file_records[name],"Current "+name);raw[name]=b;records[name]=identity(b);
   const df=ND.files.find(x=>x.member===name);bound(df.record,records[name],"Saved decoder original "+name);
   require(df.base64===U.encodeCanonicalBase64(b),"Saved decoded bytes equal native input "+name);
   if(name.endsWith(".json"))now[name]=U.parseLosslessJSON(U.utf8Decode(b)).value;
   bound(NR.original_file_records[name],records[name],"Root result original "+name);
 }
 require(Object.keys(raw).length===19&&Object.values(raw).reduce((n,b)=>n+b.length,0)===512982&&ND.raw_bytes===512982,"Complete current19 byte total512982");
 const b0=wrapper(e.root_component_binding,"Current component binding",true),b1=wrapper(e.effective_component_binding,"Materialized component binding",true);
 require(e.root_component_binding.body===e.effective_component_binding.body,"Both original current bindings literally identical");
 same(b0,b1,"Both binding complete values");
 for(const [member,wrap]of [["receipts/current-component-binding.json",e.root_component_binding],["receipts/materialized-component-binding.json",e.effective_component_binding]]){
   const d=BD.files.find(x=>x.member===member);require(d&&d.body===wrap.body,"Saved original binding text "+member);bound(d.record,wrap.record,"Saved original binding identity "+member);
 }
 const report=BD.reports[0]?.report;
 require(BD.reports.length===1&&report.status==="ALL_TWO_ORIGINAL_BINDINGS_EXPORTED"&&report.native_raw_members_added===0&&report.missing_originals.length===0&&report.export_errors.length===0,"Actual separate-binding export complete");
 for(const k of ["original_bytes_rewritten","missing_originals_synthesized","provider_requests","native_processes"])require(report[k]===0,"No binding-export extra action "+k);
 for(const [k,v]of Object.entries(execution))same(b0[k],v,"Binding actual execution "+k);
 require(b0.state==="ROOT_BOUND_AUTHENTICATED_CURRENT356_AUDIT_ONLY"&&b0.supplier_mode==="RESTORE34_CURRENT356_RUN_ONLY_CORRECTED_FULL18_AUDIT"&&b0.parent_artifact_id===17969286790,"Exact audit-only direct-root activation");
 same(b0.parent_execution,prior.execution,"Current binding preserves original356 tuple");same(b0.parent_archive_record,prior.archive_record,"Current binding exact whole356 archive");
 bound(b0.parent_root_admission_record,NI.historical_authority.root.record,"Binding historical Root authority");bound(b0.parent_independent_review_record,NI.historical_authority.peer.record,"Binding historical peer authority");
 require(b0.root_input_review===e.host_source_review&&b0.provider_requests_by_component===0&&b0.accepted_native_reruns===0,"Root source review and no rerun authority");
 const activation=wrapper(HI.activation,"Original current host activation"),jobs=wrapper(HI.terminal_jobs,"Original terminal jobs"),j=jobs.jobs.find(x=>x.id===execution.job_id);
 require(jobs.total_count===1&&j&&j.status==="completed"&&j.conclusion==="success"&&j.head_sha===execution.source_commit&&j.run_id===execution.run_id&&j.run_attempt===1,"Sole actual terminal successful job");
 for(const n of [2,3,4,5,6])require(j.steps.some(s=>s.number===n&&s.status==="completed"&&s.conclusion==="success"),"Genuine completed current step"+n);
 require(activation.state==="ROOT_BOUND_ONE_CURRENT356_FOR_ONLY_OLDEST_AUDIT"&&activation.base_commit===execution.base_commit&&activation.root_host_review===e.host_source_review,"Exact outer activation source/base/review");
 bound(HI.activation.record,e.host_run_binding_record,"Actual host activation bytes");require(HI.activation_delta.length===2,"Only two activation paths");
 const attempt=now["attempt-result.json"],accept=now["oldest-audit-resume-acceptance.json"],validation=now["oldest-audit-resume-parent-validation.json"],stage=now["stage-results/01-audit.json"],si=now["stage-inputs/01-audit.json"];
 for(const [label,r]of [["attempt",attempt],["acceptance",accept],["restoration",validation]])for(const [k,v]of Object.entries(execution))same(r[k],v,"Current "+label+" execution "+k);
 require(attempt.status==="OLDEST_ONE_FULL18_AUDIT_ONLY_COMPLETION_ACCEPTED"&&attempt.failure===null&&attempt.last_started_stage==="compiler-after-native"&&attempt.raw_export_errors.length===0,"Actual native completion and clean export");
 require(attempt.completed_stage_records.length===1&&attempt.completed_stage_records[0].name==="01-audit"&&attempt.completed_stage_records[0].status==="PASS","Only one new audit stage");
 bound(attempt.completed_stage_records[0].record,records["stage-results/01-audit.json"],"Genuine audit reference");
 keys(attempt.completed_modules,[row.module],"Only Oldest completed module");
 require(validation.status==="EXACT_ORIGINAL34_89_RESTORED_WITH_ONLY_TWO_OPEN_AUDIT_REPAIR","Exact restored-parent receipt");
 same(validation.original_stage08_context,originalEpoch,"Complete original epoch retained separately");
 require(validation.original_failed_stage09_context_after===null&&validation.original_failed_stage09_process===null,"Failed original epoch never invented");
 same(validation.original_context_projection,scope.original_context_projection,"Historical original89 projection");
 const revised={...scope.original_context_projection,[row.context_audit]:nativePin(row.audit)},restored=validation.restored_context_records;
 same(validation.revised_context_projection,revised,"Only corrected audit byte replacement");same(scope.revised_context_projection,revised,"Frozen revised projection");
 keys(restored,Object.keys(revised),"All89 restored paths");require(Object.keys(restored).filter(x=>x.endsWith(".olean")).length===34&&validation.restored_objects===34&&validation.restored_context_files===89,"Exact restored34/89");
 for(const [name,r]of Object.entries(revised)){fingerprint(restored[name],"Restored "+name);bound(restored[name],r,"Restored exact byte identity "+name);}
 same(validation.audit_replacement,{before:prior.failed_audit,after:nativePin(row.audit),public_type_changed:false,compiled_source_changed:false},"Only prescribed audit repair");
 bound(validation.host_validation_record,b0.host_parent_validation_record,"Restoration tied to whole direct input receipt");bound(validation.root_admission_record,NI.historical_authority.root.record,"Restoration Root authority");bound(validation.independent_review_record,NI.historical_authority.peer.record,"Restoration peer authority");
 fingerprint(validation.whole_current356_record,"Retained whole356",prior.archive_record.bytes);
 require(validation.whole_current356_record.bytes===prior.archive_record.bytes&&validation.whole_current356_record.sha256===prior.archive_record.sha256,"Exact complete retained356 fingerprint");
 same(attempt.restored_context_before_audit,restored,"Attempt preserves restored full epoch");
 const cwd=e.runner_temp+"/p196-original18-oldest-audit-resume/context",runtime=b0.runtime_root,lean=runtime+"/"+scope.runtime.lean_relative_path;
 const flags=["-j1","-DautoImplicit=false","-DElab.async=false","-DwarningAsError=true"];
 const commands={"compiler-before-native":[lean,"--version"],"01-audit":[lean,...flags,"--root="+cwd,row.context_audit],"compiler-after-native":[lean,"--version"]};
 const processes={},compilers={};let env=null,affinity=null,lastWall=null,lastCPU=null;
 for(const name of ["compiler-before-native","01-audit","compiler-after-native"]){
   const p=now["stages/"+name+"/process-result.json"],start=now["stages/"+name+"/started.json"];
   require(p.schema==="p196-original18-owned-stage-result-v1"&&start.schema==="p196-original18-owned-stage-start-v1"&&start.status==="STARTED","Current original process schemas "+name);
   for(const k of Object.keys(start))if(!["schema","status"].includes(k))same(start[k],p[k],"Current start/result "+name+" "+k);
   require(p.name===name&&p.source_commit===execution.source_commit&&p.cwd===cwd,"Current process identity "+name);same(p.command,commands[name],"Exact current command "+name);
   require(p.status==="PASS"&&p.returncode===0&&p.timed_out===false&&p.interrupted_signal===null&&p.stream_limit_exceeded===false&&p.raw_streams_complete===true&&p.residual_group_after_leader_exit===false&&p.cleanup_error===null&&p.failure===null&&p.warning_seen===false,"Clean current process "+name);
   for(const stream of ["stdout","stderr"]){fingerprint(p[stream],name+" "+stream);bound(p[stream],records["stages/"+name+"/"+stream+".bin"],"Complete actual "+name+" "+stream);}
   const text=U.utf8Decode(raw["stages/"+name+"/stdout.bin"])+"\n"+U.utf8Decode(raw["stages/"+name+"/stderr.bin"]);
   require(!/\bwarning\s*:|declaration uses ['"]sorry/im.test(text),"No warning or sorry output "+name);
   require(Array.isArray(p.cpu_affinity)&&p.cpu_affinity.length===1&&p.virtual_memory_bytes===8589934592&&p.default_stack_unchanged===true,"Current oneCPU8GiB default-stack "+name);
   if(affinity===null)affinity=p.cpu_affinity;else same(p.cpu_affinity,affinity,"Unchanged single CPU "+name);
   require(p.environment.LEAN_PATH===cwd&&p.environment.LEAN_SYSROOT===runtime+"/runtime/toolchain"&&p.environment.PATH===runtime+"/runtime/toolchain/bin:"+e.os_defpath&&p.environment.TMPDIR===e.runner_temp&&p.environment.LC_ALL==="C"&&p.environment.LEAN_NUM_THREADS==="1"&&p.environment.KERNEL_REPLAY_JOBS==="1"&&p.environment.KERNEL_REPLAY_BATCH_SIZE==="1","Exact current environment "+name);
   if(env===null)env=p.environment;else same(p.environment,env,"Unchanged complete environment "+name);
   require(compare(p.overall_remaining_seconds,0)>0&&compare(p.overall_remaining_seconds,200)<=0&&compare(p.cpu_remaining_seconds,1)>=0&&compare(p.cpu_remaining_seconds,306)<=0,"Prior-inclusive200wall306CPU remaining "+name);
   const cap=name==="01-audit"?60:30,expectedTimeout=compare(p.overall_remaining_seconds,cap)<0?p.overall_remaining_seconds:cap;
   require(compare(p.timeout_seconds,expectedTimeout)===0,"Exact audit/compiler min timeout "+name);
   require(compare(p.elapsed_seconds,0)>=0,"Nonnegative actual process elapsed "+name);
   if(lastWall!==null){require(compare(p.aggregate_wall_seconds,lastWall)>=0,"Monotone process wall observation "+name);require(compare(p.cpu_remaining_seconds,lastCPU)<=0,"Nonincreasing current child CPU remaining "+name);}
   lastWall=p.aggregate_wall_seconds;lastCPU=p.cpu_remaining_seconds;processes[name]=p;
   if(name!=="01-audit"){const phase=name.replace("compiler-",""),c=now[name+".json"];require(c.status==="EXACT_VERSION_PASSED"&&c.phase===phase&&c.version===scope.runtime.expected_version&&c.stderr_used_for_version===false,"Actual strict compiler "+phase);same(c.process,p,"Compiler embedded process "+phase);same(c.command,commands[name],"Compiler command "+phase);require(U.utf8Decode(raw["stages/"+name+"/stdout.bin"]).trim()===scope.runtime.expected_version,"Compiler stdout exact "+phase);fingerprint(c.lean_identity,"Compiler "+phase);require(c.lean_identity.sha256===scope.runtime.lean_sha256,"Compiler executable SHA "+phase);compilers[phase]=c;}
 }
 same(compilers["before-native"].lean_identity,compilers["after-native"].lean_identity,"Same compiler full epoch before and after");
 require(stage.status==="PASS"&&stage.kind==="audit"&&stage.classification==="CURRENT356_AUDIT_ONLY_COMPLETION"&&stage.module===row.module&&stage.error===null,"Genuine only current full18 audit");
 same(stage.process,processes["01-audit"],"Audit embedded/separate original process");same(stage.command,commands["01-audit"],"Audit strict command");
 same(si.context_before,restored,"Audit input restored epoch");same(stage.context_before,restored,"Audit before full epoch");same(stage.context_after,restored,"Audit after full epoch unchanged");same(si.source,restored[row.context_source],"Audit unchanged compiled source fingerprint");
 require(si.full_interface_count===1&&si.module===row.module&&si.classification===stage.classification,"Complete single full18 input");same(si.direct_dependency_objects,stage.direct_dependency_objects,"Audit input import identity");keys(stage.direct_dependency_objects,row.imports,"Exact direct import membership");
 for(const dep of row.imports)same(stage.direct_dependency_objects[dep],restored[dep.replace(/\./g,"/")+".olean"],"Exact accepted imported object "+dep);
 const newAxioms=axioms(raw["stages/01-audit/stdout.bin"],raw["stages/01-audit/stderr.bin"],"Current01");
 same(newAxioms,oldAxioms,"Current full18 audit matches original07 source axioms");same(stage.observed_axioms,newAxioms,"Current audit recorded raw axiom observation");
 require(stage.canonical_replay_key===null&&stage.ledger_written===false&&stage.trace_synthesized===false,"Current audit no fabricated ledger");
 require(accept.status===attempt.status&&accept.completed_module_count===1&&accept.completed_full_endpoint_count===1&&accept.completed_explicit_arguments===18&&accept.current_source_compilations===0&&accept.current_same_object_replays===0&&accept.current_full_imported_audits===1,"One full18 completion with zero new compile/replay");
 same(accept.completed_modules,attempt.completed_modules,"Attempt/completion same one module");same(accept.current_stage_records,attempt.completed_stage_records,"Attempt/completion same one audit reference");same(accept.compiler_observations,compilers,"Both genuine compiler observations in completion");
 same(accept.context_before_current_audit,restored,"Completion before epoch");same(accept.final_context_records,restored,"Completion unchanged final epoch");require(accept.final_context_objects===34&&accept.final_context_files===89&&accept.original_batch_failure_preserved===true,"Final34/89 preserves prior failed batch");
 same(accept.whole_current356_record,validation.whole_current356_record,"Whole retained carrier complete epoch unchanged");
 const completed=accept.completed_modules[row.module];
 require(completed.status==="ORIGINAL356_SOURCE_REPLAY_AND_CURRENT_FULL18_AUDIT_COMPLETED","Only old07/08 plus new01 completion");
 bound(completed.source,row.source,"Completed original source");bound(completed.original_object,prior.compiled_replayed_object,"Completed original object");same(completed.object,restored[row.context_object],"Same restored object epoch");
 bound(completed.original_compile_record,prior.original_compile,"Completed genuine original07");bound(completed.original_replay_record,prior.original_replay,"Completed genuine original08");bound(completed.current_audit_record,records["stage-results/01-audit.json"],"Completed genuine current01");same(completed.current_audit_record,attempt.completed_stage_records[0].record,"Current audit full receipt fingerprint");bound(completed.audit,row.audit,"Completed corrected audit");
 same(completed.full_statements,row.full_statements,"Exact unchanged complete public18 type");same(completed.endpoints,row.endpoints,"Single endpoint");same(completed.observed_axioms,newAxioms,"Completed exact ordinary axioms");
 require(completed.source_compilations_in_current_run===0&&completed.official_replays_in_current_run===0&&completed.current_full_imported_audits===1&&completed.canonical_replay_key===null&&completed.ledger_written===false&&completed.trace===null,"No extra native work or synthetic trace");
 for(const k of ["accepted_source_recompilations","accepted_same_object_replays","accepted_full_audit_reruns","new_object_files","canonical_ledger_entries_added","provider_requests_by_component"])require(accept[k]===0,"Completion zero forbidden operation "+k);
 require(accept.canonical_ledger_written===false&&accept.canonical_replay_key===null&&accept.trace_synthesized===false,"No ledger writes");
 const priorValidation={schema:"p196-original18-oldest-audit-original356-cost-validation-v1",status:"EXACT_OBSERVED_COSTS_CONSERVATIVE_CEILINGS1000_894",original_execution:prior.execution,original_attempt:prior.original_attempt,observed_decimal_literals:prior.observed_cost_decimal_literals,previous_debit:prior.previous_debit,conservative_prior_debit:scope.prior_native_costs,prior_cpu_is_measured:true,prior_debit_is_measurement:false,unchanged_nominal_caps:{wall_seconds:1800,cpu_seconds:1800},cumulative_group_caps:scope.native_group_caps};
 for(const [label,r]of [["restoration",validation],["completion",accept],["attempt",attempt]])same(r.prior_original356_cost_validation,priorValidation,"Exact prior validation "+label);
 for(const [label,r]of [["completion",accept],["attempt",attempt]]){
   const c=r.retry_cumulative_costs;require(c.schema==="p196-original18-oldest-audit-original356-cumulative-cost-v1","Actual cumulative cost schema "+label);same(c.original_execution,prior.execution,"Cost provenance "+label);bound(c.original_attempt,prior.original_attempt,"Cost original attempt "+label);same(c.prior_observed_decimal_literals,prior.observed_cost_decimal_literals,"Cost exact old decimal history "+label);
   same(c.conservative_prior_debit,{wall_seconds:1000,cpu_seconds:894},"Single prior debit "+label);same(c.unchanged_aggregate_caps,{wall_seconds:1800,cpu_seconds:1800},"Nominal caps "+label);same(c.cumulative_group_caps,{wall_seconds:1200,cpu_seconds:1200},"Group caps "+label);
   require(c.prior_debit_is_measurement===false&&c.prior_completed_child_cpu_is_measured===true,"Measurement/ceiling distinction "+label);
   for(const [sum,now,debit]of [["cumulative_charged_wall_seconds","current_attempt_wall_seconds",1000],["cumulative_charged_cpu_seconds","current_measured_child_cpu_seconds",894]]){require(compare(c[now],0)>=0&&compare(c[sum],1200)<0,"Actual current cost within original cap "+label+" "+sum);require(Number(lex(c[sum]))===debit+Number(lex(c[now])),"Exact saved Python binary64 sum "+label+" "+sum);}
   for(const p of Object.values(processes))require(compare(c.current_attempt_wall_seconds,p.aggregate_wall_seconds)>=0,"Cumulative observation follows process "+label+" "+p.name);
 }
 require(compare(accept.retry_cumulative_costs.current_attempt_wall_seconds,attempt.retry_cumulative_costs.current_attempt_wall_seconds)<=0&&compare(accept.retry_cumulative_costs.current_measured_child_cpu_seconds,attempt.retry_cumulative_costs.current_measured_child_cpu_seconds)<=0,"Closing attempt follows completion");
 same(NR.current_costs,attempt.retry_cumulative_costs,"Root result exact closing costs");same(NR.current_completion_costs,accept.retry_cumulative_costs,"Root result exact acceptance costs");same(NR.final_context_records,restored,"Root result full final epoch");same(NR.restored_context,restored,"Root result full restored epoch");same(NR.completed_module,completed,"Root result completed module");same(NR.full_statements,row.full_statements,"Root result complete type");same(NR.observed_axioms,newAxioms,"Root result actual axioms");
 bound(NR.current_audit_receipt,records["stage-results/01-audit.json"],"Root result current audit identity");
 require(NR.historical_batch_failure_preserved===true&&NR.source_compiles===0&&NR.official_replays===0&&NR.new_object_files===0&&NR.accepted_native_reruns===0&&NR.canonical_ledger_entries_added===0&&NR.object_bytes_acquired_by_verifier===false,"Root result scope and artifact-only qualification");
 const custody=HR.original_markers.custody.value,sourceMark=HR.original_markers.source.value;
 for(const [k,m]of Object.entries(HR.original_markers)){bound(identity(rawText(m.raw)),m.record,"Original "+k+" marker raw");require(LOG.body.includes(m.raw),"Marker already present in whole saved LOG "+k);}
 require(sourceMark.source_commit===execution.source_commit&&sourceMark.status==="EXACT_SOURCE_GATE_PASSED"&&sourceMark.source_compiles===0&&sourceMark.object_replays===0&&sourceMark.full_audits===1&&sourceMark.explicit_arguments===18&&sourceMark.selected_files===14,"Genuine selected source gate");
 require(custody.status==="COMPLETE_OUTPUT_INVENTORY"&&custody.files===412&&custody.custody_errors===0&&custody.unverified_files===0&&custody.fallback_upload_paths.length===0&&custody.whole_current356_verified===true&&custody.direct_runtime_cache_verified===true&&custody.native_acceptance===false,"Complete whole356/current output custody marker");
 same(custody.request_counts,{current_job_metadata_requests:1,parent_archive_endpoint_requests:1,parent_storage_transfers:1},"One actual current356 intake");
 require(HI.current_output_archive_body_requests===0&&HI.current_output_archive_bodies_held===false&&HI.original_log_acquisition_requests===1&&HR.output_zip_body_requests===0&&HR.original_job_log_requests===1,"Root output ZIP unrequested and original LOG1 closed");
 require(HR.primary_binding_body==="ARTIFACT_ONLY"&&HR.object_payload==="ARTIFACT_ONLY_NOT_ACQUIRED"&&HR.optional_companion_upload.artifact===null,"No binary or primary-binding acquisition claim");
 const art=HR.artifacts_metadata.artifacts[0];
 require(HR.artifacts_metadata.total_count===1&&art.id===17971991313&&art.size_in_bytes===6125726744&&art.digest==="sha256:1869f872aa8d415f77778a978007b48d21681c679eb10db2a64eab18864df1d2"&&art.workflow_run.id===execution.run_id&&art.workflow_run.head_sha===execution.source_commit&&!art.expired,"Observed sole current output metadata");
 require(art.size_in_bytes<hs.limits.collection_total_bytes,"Observed primary fits explicit finite output bound");
 require(Object.values(I.operations).every(v=>v===0),"No author actual replay, LOG decoder, original request, native or ref action by reviewer");
 return{schema:"p196-original362-oldest-full18-independent-actual-checks-v1",status:"PASS_INDEPENDENT_GENUINE_OLDEST_FULL18_COMPLETION_PENDING_ROOT_ADMISSION",
 check_count:checks.length,checks,execution:{...execution,terminal_outcome:"SUCCESS"},scope:{module:row.module,endpoint,full_arguments:18,current_audit_stages:1,current_source_compiles:0,current_replays:0,new_object_files:0,final_objects:34,final_files:89},
 original_compile:prior.original_compile,original_replay:prior.original_replay,original_failed_audit:prior.original_failed_audit,
 actual_current_audit:records["stage-results/01-audit.json"],original_object:prior.compiled_replayed_object,source:row.source,audit:row.audit,observed_axioms:newAxioms,
 original_epoch:originalEpoch,restored_and_final_epoch:restored,full_statements:row.full_statements,
 exact_current_costs:attempt.retry_cumulative_costs,exact_completion_costs:accept.retry_cumulative_costs,
 process_elapsed:Object.fromEntries(Object.entries(processes).map(([n,p])=>[n,p.elapsed_seconds])),
 current_raw_records:records,current_raw_file_count:19,current_raw_bytes:512982,original64_retained:true,
 binding_originals:{current:e.root_component_binding.record,materialized:e.effective_component_binding.record},
 original_log:LOG.record,host_input:I.originals.host_input.record,host_result:I.originals.host_result.record,native_input:I.originals.native_input.record,native_result:I.originals.native_result.record,
 current_output_artifact_metadata:art,current_primary_binding_record:custody.binding_record,
 current_output_zip_body_requests:0,object_bytes_acquired:false,original356_failure_preserved:true,root_full18_admission:false,
 reviewer_disclosure:I.reviewer_disclosure,operations:I.operations};
}

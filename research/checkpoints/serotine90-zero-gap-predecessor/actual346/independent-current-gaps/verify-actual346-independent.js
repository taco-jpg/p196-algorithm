function verifyActual346Independent(I,U) {
  const checks=[];
  const req=(v,n)=>{if(!v)throw Error(n);checks.push(n);};
  const canon=v=>v===null||typeof v!=="object"?v:Array.isArray(v)?v.map(canon):Object.fromEntries(Object.keys(v).sort().map(k=>[k,canon(v[k])]));
  const equal=(a,b)=>JSON.stringify(canon(a))===JSON.stringify(canon(b));
  const rec=r=>({bytes:r.bytes??r.size,computed_git_blob:r.computed_git_blob??r.git_blob,sha256:r.sha256});
  const textRecord=(p,name,pin)=>{req(p&&typeof p.body==="string",name+" complete bytes");const r=U.rawIdentity(U.utf8Encode(p.body,33554432));U.assertIdentity(r,rec(p.record),name);req(!pin||r.computed_git_blob===pin,name+" exact pinned identity");return JSON.parse(p.body);};
  const pin=(a,b,n)=>{U.assertIdentity(rec(a),rec(b),n);checks.push(n);};
  req(I.schema==="p196-actual346-independent-complete-input-v1","Independent actual346 input schema");
  const H=textRecord(I.host_input,"Root actual host input","99d6ce39d2a3e822bb9484568ceed431da4202ae");
  const HO=textRecord(I.host_output,"Root actual host output","62ebb281788de21c4536aec91b467a178785c539");
  const N=textRecord(I.native_input,"Frozen native actual input","22b6f470bc09f6f45947b6a4a3af108083de7e1c");
  const R=textRecord(I.native_output,"Frozen native actual result","a38917acec4d77043ae22fc6c4f6d8e90bca2709");
  const vs=U.rawIdentity(U.utf8Encode(I.native_verifier.body));
  pin(vs,I.native_verifier.record,"Whole frozen actual verifier");
  req(vs.computed_git_blob==="70a49655cd73cb4afc3c0193911a2b9ab07b141b","Selected actual70a source unchanged");
  req(I.native_reproduction.runs===1&&I.native_reproduction.exact===true,"One independent actual70a execution, exact result");
  pin(I.native_reproduction.input,I.native_input.record,"Actual reproduction exact genuine input");
  pin(I.native_reproduction.record,I.native_output.record,"Actual reproduction exact complete output");
  req(I.independent_decoding.native.runs===1&&I.independent_decoding.native.exact===true&&I.independent_decoding.host_bindings.runs===1&&I.independent_decoding.host_bindings.exact===true,"Both genuine streams independently decoded once");
  req(I.independent_decoding.provider_requests===0,"Independent decode made no original endpoint request");
  const jobs=textRecord(H.terminal_jobs,"Original terminal jobs","862a9bd3b032a805635e8348a4029b3cf771d5ba");
  const activation=textRecord(H.activation,"Actual two-path activation","ef70f3d48c1fe42025108dfd90711a4ca8df7a59");
  const hostSpec=textRecord(H.host_spec,"Selected host spec","daf6d0ab57aab490ca1a65a8c306265e4ca9493c");
  const rootReview=textRecord(H.root_source_review,"Current Root source review","0fa46d277d43159d6965d938bf4f0393fc67d431");
  const clearance=textRecord(H.fresh_clearance,"Actual fresh clearance","c941f9ba3e977780a415ca7a822afcdf217437a8");
  pin(U.rawIdentity(U.utf8Encode(H.host_source.body)),H.host_source.record,"Whole reviewed host bytes");
  req(rec(H.host_source.record).computed_git_blob==="dbe3ead432e4b5d4e9ebf0c918c1037e26b9296b","Reviewed host selected exactly");
  const log=H.original_log.body;
  pin(U.rawIdentity(U.utf8Encode(log,33554432)),H.original_log.record,"Exact whole current original LOG");
  req(rec(H.original_log.record).computed_git_blob==="1c768ef082b9e61c7a528834f421d500735ff127"&&rec(H.original_log.record).bytes===728623,"Exact728623-byte actual346 LOG");
  const E={source_commit:"854d6bb25158a0356e488e4b77a6d771ab718895",base_commit:"7c47019cc8b64d9c5e884da157cdadcd497bcda7",run_id:52076781155,job_id:161023910363,attempt:1};
  req(equal(H.execution,E)&&equal(HO.execution,E),"Exact observed source/base/run/job/attempt");
  req(jobs.total_count===1&&jobs.jobs.length===1,"One genuine terminal job");
  const J=jobs.jobs[0];
  req(J.id===E.job_id&&J.run_id===E.run_id&&J.run_attempt===1&&J.head_sha===E.source_commit&&J.status==="completed"&&J.conclusion==="success","Terminal actual job success");
  req(J.head_branch===hostSpec.branch&&J.workflow_name===hostSpec.workflow.name&&J.name===hostSpec.workflow.job_name,"Exact branch and displayed workflow/job");
  req([2,3,4,5,6,7,8].every(n=>J.steps.some(s=>s.number===n&&s.status==="completed"&&s.conclusion==="success")),"Source gate, native, preservation and both upload stages succeeded");
  req(activation.state==="ROOT_BOUND_ONE_SIX_COMPANION_FOR_A0_RETRY_CORE14"&&activation.base_commit===E.base_commit&&activation.parent_artifact_id===17961220286,"Actual activation selected the sole genuine340 companion");
  req(activation.controller_git_blob===rec(H.host_source.record).computed_git_blob&&activation.spec_git_blob===rec(H.host_spec.record).computed_git_blob&&activation.workflow_git_blob==="3a91d63ac3a39256da04a44be7d71055df0059da"&&activation.selector_git_blob==="42630a1aa9ad9db712a0ba8f8c459232a46c2821","Actual activation exact four selected runtime pins");
  req(activation.root_host_review===rec(H.root_source_review.record).computed_git_blob&&activation.fresh_carrier_clearance===rec(H.fresh_clearance.record).computed_git_blob,"Authentic source review and acquisition clearance bound");
  req(H.activation_delta.length===2&&H.activation_delta.some(x=>x.path===hostSpec.workflow.active_path&&x.before===null&&x.after.sha===activation.workflow_git_blob)&&H.activation_delta.some(x=>x.path===hostSpec.workflow.activation_path&&x.before.sha==="413e3f08593e0c450cca238f7c1a9135906fddaa"&&x.after.sha===rec(H.activation.record).computed_git_blob),"Only the exact workflow and activation paths were activated");
  const D=textRecord(H.native_decoder,"Actual native decoder originals","7f36222713671fd9163cf5c4dd2f2ed3f62d5e10");
  const B=textRecord(H.binding_decoder,"Separate original binding decoder","3be243bbaff508bdea50f79ca9ff12e201806b4b");
  pin(D.original_log,H.original_log.record,"Native31 comes from the same whole LOG");
  pin(B.original_log,H.original_log.record,"Two host originals come from the same whole LOG");
  pin(I.independent_decoding.native.record,H.native_decoder.record,"Independent native decode exact saved result");
  pin(I.independent_decoding.host_bindings.record,H.binding_decoder.record,"Independent binding decode exact saved result");
  req(D.status==="COMPLETE_HASH_JOINED_EXPORTED_MEMBERS"&&D.files.length===31&&D.chunk_records===32&&D.raw_bytes===406446,"Native31/32chunks/406446bytes complete");
  req(D.errors.length===0&&D.missing_members.length===0&&D.incomplete_transfers.length===0,"No native transport gaps or errors");
  req(B.status==="BOTH_ORIGINAL_BINDINGS_COMPLETE"&&B.files.length===2&&B.incomplete.length===0&&B.native31_files_added===0,"Both original bindings are separate from native31");
  const ex=N.external_expected;
  for(const k of Object.keys(E))req(ex[k]===E[k],"Actual verifier execution "+k);
  pin(ex.host_controller_record,H.host_source.record,"Native verification selects the reviewed actual host");
  pin(ex.host_run_binding_record,H.activation.record,"Native verification selects the actual activation");
  pin(ex.original_job_log_record,H.original_log.record,"Native verification selects original LOG");
  pin(ex.decoder_record,H.native_decoder.record,"Native verification selects exact decoded31");
  req(ex.host_source_review===activation.root_host_review&&ex.host_actual_output_review===rec(I.host_output.record).computed_git_blob&&ex.terminal_outcome==="SUCCESS","Native review external source/actual/terminal authority");
  const roots=["receipts/current-component-binding.json","receipts/materialized-component-binding.json"],bindings=[];
  for(let n=0;n<2;n++){
    const f=B.files.find(x=>x.member===roots[n]);req(!!f,"Required genuine binding "+roots[n]);
    pin(U.rawIdentity(U.utf8Encode(f.body)),f.record,"Exact original binding bytes "+n);
    const p=n===0?ex.root_component_binding:ex.effective_component_binding;
    req(p.body===f.body,"Native verifier received literal original binding "+n);
    pin(p.record,f.record,"Native binding full identity "+n);
    const v=JSON.parse(f.body);bindings.push(v);
    req(Object.entries(E).every(([k,x])=>v[k]===x)&&v.root_input_review===activation.root_host_review&&v.job_name===activation.job_key&&v.workflow_name===activation.workflow_name,"Binding exact current execution "+n);
  }
  const [rb,eb]=bindings,changed=Object.keys(rb).filter(k=>!equal(rb[k],eb[k]));
  req(equal(changed.sort(),["input_root","runtime_root","whole_current_carrier_custody"].sort()),"Only three observed path materializations");
  req(changed.every(k=>rb[k]===null)&&eb.input_root==="/home/runner/work/_temp/p196-a0-core14-compact25-input"&&eb.runtime_root==="/home/runner/work/_temp/p196-a0-core14-exact-r95-runtime"&&eb.whole_current_carrier_custody===eb.whole_compact_carrier_custody,"Materialized paths preserve Root binding and local compact custody");
  req(rb.compact_parent.artifact_id===17951617177&&rb.compact_parent.selection_record===null&&rb.provider_requests_by_component===0,"Historical compact authority remains local, with no invented selection prehash");

  req(B.reports.length===1&&B.reports[0].report.status==="ALL_TWO_ORIGINAL_BINDINGS_EXPORTED"&&B.reports[0].report.missing_originals.length===0&&B.reports[0].report.export_errors.length===0&&B.reports[0].report.raw_original_bytes_read===7510,"Both binding originals fully exported with honest separate presence");
  const scope=textRecord(N.fixed_scope,"Exact executed component scope","8e1f7e5f25ccd42d6a7b836a36db3ab7e6819b94");
  const target=scope.targets[0],M="P196.Direct196Overflow.AZeroMinimumWidthResidueCore";
  req(scope.targets.length===1&&target.module===M&&scope.counts.native_stages===3&&scope.counts.explicit_arguments===14,"Exactly one target and full14 native scope");
  pin(U.rawIdentity(U.utf8Encode(I.selected_source.body)),I.selected_source.record,"Whole selected Lean source");
  pin(U.rawIdentity(U.utf8Encode(I.selected_audit.body)),I.selected_audit.record,"Whole selected imported audit");
  pin(I.selected_source.record,target.source,"Executed source exact reviewed a6c205");
  pin(I.selected_audit.record,target.audit,"Executed full audit exact b2426");
  req(target.endpoints.length===2&&target.full_statements.every(t=>t.explicit_arguments===7&&I.selected_audit.body.includes(t.full_header+t.header_delimiter)&&I.selected_audit.body.includes(t.full_call)),"Both complete imported seven-argument interfaces remain literal");
  const by={},raw={},P={};let total=0,empty=0;
  for(const f of D.files){
    req(!by[f.member],"Unique original member "+f.member);by[f.member]=f;
    const bytes=U.decodeCanonicalBase64(f.base64,U.LIMITS.logical_record_bytes);total+=bytes.length;if(!bytes.length)empty++;
    pin(U.rawIdentity(bytes),f.record,"Whole decoded original "+f.member);
    req(N.raw_files[f.member]&&N.raw_files[f.member].base64===f.base64,"Native actual input preserves complete original "+f.member);
    pin(N.raw_files[f.member].record,f.record,"Actual input member record "+f.member);
    pin(ex.raw_file_records[f.member],f.record,"External member pin "+f.member);
    raw[f.member]=U.utf8Decode(bytes);
    if(f.member.endsWith(".json"))P[f.member]=U.parseLosslessJSON(raw[f.member]).value;
  }
  req(total===406446&&empty===5&&Object.keys(N.raw_files).length===31&&Object.keys(ex.raw_file_records).length===31,"All31 complete raw originals, five genuine empty streams");
  const expectedMembers=["a0-core14-parent-validation.json","compiler-before-native.json","compiler-after-native.json","a0-core14-acceptance.json","attempt-result.json"];
  for(const n of ["compiler-before-native","01-compile","02-replay","03-audit","compiler-after-native"]){
    expectedMembers.push(...["started.json","process-result.json","stdout.bin","stderr.bin"].map(x=>"stages/"+n+"/"+x));
    if(/^\d/.test(n))expectedMembers.push("stage-inputs/"+n+".json","stage-results/"+n+".json");
  }
  req(equal(Object.keys(by).sort(),expectedMembers.sort()),"Exact native success membership, no extra or missing original");
  const A=P["a0-core14-acceptance.json"],PV=P["a0-core14-parent-validation.json"],AT=P["attempt-result.json"];
  const cases=["01-compile","02-replay","03-audit"],stages=cases.map(n=>P["stage-results/"+n+".json"]);
  req(A.status==="A0_CORE_ONE_MODULE_TWO_FULL_ENDPOINTS14_ACCEPTED"&&AT.status===A.status&&AT.failure===null&&AT.raw_export_errors.length===0,"Genuine component and attempt report complete success");
  for(const [n,v] of [["acceptance",A],["attempt",AT]])req(Object.entries(E).every(([k,x])=>v[k]===x),"Actual execution retained in "+n);
  req(A.fresh_module_count===1&&A.fresh_full_endpoint_count===2&&A.fresh_explicit_arguments===14&&A.fresh_source_compilations===1&&A.fresh_same_object_replays===1&&A.fresh_full_imported_audits===1,"Actual one compile, one replay, one full7+7 audit");
  req(equal(Object.keys(A.fresh_modules),[M])&&equal(A.fresh_modules[M].full_statements,target.full_statements)&&equal(A.fresh_modules[M].endpoints,target.endpoints),"Exact endpoint identities and complete full types in genuine acceptance");
  const AX=Object.fromEntries(target.endpoints.map(n=>[n,["Quot.sound","propext"]]));
  const printed=target.endpoints.map(n=>"'"+n+"' depends on axioms: [propext, Quot.sound]\n").join("");
  req(raw["stages/01-compile/stdout.bin"]===printed&&raw["stages/03-audit/stdout.bin"]===printed&&equal(A.fresh_modules[M].observed_axioms,AX),"Both literal full endpoint print lists are only propext and Quot.sound");
  req(raw["stages/02-replay/stdout.bin"]==="replaying "+M+"\n","Kernel replay names the exact new module");
  const contextRoot="/home/runner/work/_temp/p196-original18-standalone/context";
  const runtime="/home/runner/work/_temp/p196-a0-core14-exact-r95-runtime/runtime";
  const lean=runtime+"/toolchain/bin/lean",checker=runtime+"/checker/.lake/build/bin/lean4checker";
  const leanFlags=[lean,"-j1","-DautoImplicit=false","-DElab.async=false","-DwarningAsError=true","--root="+contextRoot];
  const commands={"01-compile":[...leanFlags,"-o",target.context_object,target.context_source],"02-replay":[checker,"-v",M],"03-audit":[...leanFlags,target.context_audit]};
  const version="Lean (version 4.19.0, x86_64-unknown-linux-gnu, commit 6caaee842e94, Release)";
  for(const n of ["compiler-before-native",...cases,"compiler-after-native"]){
    const p=P["stages/"+n+"/process-result.json"],start=P["stages/"+n+"/started.json"];
    req(p.status==="PASS"&&p.returncode===0&&p.failure===null&&p.cleanup_error===null&&!p.timed_out&&!p.warning_seen&&!p.stream_limit_exceeded&&!p.residual_group_after_leader_exit&&p.interrupted_signal===null&&p.raw_streams_complete===true,"Actual process completed cleanly "+n);
    req(p.source_commit===E.source_commit&&p.name===n&&p.cwd===contextRoot&&p.default_stack_unchanged&&p.virtual_memory_bytes===8589934592&&p.cpu_affinity.length===1,"Actual execution/resource identity "+n);
    const cmd=commands[n]||[lean,"--version"];
    req(equal(p.command,cmd)&&equal(start.command,cmd),"Exact strict command "+n);
    req(p.environment.LEAN_PATH===contextRoot&&p.environment.LEAN_SYSROOT===runtime+"/toolchain"&&p.environment.PATH===runtime+"/toolchain/bin:/bin:/usr/bin"&&p.environment.LEAN_NUM_THREADS==="1"&&p.environment.KERNEL_REPLAY_JOBS==="1"&&p.environment.KERNEL_REPLAY_BATCH_SIZE==="1","Exact R95 single-worker environment "+n);
    pin(p.stdout,by["stages/"+n+"/stdout.bin"].record,"Original stdout binding "+n);pin(p.stderr,by["stages/"+n+"/stderr.bin"].record,"Original stderr binding "+n);
    req(raw["stages/"+n+"/stderr.bin"]==="","No stderr content "+n);
  }
  for(const [i,n] of cases.entries()){
    const s=stages[i],p=P["stages/"+n+"/process-result.json"],si=P["stage-inputs/"+n+".json"];
    req(s.status==="PASS"&&s.error===null&&s.module===M&&s.kind===["compile","replay","audit"][i]&&equal(s.command,commands[n])&&equal(s.process,p),"Stage/process/command exact join "+n);
    req(equal(si.context_before,s.context_before)&&si.module===M&&si.full_interface_count===(n==="03-audit"?2:null)&&equal(si.direct_dependency_objects,s.direct_dependency_objects),"Complete input/epoch/dependency join "+n);
    req(s.canonical_replay_key===null&&s.ledger_written===false&&s.trace_synthesized===false,"No canonical key/ledger/trace fabrication "+n);
    pin(A.current_stage_records[i].record,by["stage-results/"+n+".json"].record,"Acceptance genuine stage receipt "+n);
  }
  for(const phase of ["before-native","after-native"]){
    const c=P["compiler-"+phase+".json"],p=P["stages/compiler-"+phase+"/process-result.json"];
    req(c.status==="EXACT_VERSION_PASSED"&&c.version===version&&c.stderr_used_for_version===false&&equal(c.process,p)&&equal(A.compiler_observations[phase],c),"Mandatory exact compiler observation "+phase);
    req(c.lean_identity.sha256===scope.runtime.lean_sha256&&raw["stages/compiler-"+phase+"/stdout.bin"]===version+"\n","Same selected R95 executable and literal version "+phase);
  }
  req(equal(P["compiler-before-native.json"].lean_identity,P["compiler-after-native.json"].lean_identity),"Compiler inode and nanosecond epochs preserved losslessly");
  req(PV.retained_objects===25&&PV.retained_context_files===60&&PV.new_source_audit_files===2&&Object.keys(PV.parent_context_epoch).length===60&&Object.keys(PV.parent_object_epoch).length===25,"Actual restored25 objects/full60 before adding source and audit");
  req(Object.keys(stages[0].context_before).length===62&&Object.keys(stages[0].context_before).filter(x=>x.endsWith(".olean")).length===25&&Object.keys(A.final_context_records).length===63&&Object.keys(A.final_context_records).filter(x=>x.endsWith(".olean")).length===26,"Observed25/60 to25/62 to26/63 context counts");
  req(equal(PV.parent_context_epoch,A.parent_context_epoch)&&Object.keys(scope.parent_context).length===60,"Acceptance retains the entire original60 parent epoch");
  for(const [path,epoch] of Object.entries(PV.parent_context_epoch)){
    U.assertIdentity(rec(epoch),rec(scope.parent_context[path]),"retained source/object "+path);
    if(!equal(epoch,stages[0].context_before[path])||!equal(epoch,A.final_context_records[path]))throw Error("Changed retained parent epoch "+path);
  }
  checks.push("All60 accepted source/audit/object bytes and exact epochs unchanged");
  const C0=stages[0].context_before,C1=stages[0].context_after;
  req(Object.keys(C1).length===63&&equal(Object.keys(C1).filter(k=>!(k in C0)),[target.context_object])&&Object.keys(C0).every(k=>equal(C0[k],C1[k])),"Compilation adds exactly the new object without changing any62 existing epoch");
  req(equal(C1,stages[1].context_before)&&equal(C1,stages[1].context_after)&&equal(C1,stages[2].context_before)&&equal(C1,stages[2].context_after)&&equal(C1,A.final_context_records),"Replay and imported audit preserve all63 complete epochs, including original integer tokens");
  pin(C0[target.context_source],target.source,"Actual source file exact reviewed source");
  pin(C0[target.context_audit],target.audit,"Actual imported file exact reviewed audit");
  const obj=A.fresh_modules[M].object;
  req(equal(obj,C1[target.context_object]),"Accepted same object is the compiled/replayed/audited object");
  req(obj.git_blob==="c39965095ea8ae2d23a413fa960f2285d74f17a1"&&obj.bytes===475112&&obj.sha256==="4abc0a3ff779287e12cf4300ea4cf95e4957875998060fb810f09c473861104b","Exact475112-byte actual new object identity, body artifact-only");
  req(equal(A.prior_native_budget_debits,scope.retry_budget)&&equal(A.prior_native_history,scope.retry_history)&&equal(AT.prior_native_budget_debits,A.prior_native_budget_debits),"Exact original336 failure history and conservative11/11 debit preserved");
  req(scope.retry_budget.aggregate_debit.wall_seconds===11&&scope.retry_budget.aggregate_debit.cpu_seconds===11&&scope.retry_budget.aggregate_cpu_exact_measurement===null&&scope.retry_budget.cumulative_native_group_caps.wall_seconds===1200&&scope.retry_budget.cumulative_native_group_caps.cpu_seconds===1200,"Prior CPU remains nonmeasurement; cumulative group cap remains1200");
  req(A.aggregate_native_wall_seconds.source==="18.02633872899999"&&AT.aggregate_native_wall_seconds.source==="18.029442401999987"&&R.final_cpu_measurement===null,"Exact observed wall lexemes; no invented final CPU measurement");
  req(A.retained_prefix_recompilations===0&&A.retained_prefix_replays===0&&A.retained_prefix_audit_reruns===0&&A.provider_requests_by_component===0&&AT.retained_prefix_native_runs===0,"No accepted dependency reruns or component provider requests");
  req(A.canonical_replay_key===null&&A.canonical_ledger_entries_added===0&&A.canonical_ledger_written===false&&A.trace_synthesized===false&&A.whole_genuine_ledger_unchanged===true&&equal(A.whole_genuine_current295_ledger,PV.whole_genuine_ledger),"Genuine ledger unchanged, with no synthetic keys or entries");

  function marker(prefix){
    const rows=log.split("\n").map(s=>s.replace(/^\uFEFF/,"").replace(/^\d{4}-\d{2}-\d{2}T[0-9:.]+Z\s+/,"")).filter(s=>s.startsWith(prefix+" "));
    req(rows.length===1,"One exact original "+prefix+" record");
    return JSON.parse(rows[0].slice(prefix.length+1).replace(/\r$/,""));
  }
  const sg=marker("A0_CORE14_RETRY_SIX_SOURCE"),cu=marker("A0_CORE14_RETRY_SIX_CUSTODY"),co=marker("A0_CORE14_COMPACT");
  req(sg.source_commit===E.source_commit&&sg.status==="EXACT_SOURCE_GATE_PASSED"&&sg.selected_files===13&&sg.new_modules===1&&sg.full_endpoints===2&&sg.explicit_arguments===14&&sg.provider_requests===0,"Original source gate reports only selected one-module/full14");
  req(cu.status==="COMPLETE_OUTPUT_INVENTORY"&&cu.files===680&&cu.custody_errors===0&&cu.unverified_files===0&&cu.fallback_upload_paths.length===0,"Original output custody reports complete680 files and zero errors");
  req(cu.whole_future_six_verified===true&&cu.retained_compact320_verified===true&&equal(cu.request_counts,{current_job_metadata_requests:1,parent_archive_endpoint_requests:1,parent_storage_transfers:1}),"Original host reports one actual340 intake and retained local320 validation");
  req(cu.binding_record.computed_git_blob==="eb888087414d4248b3b0547a1bab83bc8df254ec"&&cu.binding_record.bytes===198652&&cu.binding_record.sha256==="d20e39b35b4ba6c2593c18992522a228ecb8abdeb4037af00c823d849ab38ddb"&&cu.native_acceptance===false,"Exact primary binding identity is reported, with no byte-acquisition claim");
  req(co.status==="COMPANION_SELECTION_COMPLETE"&&co.original_host_status===A.status&&co.primary_artifact_id===17962717767&&co.primary_archive_sha256==="817cdb7226c0ff1637649551b0e3fe92ffd1a0d06b90274435b67e5b514b88f4","Companion tied to genuine native success and primary");
  req(co.selected_existing_files===464&&co.regular_files_including_manifest===465&&co.selected_existing_bytes===749066536&&co.total_bytes_including_manifest===749320266,"Original bounded companion count and byte totals");
  req(co.manifest_record.computed_git_blob==="3efb72a14c10592363840d09ac575d86c9420846"&&co.manifest_record.bytes===253730&&co.manifest_record.sha256==="c660bb495009c8953c5742e988256e87555dc725f127b5c75c385a31a0a21bb2"&&co.provider_requests===0&&co.native_processes===0&&co.native_acceptance===false,"Exact companion manifest identity, selector makes no native/provider claim");
  const arts=H.artifacts_metadata.artifacts;
  req(H.artifacts_metadata.total_count===2&&arts.length===2&&arts.every(x=>x.workflow_run.id===E.run_id&&x.workflow_run.head_sha===E.source_commit&&!x.expired),"Original two artifact metadata records belong to current successful run");
  for(const [id,bytes,digest] of [[17962717767,2074923245,"817cdb7226c0ff1637649551b0e3fe92ffd1a0d06b90274435b67e5b514b88f4"],[17962474776,749499018,"d8411dc792affa3e59a14575aa01c49491cd419e97a4665da445b95810791fe9"]]){
    const ar=arts.find(x=>x.id===id);req(ar&&ar.size_in_bytes===bytes&&ar.digest==="sha256:"+digest&&log.includes(digest)&&log.includes("Artifact ID is "+id),"Exact metadata and original upload join "+id);
  }
  req(H.current_output_archive_body_requests===0&&H.current_output_archive_bodies_held===false&&H.original_log_acquisition_requests===1,"Original LOG1 closed; both current output archive bodies unrequested");
  req(HO.status==="PASS_GENUINE_CURRENT_HOST_OUTPUT_BOUNDARY_NATIVE_ADMISSION_PENDING"&&HO.check_count===64&&HO.native_admission===false&&HO.output_zip_body_requests===0,"Root host result preserves exact pre-admission and artifact-only boundary");
  req(equal(HO.original_markers.custody.value,cu)&&equal(HO.original_markers.compact.value,co)&&equal(HO.original_markers.source.value,sg),"Root boundary report matches the actual LOG records");
  req(R.status==="MATCHED_A0_CORE14_COMPONENT_ORIGINALS_PENDING_ROOT_HOST_ADMISSION"&&R.check_count===11&&R.full_component_originals_matched===true&&R.full_host_or_archive_admission===false,"Reproduced frozen verifier confirms the native scope only");
  pin(R.new_object_record,obj,"Frozen verifier exact new object");
  req(R.raw_file_count===31&&R.native_stages===3&&R.compiler_observation_count===2&&R.parent_context_files===60&&R.initial_context_files===62&&R.final_context_files===63&&R.parent_objects===25&&R.final_objects===26&&R.explicit_arguments===14,"Frozen verifier exact31/3/2 and25/60 to26/63");
  req(Object.values(I.operations).every(x=>x===0),"No independent original/provider/native/ref or old source-suite action");
  return {
    schema:"p196-actual346-independent-review-checks-v1",
    status:"PASS_ACTUAL_A0_CORE14_AND_GENUINE_HOST_BOUNDARY",
    execution:E,checks,check_count:checks.length,
    original_log:rec(H.original_log.record),terminal_jobs:rec(H.terminal_jobs.record),
    activation:rec(H.activation.record),root_host_boundary:rec(I.host_output.record),
    native_actual_input:rec(I.native_input.record),native_actual_output:rec(I.native_output.record),
    frozen_actual_reproduction:{runs:1,exact:true,source:rec(I.native_verifier.record)},
    independent_stream_decoding:I.independent_decoding,
    accepted_module:M,endpoints:target.endpoints,full_statements:target.full_statements,
    source:rec(target.source),audit:rec(target.audit),object:rec(obj),
    observed_axioms:AX,full_argument_count:14,
    context_counts:{restored_objects:25,restored_files:60,initial_objects:25,initial_files:62,final_objects:26,final_files:63},
    prior_native_debits:A.prior_native_budget_debits,
    original_current_wall_lexemes:{acceptance:A.aggregate_native_wall_seconds.source,attempt:AT.aggregate_native_wall_seconds.source},
    exact_final_cpu_measurement:null,
    binary_object_body:"ARTIFACT_ONLY_NOT_ACQUIRED",
    primary_binding_body:"ARTIFACT_ONLY_NOT_ACQUIRED",
    companion_manifest_body:"ARTIFACT_ONLY_NOT_ACQUIRED",
    binding_export_report_body:"NOT_EXPORTED_REPORT_METADATA_ONLY",
    current_original_bindings:B.files.map(f=>({member:f.member,record:rec(f.record)})),
    native_replay_key:null,canonical_ledger_entries_added:0,
    independent_operations:I.operations,
    source_authorship_disclosure:I.source_authorship_disclosure,
    mathematical_scope:"Two exact A0 core endpoints only; no global P196 conclusion or new interoperability credit",
    p196:"UNRESOLVED"
  };
}

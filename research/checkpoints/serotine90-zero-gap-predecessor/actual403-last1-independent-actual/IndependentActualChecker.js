"use strict";
/* Prepared source only. Invoke solely on Root-supplied complete genuine successful
   last1 evidence. This function performs no I/O and invokes no native reader,
   decoder, theorem, compiler, replay tool, historical gate, or fixture. */
function reviewActual196Last1Independent(input,U) {
  const checks=[],need=(ok,label)=>{if(!ok)throw Error("Independent last1: "+label);checks.push(label);};
  const obj=x=>x!==null&&typeof x==="object"&&!Array.isArray(x);
  const own=(x,k)=>Object.prototype.hasOwnProperty.call(x,k);
  const same=(x,y,label)=>need(U.equalLosslessValues(x,y),label);
  const keys=(x,names,label)=>same(Object.keys(x).sort(),names.slice().sort(),label);
  const norm=r=>{
    need(obj(r),"Complete record object");
    const sizes=["bytes","size"].filter(k=>own(r,k)).map(k=>r[k]);
    const hashes=["computed_git_blob","git_blob"].filter(k=>own(r,k)).map(k=>r[k]);
    need(sizes.length>0&&sizes.every(n=>Number.isSafeInteger(n)&&n>=0&&n===sizes[0]),"Unambiguous whole byte count");
    need(hashes.length>0&&hashes.every(h=>typeof h==="string"&&/^[0-9a-f]{40}$/.test(h)&&h===hashes[0])&&/^[0-9a-f]{64}$/.test(r.sha256),"Unambiguous Git/SHA identity");
    return {bytes:sizes[0],computed_git_blob:hashes[0],sha256:r.sha256};
  };
  const identity=(x,y,label)=>U.assertIdentity(norm(x),norm(y),label);
  const text=(w,label,original=false)=>{
    need(obj(w)&&typeof w.body==="string",label+" complete saved body");
    const observed=U.rawIdentity(U.utf8Encode(w.body,33554432));
    identity(observed,w.record,label+" whole bytes");checks.push(label+" whole bytes");
    return original?U.parseLosslessJSON(w.body).value:JSON.parse(w.body);
  };
  const fixed=(w,git,label,original=false)=>{
    need(norm(w.record).computed_git_blob===git,label+" frozen identity");return text(w,label,original);
  };
  const lex=x=>{
    if(typeof x==="number"){need(Number.isSafeInteger(x)&&!Object.is(x,-0),"Exact safe integer token");return String(x);}
    need(obj(x)&&typeof x[U.NUMBER_TAG]==="string"&&typeof x.source==="string","Lossless original number token");return x.source;
  };
  const ratio=x=>{
    const s=lex(x),m=/^(-?)(\d+)(?:\.(\d+))?(?:[eE]([+-]?\d+))?$/.exec(s);
    need(!!m&&s.length<=128,"Bounded exact numeric token");
    const exponent=Number(m[4]||"0")-(m[3]||"").length;
    need(Number.isSafeInteger(exponent)&&Math.abs(exponent)<=128,"Bounded exact numeric exponent");
    let n=BigInt(m[2]+(m[3]||""));if(m[1])n=-n;
    return exponent>=0?[n*10n**BigInt(exponent),1n]:[n,10n**BigInt(-exponent)];
  };
  const cmp=(a,b)=>{const x=ratio(a),y=ratio(b),d=x[0]*y[1]-y[0]*x[1];return d<0n?-1:d>0n?1:0;};
  const between=(x,lo,hi,label,strictHi=false)=>need(cmp(x,lo)>=0&&(strictHi?cmp(x,hi)<0:cmp(x,hi)<=0),label);
  const projection=map=>Object.fromEntries(Object.entries(map).map(([p,r])=>[p,norm(r)]));
  const fingerprint=(r,label)=>{
    keys(r,["bytes","sha256","git_blob","device","inode","mode","size","mtime_ns","ctime_ns","links"],label+" complete original fingerprint");
    norm(r);need(r.bytes===r.size&&Number.isSafeInteger(r.mode)&&(r.mode&0o170000)===0o100000&&r.links===1,label+" original regular singleton");
    for(const k of ["device","inode","mode","size","mtime_ns","ctime_ns","links"])need(/^\d+$/.test(lex(r[k])),label+" exact epoch "+k);
  };
  need(obj(input)&&input.schema==="p196-actual196-last1-independent-actual-input-v1","Exact independent input schema");
  const F=input.fixed,C=input.current;
  need(obj(F)&&obj(C)&&Object.values(C).every(x=>x!==null),"Genuine current wrappers supplied; source template is not actual input");
  keys(C,["expected_execution","evidence_index","native_input","native_result","host_input","host_result"],"Only six supplied current roles");
  const scope=fixed(F.scope,"63e313bab947d0d8f40047ca36205fc5c691e192","Fixed last1 scope");
  const nativeTemplate=fixed(F.native_input_template,"6d7241602b371fc59f0818560806a3b01546baa8","Frozen native input template");
  const outerTemplate=fixed(F.outer_input_template,"d8590ba6baadba55a17ecb5a1f5ecfa149dd01f9","Frozen host input template");
  need(F.native_reader_record.computed_git_blob==="31695476311a5b74fef74067fe6604b6be8eb070"&&F.outer_reader_record.computed_git_blob==="d5de97fd789f75d931cbcacba46e29f613633241","Only reviewed native/outer reader authorities");
  for(const [role,git]of [["source","4dc4fec98b0b7776a426afaec55d3047883ed44a"],["audit","7bce6088a565365d6685945c2973455cf070bc16"]]){
    need(norm(F[role].record).computed_git_blob===git,"Fixed "+role+" literal identity");
    identity(U.rawIdentity(U.utf8Encode(F[role].body,16777216)),F[role].record,"Complete literal "+role);
  }
  const target=scope.targets[0],module=target.module,endpoint=target.endpoints[0],statement=target.full_statements[0];
  need(scope.targets.length===1&&module==="P196.Direct196Nongrowth.Actual196NineColumnImageExclusion","One repaired actual196 wrapper only");
  need(endpoint===module+".actual196_nine_prefix_excluded"&&target.endpoints.length===1,"One exact complete endpoint");
  same(statement.argument_names,["t","d","L","hc","hL"],"All five public argument names/order");
  need(statement.explicit_arguments===5&&target.primary_explicit_arguments===5&&target.audit_examples===1&&target.supplemental_statements.length===0,"One full5 caller");
  need(F.source.body.split(statement.public_header+" := by").length===2&&F.audit.body.split(statement.full_block).length===2,"Literal complete source type and imported full caller");
  need(statement.public_header.includes("(hc : Canonical (orbit 196 t) d L) (hL : 9 ≤ L)")&&statement.public_header.endsWith("≠ [10,5,12,11,4,9,13,5,0]"),"Full canonical orbit and width hypotheses; exact excluded prefix");
  identity(target.source,F.source.record,"Frozen repaired source");identity(target.audit,F.audit.record,"Frozen full5 audit");
  const N=text(C.native_input,"Saved Root native input"),NR=text(C.native_result,"Saved Root native result");
  const H=text(C.host_input,"Saved Root host input"),HR=text(C.host_result,"Saved Root host result");
  text(C.evidence_index,"Saved Root evidence index");
  const e=C.expected_execution;
  keys(e,["source_commit","base_commit","run_id","job_id","attempt","terminal_outcome"],"Complete expected terminal execution");
  for(const k of ["source_commit","base_commit"])need(typeof e[k]==="string"&&/^[0-9a-f]{40}$/.test(e[k]),"Bound actual "+k);
  need(Number.isSafeInteger(e.run_id)&&e.run_id>0&&Number.isSafeInteger(e.job_id)&&e.job_id>0&&e.attempt===1&&e.terminal_outcome==="SUCCESS","Only genuine successful current execution is eligible");
  keys(N,Object.keys(nativeTemplate),"Literal native input top-level field set");
  for(const k of Object.keys(nativeTemplate))if(!["external_expected","raw_files"].includes(k))same(N[k],nativeTemplate[k],"Unchanged native fixed field "+k);
  keys(H,Object.keys(outerTemplate),"Literal outer input top-level field set");
  for(const k of Object.keys(outerTemplate))if(outerTemplate[k]!==null)same(H[k],outerTemplate[k],"Unchanged outer fixed field "+k);
  const E=N.external_expected,executionKeys=["source_commit","base_commit","run_id","job_id","attempt"],currentExecution=Object.fromEntries(executionKeys.map(k=>[k,e[k]]));
  keys(E,Object.keys(nativeTemplate.external_expected),"Exact22 native external fields");
  for(const k of Object.keys(e))same(E[k],e[k],"Native external/current "+k);
  same(H.execution,e,"Host input current execution");same(HR.execution,e,"Host result current execution");same(NR.execution,currentExecution,"Native result current execution");
  identity(N.source_verifier,F.native_reader_record,"Root used literal native reader");identity(H.source_verifier,F.outer_reader_record,"Root used final host reader");
  need(NR.schema==="p196-actual196-last1-after395-original-data-verification-v1"&&NR.status==="MATCHED_ACTUAL196_LAST1_ORIGINALS_PENDING_ROOT_HOST_ADMISSION"&&NR.full_component_originals_matched===true,"Root native full-success result, without replay");
  need(HR.schema==="p196-actual196-last1-after-full28-actual-host-review-v1"&&HR.status==="MATCHED_CURRENT_ACTUAL196_LAST1_OUTER_ORIGINALS_PENDING_NATIVE_AND_PEER_ADMISSION","Root genuine host-success result, without replay");
  need(HR.complete_custody===true&&HR.whole_current_full28_verified===true&&HR.exact_runtime_archive_verified===true&&HR.native_verifier_ready===true&&HR.complete_native31===true&&HR.complete_binding_validation_export===true,"Complete native-ready outer custody boundary");
  need(HR.host_failure_marker===null&&HR.native_raw_count===31&&HR.separate_original_count===2&&HR.mathematical_admission===false,"Host has exact31+2 and supplies no mathematical credit");
  need(Array.isArray(HR.checks)&&HR.check_count===HR.checks.length&&Array.isArray(NR.checks)&&NR.check_count===NR.checks.length,"Whole saved result check-count consistency");
  const spec=fixed(H.fixed.host_spec,"96bb08b38b059c9d605946ce5e5dfeffbe0d7645","Frozen current host spec");
  const inactive=fixed(H.fixed.inactive_activation,"9ec4d031641f5280c42b08f097e26efecb742f0f","Frozen inactive outer activation");
  identity(H.fixed.native_scope.record,F.scope.record,"Outer/native exact scope");
  need(norm(H.fixed.host_source.record).computed_git_blob==="4f245468d8a9133b48d14684b5a69be88ba8685f","Exact frozen outer source");
  const jobs=text(H.terminal_jobs,"Whole original terminal job metadata",true);
  need(jobs.total_count===1&&Array.isArray(jobs.jobs)&&jobs.jobs.length===1,"One genuine terminal job");
  const job=jobs.jobs[0];
  need(job.id===e.job_id&&job.run_id===e.run_id&&job.run_attempt===1&&job.head_sha===e.source_commit&&job.status==="completed"&&job.conclusion==="success","Terminal metadata binds actual source/run/job/attempt/success");
  need(job.head_branch===spec.branch&&job.workflow_name===spec.workflow.name&&job.name===spec.workflow.job_name&&E.workflow_name===spec.workflow.name&&E.job_name===spec.workflow.job_key,"Workflow display names and job key remain distinct");
  const stepNames=["Checkout exact isolated sources","Verify exact last1 scope and genuine399 custody authority before any request","Authenticate one current full28 primary and run repaired actual196 full5 only","Preserve whole399, accepted395 and accepted399 context plus bounded ray binary","Upload whole full28 primary and repaired actual196 evidence"];
  for(const name of stepNames){const matches=job.steps.filter(x=>x.name===name);need(matches.length===1&&matches[0].status==="completed"&&matches[0].conclusion==="success","Original completed workflow step: "+name);}
  const active=text(H.activation,"Whole original current activation",true);
  need(active.base_commit===e.base_commit&&active.state==="ROOT_BOUND_FULL28_CARRIER_FOR_ACTUAL196_LAST1","Genuine active clean-base binding");
  same(active,{...inactive,state:"ROOT_BOUND_FULL28_CARRIER_FOR_ACTUAL196_LAST1",base_commit:e.base_commit,root_host_review:norm(H.root_source_review.record).computed_git_blob,fresh_carrier_clearance:norm(H.fresh_clearance.record).computed_git_blob},"Only declared inactive activation values filled");
  need(H.activation_delta.source_commit===e.source_commit,"Observed current activation source");same(H.activation_delta.parents,[e.base_commit],"Sole clean-base parent");
  need(H.activation_delta.changes.length===2,"Exactly two current activation paths");
  identity(E.host_run_binding_record,H.activation.record,"Native external binds outer activation original");
  identity(E.host_controller_record,H.fixed.host_source.record,"Native external selects the frozen outer host");
  need(E.host_source_review===norm(H.root_source_review.record).computed_git_blob&&E.host_actual_output_review===norm(C.host_result.record).computed_git_blob,"Native externals bind saved current Root reviews");
  text(H.root_source_review,"Whole saved current source approval");text(H.fresh_clearance,"Whole saved first-intake clearance");
  need(typeof H.original_log.body==="string","Whole saved original LOG body present");
  identity(U.rawIdentity(U.utf8Encode(H.original_log.body,33554432)),H.original_log.record,"Whole saved LOG bytes without decoding again");
  identity(E.original_job_log_record,H.original_log.record,"Native input same original LOG");identity(HR.original_job_log_record,H.original_log.record,"Host result same original LOG");
  need(H.original_log_acquisition_requests===1&&HR.original_log_acquisition_requests===1,"Root sole recorded original LOG acquisition");
  need(H.current_output_archive_body_requests===0&&H.current_output_archive_bodies_held===false,"Current output archive remains unacquired");
  const artifacts=text(H.artifacts_metadata_original,"Whole original current artifact metadata",true);
  need(artifacts.total_count===1&&artifacts.artifacts.length===1,"One genuine current primary descriptor");
  const artifact=artifacts.artifacts[0];
  need(artifact.workflow_run.id===e.run_id&&artifact.workflow_run.head_sha===e.source_commit&&artifact.workflow_run.head_branch===spec.branch&&artifact.expired===false,"Artifact metadata exact current execution");
  same(HR.current_primary_artifact,{id:artifact.id,name:artifact.name,bytes:artifact.size_in_bytes,sha256:artifact.digest.slice(7)},"Current primary identity from actual metadata");
  const bridge=HR.native_input_bridge;need(obj(bridge),"Complete saved outer native bridge");
  for(const k of Object.keys(E)){
    if(k==="host_actual_output_review")continue;
    if(["host_controller_record","host_run_binding_record","original_job_log_record","decoder_record","binding_decoder_record","current_carrier_expected"].includes(k))identity(E[k],bridge[k],"Exact native external bridge "+k);
    else if(k==="raw_file_records")same(projection(E[k]),projection(bridge[k]),"Exact raw-record bridge");
    else same(E[k],bridge[k],"Exact native external bridge "+k);
  }
  const binding=text(E.component_binding_original,"Separate original current native binding",true);
  const validation=text(E.host_input_validation_original,"Separate original accepted395 input validation",true);
  need(binding.schema==="p196-actual196-last1-after395-run-binding-v1"&&binding.state==="ROOT_BOUND_AUTHENTICATED_ACCEPTED395_FOR_ACTUAL196_LAST_ONE","Genuine active native binding");
  for(const k of executionKeys)same(binding[k],e[k],"Native binding current "+k);
  same(binding.workflow_name,E.workflow_name,"Native workflow");same(binding.job_name,E.job_name,"Native job key");
  need(norm(binding.controller_record).computed_git_blob==="1abc9365ef175eaecf4037e65558a28f0d5900c7","Exact selected native component");identity(binding.scope_record,F.scope.record,"Exact selected native scope");
  need(binding.current_native_prior_attempts===4&&binding.accepted_dependency_native_runs===0&&binding.provider_requests_by_component===0,"No accepted dependency native work");
  identity(binding.host_input_validation_record,E.host_input_validation_original.record,"Binding authenticates complete input validation");
  identity(binding.current_carrier_record,E.current_carrier_expected,"Physical current399 carrier remains separate from395");
  same(validation.current_execution,currentExecution,"Current input validation execution");
  same(validation.parent_execution,HR.physical_parent399.execution,"Separate physical parent399 execution");
  same(validation.accepted395_execution,scope.parent395.execution,"Mathematical parent395 historical execution");
  need(validation.schema==="p196-actual196-last1-accepted395-input-validation-v1"&&validation.status==="AUTHENTICATED_ACCEPTED395_CONTEXT_3_OBJECTS_8_FILES_FOR_LAST1","Exact accepted395 validation");
  need(validation.input_file_count===13&&validation.accepted_context_objects===3&&validation.accepted_context_files===8&&validation.failed_wrapper_object_installed===false&&validation.full28_native_costs_included===false,"Direct13 and exact accepted3/8 with no failed wrapper");
  for(const k of ["full28_target_objects_installed","accepted_dependency_compiles","accepted_dependency_replays","accepted_dependency_audits","historical_archive_extractions","historical_archive_endpoint_requests","provider_requests_by_native_component","native_processes_by_reader"])need(validation[k]===0,"No unrelated native input/action "+k);
  const root395=fixed(H.fixed.accepted395_authority,"b6ef1562475604b15296a2a87ff3b8bedb1c5e94","Already accepted395 Root authority");
  const oldStage=fixed(H.historical.stage03,"12a0f751bd60210c800c74a6bd5bb51a3fc20384","Original accepted395 completed audit epoch",true);
  identity(validation.root_parent_admission_record,H.fixed.accepted395_authority.record,"Current validation references existing Root395");
  identity(validation.independent_parent_review_record,scope.parent395.independent_review_record,"Current validation existing independent395");
  identity(validation.original_stage03_record,H.historical.stage03.record,"Original395 stage03 remains distinct");
  same(validation.original_stage03_context,oldStage.context_after,"Complete original395 ten-file epoch retained losslessly");
  need(Object.keys(oldStage.context_after).length===10,"Original395 context is ten files, not reconstructed accepted projection");
  same(projection(validation.accepted_context),projection(root395.accepted_context),"Exact historical eight-file admitted projection");
  same(projection(validation.accepted_context),projection(scope.parent395.accepted_context),"Scope uses accepted395 eight-file identity map");
  same(validation.ancestry_prior_native_costs,{attempts:4,wall_seconds:231,cpu_seconds:157},"Ancestry prior4/231/157 is separate from current399 costs");
  const nativeDecoder=text(H.native_decoder,"Saved native decoder result"),bindingDecoder=text(H.binding_decoder,"Saved separate decoder result");
  identity(E.decoder_record,H.native_decoder.record,"Root native decoder identity");identity(E.binding_decoder_record,H.binding_decoder.record,"Root binding decoder identity");
  need(nativeDecoder.status==="COMPLETE_HASH_JOINED_EXPORTED_MEMBERS"&&nativeDecoder.file_count===31&&nativeDecoder.files.length===31&&nativeDecoder.errors.length===0&&nativeDecoder.missing_members.length===0&&nativeDecoder.incomplete_transfers.length===0,"Existing saved native extraction is complete");
  need(bindingDecoder.files.length===2&&bindingDecoder.incomplete.length===0&&bindingDecoder.native_raw_members_added===0&&bindingDecoder.missing_bytes_synthesized===0,"Existing saved separate extraction is complete without native credit");
  const separateNames=["receipts/current-component-binding.json","receipts/host-accepted395-input-validation.json"];
  for(const [i,name]of separateNames.entries()){
    const matches=bindingDecoder.files.filter(f=>f.member===name);need(matches.length===1,"Exactly one separate original "+name);
    const w=i===0?E.component_binding_original:E.host_input_validation_original;
    need(matches[0].transfer_id===9600000000+i&&matches[0].body===w.body,"Exact separate original slot and raw body "+name);
    identity(matches[0].record,w.record,"Separate complete original identity "+name);
    identity(HR.separate_original_records[name],w.record,"Host result same separate original "+name);
  }
  const stageNames=["01-compile","02-replay","03-audit"],processNames=["compiler-before-native",...stageNames,"compiler-after-native"],expectedNames=[];
  for(const name of processNames){
    for(const tail of ["started.json","process-result.json","stdout.bin","stderr.bin"])expectedNames.push("stages/"+name+"/"+tail);
    if(name.startsWith("compiler-"))expectedNames.push(name+".json");
    else expectedNames.push("stage-inputs/"+name+".json","stage-results/"+name+".json");
  }
  expectedNames.push("accepted395-parent-validation.json","actual196-last1-acceptance.json","attempt-result.json");
  need(expectedNames.length===31,"Exact prospective native31 scope");
  keys(N.raw_files,expectedNames,"All31 genuine native originals");
  keys(E.raw_file_records,expectedNames,"External whole raw identity map");
  const raw={},v={},rawRecords={},numberTokens={};
  for(const name of expectedNames){
    const w=N.raw_files[name];need(obj(w),"Present native original "+name);
    let bytes;
    if(own(w,"base64")){need(!own(w,"parts"),"Unambiguous whole raw transport "+name);bytes=U.decodeCanonicalBase64(w.base64);}
    else{
      need(Array.isArray(w.parts)&&w.parts.length<=512,"Bounded raw parts "+name);
      bytes=new Uint8Array(norm(w.record).bytes);let offset=0;
      for(const p of w.parts){need(p.offset===offset,"Contiguous raw original parts "+name);const b=U.decodeCanonicalBase64(p.base64);identity(U.rawIdentity(b),p.record,"Original part identity");need(b.length>0&&b.length<=32768&&offset+b.length<=bytes.length,"Original part bounds");bytes.set(b,offset);offset+=b.length;}
      need(offset===bytes.length,"Complete original byte parts "+name);
    }
    need(bytes.length<=(name.endsWith(".bin")?16777216:8388608),"Bounded original member "+name);
    const r=U.rawIdentity(bytes);identity(r,w.record,"Native raw byte identity "+name);identity(r,E.raw_file_records[name],"Native external identity "+name);
    identity(r,NR.raw_records[name],"Native result exact original "+name);identity(r,HR.native_raw_records[name],"Host result exact original "+name);
    const files=nativeDecoder.files.filter(f=>f.member===name);need(files.length===1,"Saved native extraction unique member "+name);
    identity(r,files[0].record,"Saved native decoder whole identity "+name);
    raw[name]=bytes;rawRecords[name]=r;
    if(name.endsWith(".json")){const a=U.parseLosslessJSON(U.utf8Decode(bytes));v[name]=a.value;numberTokens[name]={record:r,tokens:a.number_tokens};}
  }
  need(NR.raw_file_count===31&&NR.successful_output_missing_members.length===0,"Root native result exact complete original count");
  const cwd=E.runner_temp+"/"+scope.paths.work_directory+"/context",runtime=binding.runtime_root;
  same(E.materialization_paths,{input_root:binding.input_root,runtime_root:binding.runtime_root,whole_current_carrier_custody:binding.whole_current_carrier_custody},"Exact three externally bound materialization paths");
  const lean=runtime+"/"+scope.runtime.lean_relative_path,checker=runtime+"/"+scope.runtime.checker_relative_path;
  const flags=["-j1","-DautoImplicit=false","-DElab.async=false","-DwarningAsError=true"];
  const commands={
    "compiler-before-native":[lean,"--version"],"compiler-after-native":[lean,"--version"],
    "01-compile":[lean,...flags,"--root="+cwd,"-o",target.context_object,target.context_source],
    "02-replay":[checker,"-v",module],"03-audit":[lean,...flags,"--root="+cwd,target.context_audit]
  };
  let env=null,cpu=null,previousWall=null;
  for(const name of processNames){
    const pfx="stages/"+name+"/",s=v[pfx+"started.json"],p=v[pfx+"process-result.json"];
    need(s.schema==="p196-original18-owned-stage-start-v1"&&s.status==="STARTED"&&p.schema==="p196-original18-owned-stage-result-v1","Original owned process schema "+name);
    need(s.name===name&&s.cwd===cwd&&s.source_commit===e.source_commit,"Original process current target "+name);same(s.command,commands[name],"Exact current command "+name);
    for(const k of Object.keys(s))if(!["schema","status"].includes(k))same(p[k],s[k],"Process start/result "+name+"/"+k);
    need(p.status==="PASS"&&p.returncode===0&&p.timed_out===false&&p.interrupted_signal===null&&p.stream_limit_exceeded===false&&p.raw_streams_complete===true&&p.residual_group_after_leader_exit===false&&p.cleanup_error===null&&p.failure===null&&p.warning_seen===false,"Clean complete actual process "+name);
    for(const tail of ["stdout.bin","stderr.bin"]){const k=tail==="stdout.bin"?"stdout":"stderr";fingerprint(p[k],name+" "+k);identity(p[k],rawRecords[pfx+tail],"Whole original stream "+name+"/"+tail);}
    need(!/\bwarning\s*:|declaration uses ['"]sorry/im.test(U.utf8Decode(raw[pfx+"stdout.bin"])+"\n"+U.utf8Decode(raw[pfx+"stderr.bin"])),"Raw successful streams contain no warning/sorry "+name);
    need(s.virtual_memory_bytes===8589934592&&s.default_stack_unchanged===true&&Array.isArray(s.cpu_affinity)&&s.cpu_affinity.length===1,"8GiB/oneCPU/default stack "+name);
    if(cpu===null)cpu=s.cpu_affinity;else same(s.cpu_affinity,cpu,"Single unchanged CPU "+name);
    need(s.environment.LEAN_PATH===cwd&&s.environment.LEAN_SYSROOT===runtime+"/runtime/toolchain"&&s.environment.PATH===runtime+"/runtime/toolchain/bin:"+E.os_defpath&&s.environment.TMPDIR===E.runner_temp&&s.environment.LC_ALL==="C"&&s.environment.LEAN_NUM_THREADS==="1"&&s.environment.KERNEL_REPLAY_JOBS==="1"&&s.environment.KERNEL_REPLAY_BATCH_SIZE==="1","Current strict native environment "+name);
    if(env===null)env=s.environment;else same(s.environment,env,"Unchanged process environment "+name);
    between(s.overall_remaining_seconds,0,969,"Prior-inclusive current wall allowance "+name);need(cmp(s.overall_remaining_seconds,0)>0,"Positive wall allowance "+name);
    between(s.cpu_remaining_seconds,1,1043,"Prior-inclusive CPU allowance "+name);
    const cap=name.startsWith("compiler-")?30:name==="03-audit"?60:1800;
    need(cmp(s.timeout_seconds,cmp(s.overall_remaining_seconds,cap)<0?s.overall_remaining_seconds:cap)===0,"Exact timeout min "+name);
    need(cmp(p.elapsed_seconds,0)>=0&&cmp(p.aggregate_wall_seconds,0)>=0,"Nonnegative original timing "+name);
    if(previousWall!==null)need(cmp(p.aggregate_wall_seconds,previousWall)>=0,"Actual process order monotone "+name);previousWall=p.aggregate_wall_seconds;
  }
  const compilers={};
  for(const phase of ["before-native","after-native"]){
    const name="compiler-"+phase,c=v[name+".json"],p=v["stages/"+name+"/process-result.json"];
    need(c.schema==="p196-original18-exact-compiler-observation-v1"&&c.status==="EXACT_VERSION_PASSED"&&c.phase===phase&&c.version===scope.runtime.expected_version&&c.stderr_used_for_version===false,"Genuine exact compiler observation "+phase);
    same(c.process,p,"Complete compiler process original "+phase);same(c.command,commands[name],"Compiler exact command "+phase);
    need(U.utf8Decode(raw["stages/"+name+"/stdout.bin"]).trim()===scope.runtime.expected_version,"Original compiler stdout exact version "+phase);
    fingerprint(c.lean_identity,"Compiler executable "+phase);need(c.lean_identity.sha256===scope.runtime.lean_sha256,"Frozen R95 executable "+phase);compilers[phase]=c;
  }
  same(compilers["before-native"].lean_identity,compilers["after-native"].lean_identity,"Same executable epoch before and after native");
  const parent=v["accepted395-parent-validation.json"],a=v["actual196-last1-acceptance.json"],attempt=v["attempt-result.json"];
  need(parent.schema==="p196-actual196-last1-accepted395-parent-validation-v1"&&parent.status==="ADMITTED395_EIGHT_FILES_THREE_OBJECTS_RESTORED_NO_ACCEPTED_NATIVE_RERUN","Current restored-parent original");
  same(parent.original_stage03_context,oldStage.context_after,"Native receipt preserves original395 ten-file epoch");
  same(parent.parent_execution,scope.parent395.execution,"Native historical395 execution");same(parent.current_physical_parent_execution,validation.parent_execution,"Separate current399 physical execution");
  identity(parent.current_input_validation_record,E.host_input_validation_original.record,"Native receipt joins separate host original");
  const base=parent.restored_parent_context_epoch,accepted=scope.parent395.accepted_context;
  keys(base,Object.keys(accepted),"Exact admitted395 eight current files");
  for(const path of Object.keys(base)){fingerprint(base[path],"Restored accepted context "+path);identity(base[path],accepted[path],"Exact already admitted bytes "+path);}
  need(Object.keys(base).filter(p=>p.endsWith(".olean")).length===3,"Exactly three prior objects");
  same(projection(parent.accepted_context_identity),projection(accepted),"Native accepted identity projection");
  const initial=parent.initial_context_records;keys(initial,[...Object.keys(base),target.context_source,target.context_audit],"Exact initial3/10");
  for(const path of Object.keys(base))same(initial[path],base[path],"Accepted current epoch unchanged "+path);
  identity(initial[target.context_source],F.source.record,"Exact new source in current context");identity(initial[target.context_audit],F.audit.record,"Exact imported full5 audit in current context");
  const printed=name=>{
    const text=U.utf8Decode(raw["stages/"+name+"/stdout.bin"])+"\n"+U.utf8Decode(raw["stages/"+name+"/stderr.bin"]),out={};
    for(const m of text.matchAll(/'([^']+)' depends on axioms:\s*\[([^\]]*)\]/g)){need(!own(out,m[1]),"Unique printed endpoint "+name);out[m[1]]=m[2].split(",").map(s=>s.trim()).filter(Boolean).sort();}
    for(const m of text.matchAll(/'([^']+)' does not depend on any axioms/g)){need(!own(out,m[1]),"Unique axiom-free endpoint "+name);out[m[1]]=[];}
    keys(out,[endpoint],"Exactly one full endpoint observed "+name);
    need(out[endpoint].every(x=>scope.allowed_axioms.includes(x)),"Only approved standard axioms "+name);
    return out;
  };
  let epoch=initial;const stageRecords={},observations={};
  need(attempt.completed_stage_records.length===3,"Only three fresh native stage records");
  for(const [i,name]of stageNames.entries()){
    const kind=["compile","replay","audit"][i],r=v["stage-results/"+name+".json"],si=v["stage-inputs/"+name+".json"],p=v["stages/"+name+"/process-result.json"];
    need(r.schema==="p196-original18-native-stage-v1"&&r.status==="PASS"&&r.module===module&&r.kind===kind&&r.classification==="NEW_SOURCE"&&r.error===null&&r.context_after!==null,"Complete exact target stage "+name);
    need(r.canonical_replay_key===null&&r.ledger_written===false&&r.trace_synthesized===false&&r.mathematical_endpoint_credit===null,"Stage grants no invented ledger credit "+name);
    same(r.command,commands[name],"Exact stage command "+name);same(r.process,p,"Embedded actual process matches original "+name);
    same(r.context_before,epoch,"Serial complete before epoch "+name);same(si.context_before,epoch,"Stage input exact before epoch "+name);
    need(si.module===module&&si.classification==="NEW_SOURCE"&&si.full_interface_count===(kind==="audit"?1:null)&&si.new_mathematical_credit===null,"Only the full5 interface scope "+name);
    identity(si.source,F.source.record,"Stage exact selected source "+name);same(si.source,epoch[target.context_source],"Source epoch "+name);
    identity(epoch[target.context_audit],F.audit.record,"Stage full imported audit "+name);
    keys(r.direct_dependency_objects,target.imports,"Only accepted direct generic dependency "+name);
    same(si.direct_dependency_objects,r.direct_dependency_objects,"Stage input same dependency records "+name);
    for(const dep of target.imports)same(r.direct_dependency_objects[dep],base[dep.replaceAll(".","/")+".olean"],"Same accepted dependency epoch "+name);
    if(kind==="compile"){
      need(!own(epoch,target.context_object),"New object absent before compilation");
      keys(r.context_after,[...Object.keys(epoch),target.context_object],"Only one new object added");
      for(const path of Object.keys(epoch))same(r.context_after[path],epoch[path],"Compile preserves original epoch "+path);
      fingerprint(r.context_after[target.context_object],"New compiled object");need(r.context_after[target.context_object].bytes>0,"Genuine nonempty new object");
      epoch=r.context_after;observations.compile=printed(name);same(r.observed_axioms,observations.compile,"Actual source print map");
    }else{
      same(r.context_after,epoch,"Same new object and whole epoch through "+name);
      if(kind==="audit"){observations.audit=printed(name);same(r.observed_axioms,observations.audit,"Actual imported full5 print map");}
      else need(r.observed_axioms===null,"Kernel replay has no invented axiom print");
    }
    const ref=attempt.completed_stage_records[i];need(ref.name===name&&ref.kind===kind&&ref.module===module&&ref.status==="PASS"&&ref.classification==="NEW_SOURCE","Attempt exact stage order "+name);
    identity(ref.record,rawRecords["stage-results/"+name+".json"],"Actual stage original reference "+name);
    stageRecords[name]=rawRecords["stage-results/"+name+".json"];
  }
  same(observations.compile,observations.audit,"Same source and imported full5 axiom maps");
  need(Object.keys(epoch).length===11&&Object.keys(epoch).filter(p=>p.endsWith(".olean")).length===4,"Exact reusable final4/11");
  for(const path of Object.keys(base))same(epoch[path],base[path],"All admitted395 epochs unchanged through final audit "+path);
  need(a.schema==="p196-actual196-last1-scoped-acceptance-v1"&&a.status==="ACTUAL196_LAST1_ONE_COMPLETE_FULL5_ENDPOINT_ACCEPTED","Genuine full5 scoped acceptance");
  need(attempt.schema==="p196-actual196-last1-attempt-v1"&&attempt.status===a.status&&attempt.failure===null&&attempt.last_started_stage==="compiler-after-native"&&attempt.raw_export_errors.length===0&&attempt.completed_prefix_requires_separate_root_and_peer_admission===false,"Genuine complete attempt with no failed/export prefix");
  for(const k of executionKeys){same(a[k],e[k],"Acceptance current "+k);same(attempt[k],e[k],"Attempt current "+k);}
  same(a.original395_stage03_context,oldStage.context_after,"Acceptance retains historical ten-file epoch separately");
  same(a.accepted395_authority,scope.parent395,"Acceptance exact historical authority");
  same(a.parent_context_epoch,base,"Acceptance same restored current3/8 epoch");same(a.final_context_records,epoch,"Acceptance exact final4/11 epoch");
  same(a.compiler_observations,compilers,"Acceptance both original compiler observations");same(a.current_stage_records,attempt.completed_stage_records,"Acceptance actual stage references");
  const expectedCounts={fresh_module_count:1,fresh_full_endpoint_count:1,fresh_explicit_arguments:5,fresh_primary_explicit_arguments:5,fresh_supplemental_explicit_arguments:0,fresh_full_audit_examples:1,fresh_source_compilations:1,fresh_same_object_replays:1,fresh_full_imported_audits:1,retained_parent_objects:3,retained_parent_context_files:8,retained_prefix_recompilations:0,retained_prefix_replays:0,retained_prefix_audit_reruns:0,other_parent_project_objects_installed:0,final_context_objects:4,final_context_files:11,canonical_ledger_entries_added:0,provider_requests_by_component:0};
  for(const[k,wanted]of Object.entries(expectedCounts))need(a[k]===wanted,"Exact acceptance scope "+k);
  keys(a.fresh_modules,[module],"One new full5 module only");same(attempt.accepted_fresh_modules,a.fresh_modules,"Attempt and acceptance same one-module map");
  const fresh=a.fresh_modules[module];
  need(fresh.status==="STANDALONE_EXACT_SOURCE_SAME_OBJECT_FULL_INTERFACE_ACCEPTED"&&fresh.full_audit_example_count===1&&fresh.primary_explicit_arguments===5&&fresh.supplemental_explicit_arguments===0&&fresh.source_axiom_query_count===1,"Complete full5 acceptance qualification");
  identity(fresh.source,F.source.record,"Accepted exact repaired source");same(fresh.object,epoch[target.context_object],"Same new object through compile/replay/audit/acceptance");same(attempt.present_fresh_objects[module],fresh.object,"Attempt same object");
  same(fresh.full_statements,target.full_statements,"Every exact full5 type and caller argument");same(fresh.endpoints,[endpoint],"Exactly one newly accepted endpoint");
  same(fresh.source_observed_axioms,observations.compile,"Accepted source map");same(fresh.observed_axioms,observations.audit,"Accepted full imported audit map");
  need(fresh.canonical_replay_key===null&&fresh.ledger_written===false&&fresh.trace===null&&a.canonical_ledger_written===false&&a.trace_synthesized===false,"No synthesized replay trace or ledger mutation");
  const prior={attempts:4,wall_seconds:231,cpu_seconds:157},caps={wall_seconds:1200,cpu_seconds:1200};
  for(const[r,label]of [[parent,"parent"],[a,"acceptance"],[attempt,"attempt"]]){same(r.prior_native_costs,prior,label+" exact ancestry prior");need(r.full28_native_costs_included===false,label+" excludes current399 costs");}
  for(const[r,label]of [[a,"acceptance"],[attempt,"attempt"]]){
    same(r.native_group_caps,caps,label+" original1200 group caps");
    for(const[key,scopeKey]of [["prior_native_history","retry_history"],["current_retry_native_history","retry_history385"],["continuation391_native_history","retry_history391"],["continuation395_native_history","retry_history395"]])same(r[key],scope[scopeKey],label+" preserves historical block "+key);
    same(r.logical_module_prior_attempts,[1],label+" logical wrapper prior1");same(r.selected_source_native_attempts,[0],label+" repaired source bytes prior0");
    const c=r.native_costs;need(c.prior_wall_seconds===231&&c.prior_cpu_seconds===157&&c.wall_cap_seconds===1200&&c.cpu_cap_seconds===1200,label+" prior-inclusive cost fields");
    need(cmp(c.current_wall_seconds,0)>=0&&cmp(c.current_measured_child_cpu_seconds,0)>=0,label+" exact nonnegative measured tokens");
    if(label==="acceptance"){between(c.current_wall_seconds,0,969,"Acceptance wall within remaining969",true);between(c.current_measured_child_cpu_seconds,0,1043,"Acceptance CPU within remaining1043",true);}
  }
  need(cmp(attempt.native_costs.current_wall_seconds,a.native_costs.current_wall_seconds)>=0&&cmp(attempt.native_costs.current_measured_child_cpu_seconds,a.native_costs.current_measured_child_cpu_seconds)>=0,"Final attempt records follow acceptance costs without rounding");
  same(NR.prior_native_costs,prior,"Root result same ancestry prior");same(HR.charged_prior_native_costs,prior,"Outer result same ancestry prior");
  need(NR.full28_native_costs_included===false&&HR.full28_native_costs_included===false,"Neither result transfers unrelated399 costs");
  identity(NR.actual_acceptance_record,rawRecords["actual196-last1-acceptance.json"],"Root native result exact acceptance original");
  identity(NR.new_object_records[module],fresh.object,"Root native result same fresh object");
  same(NR.full_statements,target.full_statements,"Root native result complete full5 statement");
  need(NR.explicit_arguments===5&&NR.native_stages===3&&NR.compiler_observation_count===2&&NR.parent_objects===3&&NR.final_objects===4,"Root result scoped counts");
  const ray=HR.ray_binary_delivery;
  need(ray.complete===true&&ray.additional_native_members===0&&ray.additional_binding_members===0&&ray.new_mathematical_credit===0,"Accepted399 ray remains separate custody only");
  need(norm(ray.object.record).computed_git_blob==="c8b6795efb31e5be4b10d73fafafc27c185ab55f"&&norm(ray.object.record).bytes===602216&&norm(ray.object.record).sha256==="cff119123094709c374f006a5255ea666c1781b357fd114863ea7478d89a8253","Exact previously accepted ray identity");
  need(!Object.keys(epoch).some(p=>/GrowingMatchedNineFiniteRay|HighDigit/.test(p)),"High/ray parent objects excluded from last1 native context");
  return {
    schema:"p196-actual196-last1-independent-actual-review-v1",
    status:"INDEPENDENT_MATCHED_ACTUAL196_FULL5_ORIGINALS_ROOT_ADOPTION_PENDING",
    execution:e,root_native_input_record:norm(C.native_input.record),root_native_result_record:norm(C.native_result.record),root_host_input_record:norm(C.host_input.record),root_host_result_record:norm(C.host_result.record),evidence_index_record:norm(C.evidence_index.record),
    selected:{module,source:norm(F.source.record),audit:norm(F.audit.record),object:norm(fresh.object),full_endpoint:endpoint,full_statement:statement,argument_names:["t","d","L","hc","hL"]},
    source_and_audit_axioms:observations,actual_native_stages:stageRecords,compiler_original_records:{"before-native":rawRecords["compiler-before-native.json"],"after-native":rawRecords["compiler-after-native.json"]},
    original_acceptance_record:rawRecords["actual196-last1-acceptance.json"],original_attempt_record:rawRecords["attempt-result.json"],native_raw_records:rawRecords,separate_original_records:Object.fromEntries(separateNames.map((n,i)=>[n,norm((i===0?E.component_binding_original:E.host_input_validation_original).record)])),
    original_number_tokens:numberTokens,native_original_count:31,separate_original_count:2,
    accepted395:{root:norm(scope.parent395.root_adoption_record),peer:norm(scope.parent395.independent_review_record),original_stage03:norm(scope.parent395.original_stage03_record),full_original_context:oldStage.context_after,restored_current_epoch:base,prior_native_costs:prior,repeated_native_calls:0},
    reusable_context:{objects:4,files:11,identities:projection(epoch),complete_original_final_epoch:epoch,original_final_audit_record:rawRecords["stage-results/03-audit.json"],original_acceptance_record:rawRecords["actual196-last1-acceptance.json"],source_commit:e.source_commit,current_output_artifact:HR.current_primary_artifact,current_complete_binding_record:HR.current_complete_binding_record,binary_payloads_rehashed_by_this_review:false},
    costs:{prior_native_costs:prior,acceptance:a.native_costs,final_attempt:attempt.native_costs,group_caps:caps,full28_costs_included:false},
    ray_custody:{object:norm(ray.object.record),separate_delivery_complete:true,new_theorem_credit:0,native_context_installations:0},
    mathematical_scope:"For every supplied t,d,L with Canonical (orbit 196 t) d L and9 <= L, the nine column sums differ from [10,5,12,11,4,9,13,5,0]. No global196 palindrome/first-hit resolution is claimed.",
    independence:"Reviewer authored the outer host and reviewed the native actual-reader source. This is a separate original-data and full-statement review; Root readers, decoders and historical accepted native work were not invoked.",
    operations:{independent_actual_invocations:1,root_actual_reader_replays:0,decoder_invocations:0,native_invocations:0,historical_gates:0,provider_requests:0,archive_requests:0,synthetic_receipts:0,ref_mutations:0},
    current_binary_payloads_acquired:false,new_full_endpoints_matched:1,global_resolution:false,
    checks,check_count:checks.length
  };
}

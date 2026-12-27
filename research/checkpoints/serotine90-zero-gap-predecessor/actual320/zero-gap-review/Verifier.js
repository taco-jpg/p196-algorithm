function verifyOriginal320Interoperability(input) {
  const U=new Function(input.utility.body+";return P196RawDataBytes;")();
  const id=s=>U.rawIdentity(U.utf8Encode(s,U.LIMITS.logical_record_bytes));
  const pin=r=>({bytes:r.bytes,sha256:r.sha256,git_blob:r.git_blob??r.computed_git_blob});
  const equal=(a,b)=>U.equalLosslessValues(a,b);
  const keys=x=>Object.keys(x).sort();
  const exactSet=(a,b)=>equal([...a].sort(),[...b].sort());
  const num=x=>typeof x==="number"?x:Number(x.source);
  const checks=[];
  const check=(name,pass,detail)=>checks.push({name,pass:Boolean(pass),...(detail===undefined?{}:{detail})});
  const scope=JSON.parse(input.selected.spec),host=JSON.parse(input.selected.host_spec),execution=input.original_execution;
  const decoder=JSON.parse(input.raw_decoder),index=JSON.parse(input.raw_index),lines=input.original_log.split("\n");
  check("input schema",input.schema==="p196-actual320-complete-independent-evidence-input-v1");
  check("exact byte utility",id(input.utility.body).computed_git_blob===input.utility.git_blob);
  check("whole original log identity",id(input.original_log).computed_git_blob==="783b1a7883a1b3d59357d06fe7b524fefa10078e");
  check("original decoder record identity",id(input.raw_decoder).computed_git_blob==="2d2cd1ea56593a1172cf37488d07d2d632a79fa9");
  check("original37 index identity",id(input.raw_index).computed_git_blob==="2ef4b7be10e42a8adca571c45348af26537801e0");
  check("complete decoder status",decoder.status==="COMPLETE_HASH_JOINED_EXPORTED_MEMBERS"&&decoder.incomplete_transfers.length===0&&decoder.missing_members.length===0&&decoder.errors.length===0);
  check("original index execution",["source_commit","run_id","job_id","attempt"].every(k=>index[k]===execution[k]));
  const transfers=new Map();let begin=0,chunk=0,complete=0,unexpected=0;
  for(let lineNo=0;lineNo<lines.length;lineNo++){
    const m=lines[lineNo].match(/\bORIGINAL18_NATIVE_RAW_(BEGIN|CHUNK|COMPLETE|MISSING|ERROR) (\{.*\})\s*$/);
    if(!m)continue;
    const data=JSON.parse(m[2]);
    if(m[1]==="BEGIN"){
      begin++;check("unique raw transfer "+data.transfer,!transfers.has(data.transfer));
      transfers.set(data.transfer,{header:data,startLine:lineNo+1,chunks:[],complete:null});
    }else if(m[1]==="CHUNK"){
      chunk++;const t=transfers.get(data.transfer);check("chunk has preceding transfer "+data.transfer+"."+data.number,Boolean(t));
      if(t)t.chunks.push(data);
    }else if(m[1]==="COMPLETE"){
      complete++;const t=transfers.get(data.transfer);check("complete has exactly one begin "+data.transfer,Boolean(t)&&t.complete===null);
      if(t){t.complete=data;t.endLine=lineNo+1;}
    }else unexpected++;
  }
  check("exact37/43/37 raw markers",begin===37&&chunk===43&&complete===37&&unexpected===0);
  const raw={},data={},rawRecords={};let rawTotal=0,empty=0;
  for(const [transfer,t] of transfers){
    const h=t.header;
    check("raw header/completion identical "+h.member,equal(h,t.complete));
    check("raw exporter schema "+h.member,h.schema==="p196-original18-native-raw-export-file-v1"&&h.raw_bytes_not_reserialized===true&&h.chunk_bytes===32768);
    check("raw member safe unique "+h.member,!(h.member in raw)&&!h.member.startsWith("/")&&!h.member.split("/").some(x=>x==="."||x==="..")&&t.chunks.length===h.chunks);
    const parts=[];let offset=0;
    t.chunks.sort((a,b)=>a.number-b.number);
    for(let n=0;n<t.chunks.length;n++){
      const c=t.chunks[n],bytes=U.decodeCanonicalBase64(c.base64),r=U.rawIdentity(bytes);
      check("chunk position "+transfer+"."+n,c.number===n&&c.offset===offset&&c.member===h.member);
      check("chunk raw identity "+transfer+"."+n,equal(pin(r),pin(c.chunk_record)));
      check("chunk file join "+transfer+"."+n,equal(pin(c.file_record),pin(h.record))&&bytes.length<=32768&&bytes.length>0);
      parts.push(bytes);offset+=bytes.length;
    }
    const bytes=new Uint8Array(offset);let at=0;for(const p of parts){bytes.set(p,at);at+=p.length;}
    const actual=U.rawIdentity(bytes);
    check("complete raw file byte identity "+h.member,equal(pin(actual),pin(h.record)));
    const decoded=decoder.files.find(x=>x.member===h.member),indexed=index.files.find(x=>x.member===h.member);
    check("saved decoder exact raw join "+h.member,Boolean(decoded)&&U.equalBytes(bytes,U.decodeCanonicalBase64(decoded.base64))&&equal(pin(decoded.record),pin(actual)));
    check("published original index join "+h.member,Boolean(indexed)&&equal(pin(indexed.record),pin(actual)));
    check("original line/transfer joins "+h.member,decoded?.transfer===transfer&&decoded?.begin_line===t.startLine&&decoded?.complete_line===t.endLine);
    const text=U.utf8Decode(bytes);raw[h.member]=text;rawRecords[h.member]=pin(actual);
    if(h.member.endsWith(".json"))data[h.member]=U.parseLosslessJSON(text).value;
    rawTotal+=actual.bytes;if(actual.bytes===0)empty++;
  }
  check("complete37 raw map/630815bytes",Object.keys(raw).length===37&&rawTotal===630815&&decoder.raw_bytes===630815&&index.raw_byte_total===630815);
  check("all raw members agree",exactSet(keys(raw),decoder.files.map(x=>x.member))&&exactSet(keys(raw),index.files.map(x=>x.member)));
  const names=["01-replay","02-audit","03-replay","04-audit"];
  const expectedMembers=["attempt-result.json","compiler-before-native.json","compiler-after-native.json","interoperability-acceptance.json","parent25-validation.json"];
  for(const name of names)expectedMembers.push("stage-inputs/"+name+".json","stage-results/"+name+".json",...["started.json","process-result.json","stdout.bin","stderr.bin"].map(t=>"stages/"+name+"/"+t));
  for(const name of ["compiler-before-native","compiler-after-native"])expectedMembers.push(...["started.json","process-result.json","stdout.bin","stderr.bin"].map(t=>"stages/"+name+"/"+t));
  check("exact semantic37 file closure",exactSet(keys(raw),expectedMembers));
  check("selected component0259",id(input.selected.component).computed_git_blob==="0259b6b7be728c7d28f54e14c0af3c89dca3f99c");
  check("selected scopeadaac",id(input.selected.spec).computed_git_blob==="adaac70c5e7033e8f1205ea77e8afc17f5996043");
  check("selected final hostc53",id(input.selected.host).computed_git_blob==="c53a11812ad84a1415c505e361631a1b8a78bd44");
  check("selected hostspec56f6",id(input.selected.host_spec).computed_git_blob==="56f6be40bd6080a18c5ee4ae81f84abf205a9d3c");
  check("selected workflowab0b",id(input.selected.workflow).computed_git_blob==="ab0b262e0e3ad312b7a54ddeef5eb37a3e3dbe84");
  check("selected unchanged native engine",id(input.selected.engine).computed_git_blob==="c7b3fb7c2c39b77bf8826d68fd4e8aa46ac2e29a");
  check("original source checkout exact",input.original_log.includes("+"+execution.source_commit+":refs/remotes/origin/"+execution.branch));
  check("actual host hash gate command",input.original_log.includes('interop_host.py)\\"')||input.original_log.includes('interop_host.py)" = "c53a11812ad84a1415c505e361631a1b8a78bd44"'));
  function marker(name){
    const hits=lines.map(l=>{const at=l.indexOf(name+" {");return at<0?null:l.slice(at+name.length+1);}).filter(Boolean);
    check("one "+name+" summary",hits.length===1);return hits.length?JSON.parse(hits[0]):{};
  }
  const sourceGate=marker("RETAINED317_INTEROP_SOURCE"),custody=marker("RETAINED317_R95_CUSTODY"),compact=marker("RETAINED317_COMPACT25");
  check("actual source gate success",sourceGate.status==="EXACT_SOURCE_GATE_PASSED"&&sourceGate.source_commit===execution.source_commit&&sourceGate.selected_files===22&&sourceGate.source_compiles===0&&sourceGate.provider_requests===0);
  const a=data["interoperability-acceptance.json"],attempt=data["attempt-result.json"],parent=data["parent25-validation.json"];
  check("acceptance exact original blob",rawRecords["interoperability-acceptance.json"].git_blob==="b23a393db0fab522adb051b53f5b5d1568e5eef5");
  check("full native interoperability acceptance",a.schema==="p196-runtime36-two-object-r95-interoperability-acceptance-v1"&&a.status==="TWO_EXISTING_RUNTIME36_OBJECTS_REPLAYED_AND_FULL8_68_AUDITED_IN_EXACT_R95");
  for(const key of ["source_commit","base_commit","run_id","job_id","attempt"])check("actual execution binding "+key,a[key]===execution[key]);
  check("native4 full8/68",a.object_replays===2&&a.full_audit_files===2&&a.full_endpoints===8&&a.explicit_arguments===68&&a.stage_records.length===4);
  for(const key of ["source_compiles","new_mathematical_credit","parent_replays","provider_requests_by_component"])check("zero-count "+key,a[key]===0);
  check("zero ledger/key/trace boundary",a.canonical_keys===null&&a.canonical_ledger_written===false&&a.trace_synthesized===false&&a.whole_genuine_ledger_changed===false);
  check("attempt complete no failure",attempt.status===a.status&&attempt.failure===null&&attempt.parent25_validation_completed===true&&attempt.raw_export_errors.length===0);
  check("attempt exactly same accepted module map",equal(attempt.completed_candidate_modules,a.candidate_modules)&&equal(attempt.stage_records,a.stage_records));
  check("actual native aggregate below1800",Number.isFinite(num(a.aggregate_wall_seconds))&&num(a.aggregate_wall_seconds)>0&&num(a.aggregate_wall_seconds)<scope.limits.overall_wall_seconds);
  check("actual parent25 validation status",parent.schema==="p196-r95-parent25-input-validation-v1"&&parent.status==="EXACT_PARENT25_AND_RUNTIME_AUTHENTICATED"&&parent.runtime36_dependency_substitution===false);
  check("native317 exact parent authority",equal(a.parent_authority,scope.admitted_parent)&&equal(parent.parent,scope.admitted_parent));
  const old=U.parseLosslessJSON(input.parent317.raw_acceptance).value,oldRoot=JSON.parse(input.parent317.root_admission);
  check("old317 acceptance identity",equal(pin(id(input.parent317.raw_acceptance)),pin(scope.admitted_parent.acceptance_record)));
  check("old317 Root scoped identity",equal(pin(id(input.parent317.root_admission)),pin(scope.admitted_parent.root_admission_record)));
  check("parent raw historical context epoch literal",equal(parent.historical_context_records,old.final_context_records));
  check("parent source/byte map full60",equal(Object.fromEntries(Object.entries(parent.restored_context_records).map(([p,r])=>[p,pin(r)])),oldRoot.retained_context));
  check("historical versus restored epoch qualified",parent.different_restoration_stat_epoch_expected===true);
  check("complete parent60 and25",Object.keys(parent.restored_context_records).length===60&&Object.keys(a.retained25_objects).length===25);
  check("same whole317 carrier across boundary",equal(parent.whole_carrier_record,a.whole_carrier_retained)&&a.whole_carrier_retained.bytes===scope.admitted_parent.carrier_record.bytes&&a.whole_carrier_retained.sha256===scope.admitted_parent.carrier_record.sha256);
  check("exact carried R95 manifest",parent.runtime_manifest.sha256===scope.runtime.manifest_sha256&&a.runtime_manifest_sha256===scope.runtime.manifest_sha256);
  check("R95 Foundation unchanged",a.final27_objects["P196.Foundations.LychrelDigitSums"].sha256==="a36f2fafd9f443e52f4a0fcc442f94d2c1d1c9ad2529c696a3682942791f84a4");

  const contextRoot="/home/runner/work/_temp/p196-original18-standalone/context";
  const runtimeRoot="/home/runner/work/_temp/p196-retained317-exact-r95-runtime/";
  const expectedEnv={KERNEL_REPLAY_BATCH_SIZE:"1",KERNEL_REPLAY_JOBS:"1",LC_ALL:"C",LEAN_NUM_THREADS:"1",
    LEAN_PATH:contextRoot,LEAN_SYSROOT:runtimeRoot+"runtime/toolchain",
    PATH:runtimeRoot+"runtime/toolchain/bin:/bin:/usr/bin",TMPDIR:"/home/runner/work/_temp"};
  const flags=["-j1","-DautoImplicit=false","-DElab.async=false","-DwarningAsError=true"];
  function processCheck(name,expectedCommand){
    const r=data["stages/"+name+"/process-result.json"],start=data["stages/"+name+"/started.json"];
    check(name+" process and start schema",r.schema==="p196-original18-owned-stage-result-v1"&&start.schema==="p196-original18-owned-stage-start-v1");
    check(name+" source/name",r.source_commit===execution.source_commit&&start.source_commit===execution.source_commit&&r.name===name&&start.name===name);
    check(name+" strict command",equal(r.command,expectedCommand)&&equal(start.command,expectedCommand));
    check(name+" cwd/environment",r.cwd===contextRoot&&start.cwd===contextRoot&&equal(r.environment,start.environment)&&Object.entries(expectedEnv).every(([k,v])=>r.environment[k]===v));
    check(name+" PASS/zero return/no failure",r.status==="PASS"&&r.returncode===0&&r.failure===null&&start.status==="STARTED");
    check(name+" no timeout/warning/residual process",r.timed_out===false&&r.warning_seen===false&&r.residual_group_after_leader_exit===false&&r.interrupted_signal===null&&r.cleanup_error===null);
    check(name+" raw streams complete",r.raw_streams_complete===true&&r.stream_limit_exceeded===false&&r.raw_stdout==="stdout.bin"&&r.raw_stderr==="stderr.bin");
    check(name+" exact stdout byte record",equal(pin(r.stdout),rawRecords["stages/"+name+"/stdout.bin"]));
    check(name+" exact stderr byte record",equal(pin(r.stderr),rawRecords["stages/"+name+"/stderr.bin"]));
    check(name+" stderr is actually empty",raw["stages/"+name+"/stderr.bin"]==="");
    check(name+" unchanged resources",r.virtual_memory_bytes===8589934592&&r.default_stack_unchanged===true&&equal(r.cpu_affinity,[0])&&equal(start.cpu_affinity,r.cpu_affinity));
    check(name+" measured finite time",Number.isFinite(num(r.elapsed_seconds))&&num(r.elapsed_seconds)>0&&num(r.elapsed_seconds)<=num(r.timeout_seconds)&&num(r.overall_remaining_seconds)>0&&num(r.overall_remaining_seconds)<=1800&&num(r.cpu_remaining_seconds)>0&&num(r.cpu_remaining_seconds)<=1800);
    check(name+" start/process budget join",equal(r.timeout_seconds,start.timeout_seconds)&&equal(r.overall_remaining_seconds,start.overall_remaining_seconds)&&equal(r.cpu_remaining_seconds,start.cpu_remaining_seconds));
    check(name+" stream file paths",start.raw_stdout===r.raw_stdout&&start.raw_stderr===r.raw_stderr);
    return r;
  }
  for(const phase of ["before-native","after-native"]){
    const name="compiler-"+phase,c=data[name+".json"],r=processCheck(name,[runtimeRoot+scope.runtime.lean_relative_path,"--version"]);
    check(name+" exact observation",c.schema==="p196-original18-exact-compiler-observation-v1"&&c.status==="EXACT_VERSION_PASSED"&&c.phase===phase&&c.stderr_used_for_version===false);
    check(name+" identical embedded process",equal(c.process,r)&&equal(c.command,r.command));
    check(name+" exact stdout/version",raw["stages/"+name+"/stdout.bin"]===scope.runtime.expected_version+"\n"&&c.version===scope.runtime.expected_version);
    check(name+" exact R95 Lean binary",c.lean_identity.sha256===scope.runtime.lean_sha256&&c.lean_identity.bytes===8880&&c.process.timeout_seconds===30);
    check(name+" acceptance observation join",equal(a.compiler_observations[phase],c));
  }
  check("Lean executable preserved across version phases",equal(data["compiler-before-native.json"].lean_identity,data["compiler-after-native.json"].lean_identity));
  let expectedContext={...parent.restored_context_records},totalArguments=0,totalEndpoints=0;
  const finalModules=[...scope.parent_contract.modules];
  for(let i=0;i<2;i++){
    const row=scope.targets[i],module=row.module,candidate=a.candidate_modules[module];
    const source=input.selected.sources.find(x=>x.relative===row.source.path),audit=input.selected.sources.find(x=>x.relative===row.audit.path);
    check(module+" literal supplied source/audit",equal(pin(id(source.body)),pin(row.source))&&equal(pin(id(audit.body)),pin(row.audit)));
    check(module+" actual existing-candidate status",candidate.status==="EXISTING_RUNTIME36_OBJECT_REPLAY_AND_FULL_AUDIT_PASSED_IN_R95");
    check(module+" exact source/audit metadata",equal(candidate.source,row.source)&&equal(candidate.audit,row.audit));
    check(module+" original capsule and full payload records",equal(candidate.original_capsule,row.capsule)&&equal(candidate.original_payloads,row.payload_members));
    check(module+" complete actual caller types",equal(candidate.full_statements,row.full_statements));
    check(module+" no new proof/key/ledger/trace",candidate.new_mathematical_credit===0&&candidate.canonical_replay_key===null&&candidate.ledger_written===false&&candidate.trace===null);
    const endpointSet=row.full_statements.map(x=>x.endpoint);
    check(module+" target endpoints exact",equal(row.endpoints,endpointSet)&&row.full_statements.length===[3,5][i]);
    const sourceImports=Array.from(source.body.matchAll(/^import (\S+)$/gm),x=>x[1]);
    check(module+" exact source imports",equal(sourceImports,row.imports));
    for(const st of row.full_statements){
      check(st.endpoint+" full source header",source.body.split(st.public_header).length-1===1);
      check(st.endpoint+" full imported example",audit.body.split(st.full_header+":= by").length-1===1);
      check(st.endpoint+" explicit full caller arity",st.argument_names.length===st.explicit_arguments);
      const escaped=st.endpoint.replace(/[.*+?^$()|[\]\\]/g,"\\$&");
      const call=new RegExp("exact\\s+"+escaped+"\\s+"+st.argument_names.join("\\s+")+"(?=\\s|$)");
      check(st.endpoint+" exact caller argument order",call.test(audit.body));
      check(st.endpoint+" printed axiom request",audit.body.includes("#print axioms "+st.endpoint));
      totalArguments+=st.explicit_arguments;totalEndpoints++;
    }
    for(const payload of row.payload_members){
      check(module+" original authenticated payload "+payload.path,equal(parent.candidate_payloads[payload.path],pin(payload.identity)));
    }
    const objectPin=row.payload_members.find(x=>x.path.endsWith(".olean")).identity;
    const ileanPin=row.payload_members.find(x=>x.path.endsWith(".ilean")).identity;
    check(module+" same original .olean identity",equal(pin(candidate.object),pin(objectPin)));
    check(module+" same original .ilean identity",equal(pin(candidate.ilean),pin(ileanPin)));
    const first=data["stage-results/"+names[i*2]+".json"];
    const newPaths=[row.context_source,row.context_audit,row.context_ilean,row.context_object];
    check(module+" exactly four installed additions",exactSet(keys(first.context_before).filter(k=>!(k in expectedContext)),newPaths)&&Object.keys(first.context_before).length===64+4*i);
    for(const [path,oldRecord] of Object.entries(expectedContext))check(module+" preserved previous epoch "+path,equal(first.context_before[path],oldRecord));
    check(module+" installed source/audit bytes",equal(pin(first.context_before[row.context_source]),pin(row.source))&&equal(pin(first.context_before[row.context_audit]),pin(row.audit)));
    check(module+" installed object/ilean bytes",equal(first.context_before[row.context_object],candidate.object)&&equal(first.context_before[row.context_ilean],candidate.ilean));
    expectedContext=first.context_before;
    for(let j=0;j<2;j++){
      const name=names[2*i+j],kind=j===0?"replay":"audit";
      const result=data["stage-results/"+name+".json"],stageInput=data["stage-inputs/"+name+".json"];
      const command=kind==="replay"?[runtimeRoot+scope.runtime.checker_relative_path,"-v",module]:
        [runtimeRoot+scope.runtime.lean_relative_path,...flags,"--root="+contextRoot,row.context_audit];
      const process=processCheck(name,command);
      check(name+" original stage identity join",equal(pin(a.stage_records[2*i+j].record),rawRecords["stage-results/"+name+".json"]));
      check(name+" PASS exact module/kind",result.schema==="p196-runtime36-r95-object-interoperability-stage-v1"&&result.status==="PASS"&&result.module===module&&result.kind===kind&&result.error===null);
      check(name+" stage command/process join",equal(result.command,command)&&equal(result.process,process));
      check(name+" source/audit/capsule input join",stageInput.module===module&&stageInput.kind===kind&&equal(stageInput.source,row.source)&&equal(stageInput.audit,row.audit)&&equal(stageInput.original_capsule,row.capsule));
      check(name+" literal whole full statements",equal(stageInput.full_statements,row.full_statements)&&equal(stageInput.original_payload_members,row.payload_members));
      check(name+" exact before/after same object epoch",equal(result.context_before,expectedContext)&&equal(result.context_after,expectedContext)&&equal(stageInput.context_before,expectedContext));
      check(name+" exact direct imports",exactSet(keys(result.direct_dependency_objects),row.imports)&&equal(stageInput.direct_dependency_objects,result.direct_dependency_objects));
      for(const imported of row.imports)check(name+" actual dependency object "+imported,equal(result.direct_dependency_objects[imported],expectedContext[imported.replaceAll(".","/")+".olean"]));
      check(name+" immutable Runtime36 provenance",equal(result.original_Runtime36_capsule,row.capsule));
      check(name+" zero new compilation/math",result.source_compiles===0&&result.new_mathematical_credit===0&&stageInput.new_mathematical_credit===0&&stageInput.source_compilation===false);
      check(name+" no ledger/key/trace",result.canonical_replay_key===null&&result.ledger_written===false&&result.trace===null);
      if(kind==="audit"){
        check(name+" external audit wall60",process.timeout_seconds===60);
        const observed={};
        for(const match of raw["stages/"+name+"/stdout.bin"].matchAll(/'([^']+)' depends on axioms:\s*\[([^\]]*)\]/g))
          observed[match[1]]=match[2].split(",").map(x=>x.trim()).filter(Boolean).sort();
        check(name+" all exact endpoint axiom reports",exactSet(keys(observed),endpointSet)&&equal(observed,row.expected_axioms));
        check(name+" reported axiom maps are exact",equal(observed,result.observed_axioms)&&equal(observed,candidate.observed_axioms));
        check(name+" allowed three axioms only",Object.values(observed).every(xs=>equal(xs,["Classical.choice","Quot.sound","propext"])));
      }else{
        check(name+" replay stdout exact module",raw["stages/"+name+"/stdout.bin"]==="replaying "+module+"\n"&&result.observed_axioms===null);
      }
    }
    finalModules.push(module);
  }
  check("derived full8/68",totalArguments===68&&totalEndpoints===8);
  check("full68 final context exactly joined",equal(a.final68_context_records,expectedContext)&&Object.keys(expectedContext).length===68);
  check("full27 final module set",exactSet(keys(a.final27_objects),finalModules)&&Object.keys(a.final27_objects).length===27);
  for(const [module,record] of Object.entries(a.final27_objects))
    check("final same-object context join "+module,equal(record,a.final68_context_records[module.replaceAll(".","/")+".olean"]));
  for(const [module,record] of Object.entries(a.retained25_objects))
    check("retained original25 epoch "+module,equal(record,parent.restored_context_records[module.replaceAll(".","/")+".olean"])&&equal(record,a.final27_objects[module]));
  check("no synthetic context trace/hash/ledger",keys(a.final68_context_records).every(p=>!p.endsWith(".trace")&&!p.endsWith(".hash")&&!p.includes("kernel-replay-ok")));
  check("all parent60 epoch members preserved",Object.entries(parent.restored_context_records).every(([p,r])=>equal(r,a.final68_context_records[p])));
  check("allowed source scope no future fresh2",!keys(a.final27_objects).some(m=>m.includes("ZeroGapFourIncomingTenFour")));
  const out=input.observed_outputs;
  check("complete primary custody summary",custody.status==="COMPLETE_OUTPUT_INVENTORY"&&custody.custody_errors===0&&custody.unverified_files===0&&custody.whole317_verified===true&&custody.native_acceptance===false&&custody.files===410);
  check("actual one endpoint/storage and metadata",equal(custody.request_counts,{current_job_metadata_requests:1,parent_archive_endpoint_requests:1,parent_storage_transfers:1}));
  check("exact unacquired primary binding pin",equal(pin(custody.binding_record),pin(out.primary.binding_record)));
  check("compact summary exact parent25 slice",compact.status==="EXACT_COMPACT25_SELECTION_READY"&&compact.files===211&&compact.bytes===622352851&&compact.new_mathematical_credit===0&&compact.cap_bytes===1610612736);
  for(const [label,record] of [["primary",out.primary],["compact",out.compact]]){
    check(label+" actual upload id/bytes",input.original_log.includes("Final size is "+record.bytes+" bytes. Artifact ID is "+record.artifact_id));
    check(label+" actual uploaded archive SHA",input.original_log.includes("SHA256 digest of uploaded artifact zip is "+record.sha256));
    check(label+" actual file inventory count",input.original_log.includes("there will be "+record.zip_files+" files uploaded"));
  }
  check("raw compact selection not invented",out.compact.selection_record===null&&out.payloads_acquired_by_reviewer===false&&out.current_binding_body_acquired===false);
  check("separate primary411 versus compact212",out.primary.payloads+1===out.primary.zip_files&&out.compact.selected_files+1===out.compact.zip_files);
  check("runtime authorship disclosed",typeof input.authorship_disclosure==="string"&&input.authorship_disclosure.includes("authored the runtime component/host"));
  check("no reviewer original/native/ref action",input.exclusions.original_log_calls_by_reviewer===0&&input.exclusions.archive_acquisitions_by_reviewer===0&&input.exclusions.native_reruns===0&&input.exclusions.ref_actions===0);
  const failed=checks.filter(x=>!x.pass);
  return {schema:"p196-actual320-scoped-interoperability-evidence-checks-v1",
    status:failed.length?"FAIL_SCOPED_NATIVE_EVIDENCE":"PASS_SCOPED_EXISTING2_R95_FULL8_68",
    check_count:checks.length,failed_count:failed.length,checks,
    scope:{existing_modules:2,source_compiles:0,object_replays:2,full_audits:2,full_endpoints:8,explicit_arguments:68,parent_objects:25,final_objects:27,parent_context:60,final_context:68,new_mathematical_credit:0},
    raw:{files:Object.keys(raw).length,bytes:rawTotal,empty_members:empty,begin,chunk,complete},
    final27_objects:Object.fromEntries(Object.entries(a.final27_objects).map(([m,r])=>[m,pin(r)])),
    final68_context:Object.fromEntries(Object.entries(a.final68_context_records).map(([p,r])=>[p,pin(r)])),
    actual_compatibility_scope:"Only the two existing exact Runtime36 payload pairs in this exact admitted R95 parent25 context; no blanket compatibility or new proof credit.",
    qualification:"Current primary/compact ZIP bytes, full current primary binding and compact selection were not acquired by this reviewer."};
}

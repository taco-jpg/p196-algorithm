function reviewFoundationFull93ActualControlsSource(I,U) {
  const checks=[];
  const need=(v,m)=>{if(!v)throw Error("Independent full93 source: "+m);checks.push(m);};
  const eq=(a,b,m)=>need(U.equalLosslessValues(a,b),m);
  const norm=r=>({bytes:r.bytes??r.size,computed_git_blob:r.computed_git_blob??r.git_blob,sha256:r.sha256});
  const id=s=>U.rawIdentity(U.utf8Encode(s,33554432));
  const auth=(p,label)=>{need(p&&typeof p.body==="string",label+" complete body");eq(id(p.body),norm(p.record),label+" complete byte identity");return p.body;};
  const has=(s,t,m)=>need(s.includes(t),m);
  const only=(s,t,m)=>need(s.split(t).length===2,m);
  const block=(s,a,b)=>{const x=s.indexOf(a),y=s.indexOf(b,x+a.length);need(x>=0&&y>x,"Exact bounded source block "+a);return s.slice(x,y);};
  need(I&&I.schema==="p196-foundation-full93-independent-source-input-v1","Exact independent source-input schema");
  const O=JSON.parse(auth(I.original_input,"Complete original411 source input"));
  need(norm(I.original_input.record).computed_git_blob==="973ef5de87455258e00a1b9cca53451ecb8a0788","Frozen original source input pin");
  const A=JSON.parse(auth(I.original_index,"Complete original411 source index"));
  need(norm(I.original_index.record).computed_git_blob==="fdcd184aae301137afe17245b4c5e7f17473a453","Frozen original index pin");
  need(O.schema==="p196-foundation-full93-actual-controls-source-input-v1"&&O.pool.length===25,"Complete original source pool");
  O.pool.forEach((p,i)=>auth(p,"Original pool "+i));
  const F=Object.fromEntries(Object.entries(O.selected).map(([k,n])=>[k,O.pool[n]]));
  const P=Object.fromEntries(Object.entries(O.dependencies).map(([k,n])=>[k,O.pool[n]]));
  const native=F["VerifyNativeActual.js"].body,decoder=F["DecodeHostBindings.js"].body,generic=F["DecodeNativeRaw.js"].body;
  const scope=JSON.parse(P.native_scope.body),binding=JSON.parse(P.native_template.body);
  const producer=P.native_controller.body,engine=P.native_engine.body,exporter=P.native_exporter.body;
  const producerOut=JSON.parse(P.native_output_contract.body),out=JSON.parse(F["OutputContract.json"].body);
  const nativeTemplate=JSON.parse(F["NativeInput.template.json"].body);
  const hostTemplate=JSON.parse(F["HostInput.template.json"].body);
  const fixedPins={
    "VerifyNativeActual.js":"700a3565e532a00d2466a35fed6d2b1cc6043810",
    "DecodeHostBindings.js":"99f6cc9474da1d3d281b824473691db15113f241",
    "DecodeNativeRaw.js":"f0b23dd08e96aaad9b3dd705396340ac211bfee1",
    "RawDataBytes.js":"1d78ea55b85fed2cc301e3a398b0a5569ad07dfa",
    "NativeInput.template.json":"7640f08e03f68b57db9dc355da3e56042412a59a"
  };
  for(const[k,p]of Object.entries(fixedPins))need(norm(F[k].record).computed_git_blob===p,"Exact literal selected "+k);
  need(norm(P.native_controller.record).computed_git_blob==="a02502cb75274abeedab9f8bde82592fed8675a0","Exact frozen producer");
  need(norm(P.native_scope.record).computed_git_blob==="7e1852c933a6c9db6e76d712cbcadd9e88443432","Exact scope");
  need(norm(P.native_template.record).computed_git_blob==="b7835502248a22725001c504a094659da27df04d","Exact inactive binding");
  need(norm(P.native_engine.record).computed_git_blob==="c7b3fb7c2c39b77bf8826d68fd4e8aa46ac2e29a","Literal strict native engine");
  need(norm(P.native_exporter.record).computed_git_blob==="690777b2d99c3ea6284581dbe5f4f1c423d58e91","Literal native raw exporter");
  function inverse(v,pool,label) {
    let stages=0;
    for(const p of v.pairs){
      let before=p.before_exists?pool[p.before_ref].body:"",s=before;
      for(const [j,t]of p.stages.entries()){
        need(Number.isSafeInteger(t.position)&&t.position>=0&&typeof t.before==="string"&&typeof t.after==="string",label+" bounded stage "+p.path+"/"+j);
        need(s.slice(t.position,t.position+t.before.length)===t.before,label+" exact forward span "+p.path+"/"+j);
        s=s.slice(0,t.position)+t.after+s.slice(t.position+t.before.length);stages++;
      }
      need(s===pool[p.after_ref].body,label+" whole forward body "+p.path);
      for(let j=p.stages.length-1;j>=0;j--){
        const t=p.stages[j];need(s.slice(t.position,t.position+t.after.length)===t.after,label+" exact reverse span "+p.path+"/"+j);
        s=s.slice(0,t.position)+t.before+s.slice(t.position+t.after.length);
      }
      need(s===before,label+" whole reverse body "+p.path);
    }
    need(stages===v.counts.stages,label+" exact total stages");
    return {pairs:v.pairs.length,stages,positions:v.counts.positions};
  }
  const V=O.inverse_structure;
  eq(V.counts,{pairs:9,stages:58,positions:58,literal_pairs:2,creations:4},"Original9/58 complete inverse counts");
  const invRaw=JSON.stringify({schema:V.schema,status:V.status,pool:O.pool.slice(0,O.inverse_pool_entries),pairs:V.pairs,counts:V.counts,qualification:V.qualification},null,2)+"\n";
  eq(id(invRaw),norm(O.inverse_record),"Whole original construction inverse identity");
  const originalInverse=inverse(V,O.pool,"Original controls");
  for(const p of V.pairs)need(O.selected[p.path]===p.after_ref,"Inverse selects exact output "+p.path);
  const oldNative=O.pool[O.donors.native].body;
  need(block(native,"  const numericLexeme =","  require(obj(input)")===block(oldNative,"  const numericLexeme =","  require(obj(input)"),"Lossless timing/fingerprint primitives preserved literally");
  need(block(native,"  function checkProcess(","  function printed(")===block(oldNative,"  function checkProcess(","  function printed("),"Process-schema, streams, resource and command checks preserved literally");
  need(!/accepted_next18|accepted_a0|AZeroFull|parent_context_files:66|parent_objects:27|ROOT_BOUND_ACCEPTED_NEXT18|full34-parent-validation/.test(native),"No stale accepted349/A0/parent27 native assertion");
  need(scope.schema==="p196-compact25-foundation-full93-spec-v1"&&scope.targets.length===2,"Exact Foundation-only two-target scope");
  eq(scope.targets.map(t=>t.full_statements.map(s=>s.explicit_arguments)),[[24],[25,44]],"Complete full24/full25/full44 arities");
  eq(scope.counts,{fresh_modules:2,new_full_endpoints:3,explicit_arguments:93,source_compiles:2,same_object_replays:2,full_audit_files:2,native_stages:6,retained_parent_objects:25,retained_parent_context_files:60,new_fixed_source_audit_files:4,initial_context_files:64,final_context_objects:27,final_context_files:66,accepted_dependency_compiles:0,accepted_dependency_replays:0,infrastructure_compiles:0,canonical_ledger_entries_added:0,primary_explicit_arguments:93,supplemental_explicit_arguments:0,full_audit_examples:3},"Exact frozen full93 counts");
  eq(scope.native_group_caps,{wall_seconds:1200,cpu_seconds:1200},"One finite1200 wall/CPU group");
  eq(scope.prior_native_costs,{attempts:0,wall_seconds:0,cpu_seconds:0},"Zero prior full93 attempt/debit");
  need(scope.limits.virtual_memory_bytes===8589934592&&scope.limits.one_cpu===true&&scope.limits.threads===1&&scope.limits.per_audit_wall_seconds===60&&scope.limits.cleanup_wall_seconds===3&&scope.limits.compiler_version_wall_seconds===30,"Strict8GiB/j1/audit60/cleanup3/compiler30");
  need(scope.limits.overall_wall_seconds===1800&&scope.limits.overall_cpu_seconds===1800,"Recorded nominal limits retained below conservative group cap");
  eq(scope.allowed_axioms,["Classical.choice","Quot.sound","propext"],"Frozen standard axiom allowlist");
  const fullInterfaces=[];
  for(const t of scope.targets){
    eq(t.imports,["P196.Foundations.LychrelDigitSums"],"Only Foundation direct import "+t.module);
    need(!scope.parent_contract.modules.includes(t.module),"Fresh target cannot replace accepted module "+t.module);
    eq(t.source_axiom_endpoints,t.endpoints,"Source axiom endpoint set "+t.module);
    eq(t.audit_axiom_endpoints,t.endpoints,"Audit axiom endpoint set "+t.module);
    eq(t.source_print_names,t.endpoints.map(s=>s.split(".").pop()),"Literal source print names "+t.module);
    need(t.audit_examples===t.endpoints.length&&t.supplemental_explicit_arguments===0&&t.supplemental_statements.length===0,"Only complete primary audit calls "+t.module);
    for(const s of t.full_statements){
      const names=s.complete_public_binders.flatMap(b=>b.slice(1,b.indexOf(":")).trim().split(/\s+/));
      eq(names,s.argument_names,"Whole public binder argument order "+s.endpoint);
      need(names.length===s.explicit_arguments&&new Set(names).size===names.length,"Exact distinct explicit argument count "+s.endpoint);
      const call=s.full_call.trim().split(/\s+/);eq(call,["exact",s.endpoint,...names],"Literal fully qualified full audit application "+s.endpoint);
      const short=s.endpoint.split(".").pop(),normalize=s=>s.replace(/\s+/g,"");
      need(normalize(s.public_header.replace("theorem "+short,"example"))===normalize(s.full_header),"Complete public/audit type correspondence "+s.endpoint);
      need(s.full_block.includes(s.full_header+s.header_delimiter)&&s.full_block.includes(s.full_call),"Complete full audit block "+s.endpoint);
      need(s.audit_git_blob===(t.audit.git_blob??t.audit.computed_git_blob),"Audit identity per full interface "+s.endpoint);
      fullInterfaces.push({module:t.module,endpoint:s.endpoint,arguments:s.explicit_arguments,source:norm(t.source),audit:norm(t.audit),full_statement:s});
    }
  }
  need(fullInterfaces.length===3&&fullInterfaces.reduce((n,r)=>n+r.arguments,0)===93,"Three complete interfaces total93");
  const base=Object.keys(scope.parent_context).sort(),modules=scope.parent_contract.modules;
  need(base.length===60&&modules.length===25&&base.filter(p=>p.endsWith(".olean")).length===25,"Exact fixed base25/60");
  for(const m of modules)need(base.includes(m.replace(/\./g,"/")+".olean"),"Accepted base object path "+m);
  const texts=scope.targets.flatMap(t=>[t.context_source,t.context_audit]),objects=scope.targets.map(t=>t.context_object);
  need(texts.length===4&&new Set([...base,...texts]).size===64&&texts.every(p=>!base.includes(p)),"Exact initial25/64 source/audit paths");
  need(new Set([...base,...texts,...objects]).size===66&&objects.every(p=>![...base,...texts].includes(p)),"Exact final27/66 path set");
  const nativeFields=["host_controller_record","host_run_binding_record","original_job_log_record","decoder_record","host_source_review","host_actual_output_review","source_commit","base_commit","run_id","job_id","attempt","terminal_outcome","workflow_name","job_name","os_defpath","runner_temp","root_component_binding","effective_component_binding","compact_parent_expected","raw_file_records"];
  eq(Object.keys(nativeTemplate.external_expected),nativeFields,"Exact20 mandatory current native externals");
  need(nativeFields.every(k=>nativeTemplate.external_expected[k]===null)&&nativeTemplate.raw_files&&Object.keys(nativeTemplate.raw_files).length===0,"All20 native externals remainNULL and the original-file map is empty");
  eq(norm(nativeTemplate.fixed_scope.record),norm(P.native_scope.record),"Native template exact scope");
  eq(norm(nativeTemplate.fixed_binding_template.record),norm(P.native_template.record),"Native template exact inactive binding");
  need(nativeTemplate.fixed_scope.body===P.native_scope.body&&nativeTemplate.fixed_binding_template.body===P.native_template.body,"Template whole fixed source bodies");
  const success=[];
  for(const n of ["compiler-before-native","compiler-after-native"]){
    for(const suffix of ["started.json","process-result.json","stdout.bin","stderr.bin"])success.push("stages/"+n+"/"+suffix);
    success.push(n+".json");
  }
  const stages=[];
  for(let ti=0;ti<2;ti++)for(let k=0;k<3;k++){
    const kind=["compile","replay","audit"][k],name=String(3*ti+k+1).padStart(2,"0")+"-"+kind;
    stages.push({name,kind,module:scope.targets[ti].module});
    for(const suffix of ["started.json","process-result.json","stdout.bin","stderr.bin"])success.push("stages/"+name+"/"+suffix);
    success.push("stage-inputs/"+name+".json","stage-results/"+name+".json");
  }
  success.push("foundation-full93-parent-validation.json","foundation-full93-acceptance.json","attempt-result.json");
  need(success.length===49&&new Set(success).size===49,"Exactly49 original native names independently derived");
  eq(producerOut.original_export.success_files,success,"Producer output original49 literal membership");
  eq(out.native_raw.success_files,success,"Control contract same original49");
  need(producerOut.original_export.chunk_raw_bytes===32768&&producerOut.original_export.success_file_count===49,"Unchanged native raw chunk/49 count");
  const literalHostList=JSON.parse(F["VerifyHostBoundary.js"].body.match(/const expectedNativeMembers=(\[[^\n]*\]);/)[1]);
  eq(literalHostList,success,"Outer control same native49 ordered set");
  const nGuards=[
    ["keys(input.raw_files,Object.keys(e.raw_file_records)","Every original file map is externally joined"],
    ['require(expectedSuccess.includes(name)',"Unexpected current members rejected"],
    ['U.assertIdentity(U.rawIdentity(bytes),p,name+" exact original bytes")',"Whole actual raw bytes authenticated"],
    ['U.parseLosslessJSON(U.utf8Decode(bytes))',"Actual original JSON parsed losslessly"],
    ['item.parts.length <= 512',"Bounded alternate original part transport"],
    ['part.offset===offset',"Original part offsets are gapless"],
    ['require(offset===p.bytes',"Incomplete part assembly rejected"],
    ['missingSuccess.length===0',"Full success requires all49 originals"],
    ['keys(root,Object.keys(inactive)',"No undeclared native binding fields"],
    ['["input_root","runtime_root","whole_current_carrier_custody"].includes(k)',"Only three materialization substitutions"],
    ['same(root.compact_parent,e.compact_parent_expected',"Genuine external compact authority required"],
    ['cwd=e.runner_temp+"/p196-original18-standalone/context"',"Literal inherited current work directory"],
    ['"-j1","-DautoImplicit=false","-DElab.async=false","-DwarningAsError=true"',"Strict exact Lean flags"],
    ['env.PATH===runtime+"/runtime/toolchain/bin:"+e.os_defpath',"PATH derives from exact observed base path"],
    ['start.virtual_memory_bytes===8589934592',"Native8GiB start observation"],
    ['start.cpu_affinity.length===1',"Exactly one observed CPU"],
    ['between(start.overall_remaining_seconds,0,availableGroupWall',"Cumulative wall availability checked"],
    ['between(start.cpu_remaining_seconds,1,availableGroupCPU',"Cumulative CPU availability checked"],
    ['byStage[name].kind==="audit"?60:1800',"Audit60 and nominal stage caps retained"],
    ['p.warning_seen===false',"Warnings rejected"],
    ['p.residual_group_after_leader_exit===false',"Residual native process rejected"],
    ['keys(out,row.endpoints',"Exact fully qualified queried endpoints"],
    ['scope.allowed_axioms.includes(x)',"Only standard pinned axioms"],
    ['!own(out,m[1])',"Duplicate axiom observations rejected"],
    ['same(attempted,stageNames.slice(0,attempted.length)',"Only contiguous native stage prefix"],
    ['si.full_interface_count===(kind==="audit"?row.endpoints.length:null)',"Full imported caller count"],
    ['same(r.direct_dependency_objects[dep],r.context_before',"Dependency is the same actual parent object epoch"],
    ['same(si.context_before,r.context_before',"Whole stage input/before epoch identity"],
    ['same(r.process,p',"Embedded and separate process originals agree"],
    ['same(c.process,p',"Compiler embeds the same separate process original"],
    ['scope.runtime.expected_version',"Pinned exact compiler version"],
    ['scope.runtime.lean_sha256',"Pinned R95 compiler executable identity"],
    ['["before-native"].lean_identity,observedCompilers["after-native"].lean_identity',"Before/after exact compiler epoch"],
    ['keys(baseEpoch,Object.keys(scope.parent_context)',"Complete60 parent path set"],
    ['pinned(baseEpoch[path],expected',"Parent restoration bytes use fixed authority"],
    ['same(initial[path],baseEpoch[path]',"Initial preserves restored original parent epoch"],
    ['same(r.context_before,epoch',"All native stages chain exact epochs"],
    ['keys(after,[...Object.keys(epoch),path]',"Compilation adds only one current object"],
    ['same(r.context_after,epoch',"Replay/audit preserve whole context"],
    ['same(stages[String(sr.number-2).padStart(2,"0")+"-compile"].observed_axioms,r.observed_axioms',"Source/full imported audit axiom equality"],
    ['r.canonical_replay_key===null&&r.ledger_written===false&&r.trace_synthesized===false',"No fabricated ledger/trace/key"],
    ['full_component_admission:false',"Failure diagnostics withhold full admission"],
    ['no_missing_context_or_stream_reconstructed:true',"Missing observations never synthesized"],
    ['keys(observedCompilers,["before-native","after-native"]',"Success requires both compiler originals"],
    ['same(a.final_context_records,finalEpoch',"Acceptance retains complete final66 epoch"],
    ['same(a.current_stage_records,attempt.completed_stage_records',"Acceptance and attempt reference same six originals"],
    ['same(fresh.full_statements,row.full_statements',"Literal complete full24/full25/full44 statements retained"],
    ['same(fresh.source_observed_axioms,stages',"Accepted source-query map joined"],
    ['same(fresh.observed_axioms,stages[auditName].observed_axioms',"Accepted full-audit axiom map joined"],
    ['same(attempt.accepted_fresh_modules,a.fresh_modules',"Final accepted maps agree"],
    ['final_cpu_measurement:null',"No invented final CPU measurement"],
    ['host_custody_or_archive_authenticated_by_this_verifier:false',"Native checker does not claim outer/archive inspection"],
    ['binary_payloads_acquired_or_authenticated_by_this_verifier:false',"Original receipts do not imply binary acquisition"]
  ];
  nGuards.forEach(([snippet,label])=>has(native,snippet,label));
  need(native.indexOf('if(e.terminal_outcome==="FAILURE")')<native.indexOf('status:"MATCHED_FOUNDATION_FULL93_COMPONENT_ORIGINALS_PENDING_ROOT_HOST_ADMISSION"'),"Failure diagnostic return precedes and excludes success status");
  const bContract=out.native_raw.binding_contract;
  eq(bContract.members,["receipts/current-component-binding.json","receipts/materialized-component-binding.json"],"Only two separate binding originals");
  need(bContract.prefix==="FOUNDATION93_HOST_BINDING"&&bContract.first_transfer_id===8900000000&&bContract.chunk_raw_bytes===12288&&bContract.chunk_base64_bytes===16384&&bContract.maximum_files===2,"Exact namespace/IDs/chunks");
  need(bContract.per_file_bytes===1048576&&bContract.total_original_bytes===2097152&&bContract.console_bytes===4194304&&bContract.wall_seconds===20,"Finite binding export bounds");
  for(const k of ["native_raw_members_added","original_bytes_rewritten","missing_originals_synthesized","provider_requests","native_processes"])need(bContract[k]===0,"Binding export zero operation "+k);
  for(const [snippet,label]of[
    ['v.transfer_id-8900000000',"Exact two transfer IDs"],['v.member===members[slot]',"Fixed transfer/member joins"],
    ['BEGIN genuine environment-string execution',"String run/attempt identity"],
    ['frameBytes<=4194304&&frameCount<=180',"Bounded console frames"],
    ['r.bytes>0&&r.bytes<=1048576',"Bounded complete raw bindings"],
    ['v.chunks===Math.ceil(r.bytes/12288)',"Exact chunk count"],
    ['!t.chunks.has(v.index)',"Duplicate chunks rejected"],['t.complete===null',"No frames after completion"],
    ['equal(header,t.begin)',"Complete header equals Begin"],['t.chunks.size===t.begin.chunks',"Complete chunk set"],
    ['U.assertIdentity(record,normalize(t.begin.record)',"Whole recovered bytes hash"],
    ['U.equalBytes(U.utf8Encode(body),raw)',"Exact UTF8 round trip"],
    ['U.parseLosslessJSON(body)',"Original binding JSON validated losslessly"],
    ['expected.require_both===true',"Explicit full-admission requirement"],
    ['files.length===2&&incomplete.length===0&&reports.length===1',"Both complete originals plus report"],
    ['report.native_raw_members_added===0',"Correct native_raw_members_added field"],
    ['report.missing_originals.length===0',"No invented missing bindings"],
    ['missing_bytes_synthesized:0',"Partial decoder never creates bytes"]
  ])has(decoder,snippet,label);
  need(!/native31_members_added/.test(decoder),"No stale native31 report field");
  has(generic,"fileBytes:8388608,totalBytes:25165824","Literal8MiB/file and24MiB generic recovery caps");
  has(generic,"logBytes:33554432","Literal32MiB whole LOG cap");
  has(generic,"U.assertIdentity(logRecord, options.expectedLog","Generic decoder requires preserved whole LOG identity");
  has(generic,'status:errors.length||incomplete.length||unresolved.length||',"Generic partial/corrupt outputs remain diagnostic");
  has(engine,'WORK_NAME = "p196-original18-standalone"',"Native cwd matches inherited engine");
  has(producer,'for kind in ("compile", "replay", "audit"):',"Producer uses exactly compile/replay/audit");
  has(producer,'require(len(self.accepted) == 2 and len(self.objects) == 27 and len(final) == 66',"Producer exact final counts");
  has(producer,'wall = min(wall, caps["wall_seconds"] - (self.limits["overall_wall_seconds"] - wall))',"Producer cumulative wall guard");
  has(producer,'cpu = min(cpu, caps["cpu_seconds"] - (self.limits["overall_cpu_seconds"] - cpu))',"Producer cumulative CPU guard");
  has(producer,'self.observed_compiler("before-native")',"Producer before compiler observation");
  has(producer,'self.observed_compiler("after-native")',"Producer after compiler observation");
  has(producer,'self.export("required", "foundation-full93-parent-validation.json")',"Producer parent raw export");
  has(producer,'self.export("required", "foundation-full93-acceptance.json")',"Producer acceptance raw export");
  has(producer,'self.export("required", "attempt-result.json")',"Producer attempt raw export");

  const D=JSON.parse(auth(I.successor_input,"Complete optional outer successor input"));
  need(norm(I.successor_input.record).computed_git_blob==="86e23a259bbd0536da17526b8de8d2f7405192cd","Exact final outer input pin");
  need(D.schema==="p196-foundation-full93-actual-optional-runtime-source-input-v1","Exact final outer schema");
  for(const[k,p]of Object.entries(D.pool)){auth(p,"Successor pool "+k);need(norm(p.record).computed_git_blob===k,"Successor pool key "+k);}
  const selected=k=>D.pool[D.selected[k]];
  for(const[k,f]of Object.entries({native:"VerifyNativeActual.js",native_template:"NativeInput.template.json",binding_decoder:"DecodeHostBindings.js",native_decoder:"DecodeNativeRaw.js",utility:"RawDataBytes.js"}))
    need(selected(k).body===F[f].body,"Final outer successor preserves literal "+f);
  const host=selected("host").body,H=JSON.parse(selected("host_template").body),C=JSON.parse(selected("contract").body);
  need(D.selected.host==="cfbc63a518653e48bbf821b7dc3126f77f897110"&&D.selected.host_template==="58ac3eca94de67b845b140fcc16102385d0715c2"&&D.selected.contract==="29f93cc42c3dc6e2319f5b759ce136de156e0e53","Exact final selected outer control/template/contract");
  const DV=JSON.parse(auth(D.pool[D.inverse],"Complete outer inverse"));
  need(D.inverse==="7ff39e50c0f25d7e0f910ada84dd7bf5e6ce2992"&&DV.pair_count===4&&DV.stage_count===16,"Exact four-pair sixteen-stage delta");
  let deltaStages=0;
  for(const[k,p]of Object.entries(DV.pool)){auth(p,"Inverse pool "+k);need(k===norm(p.record).computed_git_blob,"Inverse pool record key");}
  for(const p of DV.pairs){
    const a=DV.pool[p.before.body_ref],b=DV.pool[p.after.body_ref];eq(norm(p.before.record),norm(a.record),"Whole before record "+p.path);eq(norm(p.after.record),norm(b.record),"Whole after record "+p.path);
    let s=a.body;
    for(const[j,t]of p.stages.entries()){need(Number.isSafeInteger(t.start)&&t.start>=0&&s.slice(t.start,t.start+t.before.length)===t.before,"Exact delta forward span "+p.path+"/"+j);s=s.slice(0,t.start)+t.after+s.slice(t.start+t.before.length);deltaStages++;}
    need(s===b.body,"Whole delta forward body "+p.path);
    for(let j=p.stages.length-1;j>=0;j--){const t=p.stages[j];need(s.slice(t.start,t.start+t.after.length)===t.after,"Exact delta reverse span "+p.path+"/"+j);s=s.slice(0,t.start)+t.before+s.slice(t.start+t.after.length);}
    need(s===a.body,"Whole delta reverse body "+p.path);need(F[p.path.split("/").pop()].body===a.body,"Original411 history retained "+p.path);
  }
  need(deltaStages===16,"All16 changed spans reversed");
  const ps=JSON.parse(auth(H.host_spec,"Bound369 producer spec")),bs=JSON.parse(H.baseline_host_spec.body);
  const hp={host_source:"a56c7be2cb6f6f200f6a31e99390e99ca9fa3c0b",host_spec:"8e25d5a4f9c4ef74991996335810eb7d13d9ac1e",host_workflow:"0dc33a47d25198c36f0c14f1c2f7afcf935e3d8b",inactive_activation:"58528e2b1a008740e442e599dafa96270b03a23f",host_selector:"4a9d240993ef0f8cf74e3f0fd02e961a1784b509"};
  for(const[k,p]of Object.entries(hp)){auth(H[k],"Selected producer "+k);need(norm(H[k].record).computed_git_blob===p,"Exact producer identity "+k);has(host,p,"Outer control pins "+k);}
  for(const[k,d]of Object.entries({baseline_host_source:"host_controller",baseline_host_spec:"host_spec",baseline_host_workflow:"host_workflow",baseline_inactive_activation:"host_inactive",component_scope:"native_scope",component_binding_template:"native_template"}))need(H[k].body===P[d].body,"Whole retained source baseline "+k);
  auth(H.parent_custody_review,"Genuine past369 Root custody");auth(H.parent_custody_peer,"Genuine past369 independent custody");
  need(norm(H.parent_custody_review.record).computed_git_blob==="dcf05cce5d5fdcc25d3860fbf0846473f6f0f77c"&&norm(H.parent_custody_peer.record).computed_git_blob==="7bb07cccedcc7277dff66d252c0e781947a8929d","Exact already-reviewed369 source authority");
  eq(norm(ps.parent.root_custody_review_record),norm(H.parent_custody_review.record),"Root authority/spec join");eq(norm(ps.parent.independent_custody_review_record),norm(H.parent_custody_peer.record),"Peer authority/spec join");
  need(ps.parent.source_commit==="e2a2bbb381ba150ca64b441eefa8aed5cd1a9325"&&ps.parent.run_id===52107789627&&ps.parent.job_id===161123498714&&ps.parent.attempt===1&&ps.parent.native_admission_record===null,"Past369 custody never supplies mathematical parent objects");
  eq(ps.parent.artifact,{id:17975892589,bytes:9076245204,sha256:"d31ad7c7a7d6f63e58642d2afe46d3e11c5a6c138b906a83cb57dbe6d3cb326c"},"Exact current parent archive descriptor only");
  const fields=["source_commit","base_commit","run_id","job_id","attempt","artifact","artifact_name","binding_record","regular_files","payload_files","root_custody_review_record","independent_custody_review_record","outcome","native_attempt_record","native_acceptance_record"];
  const restored=JSON.parse(H.host_spec.body);restored.state=bs.state;fields.forEach(k=>restored.parent[k]=bs.parent[k]);restored.parent.provider_archive_request_owner=bs.parent.provider_archive_request_owner;restored.source_files=bs.source_files;restored.output_raw_contract.whole_primary_only=bs.output_raw_contract.whole_primary_only;restored.output_raw_contract.optional_companion=bs.output_raw_contract.optional_companion;delete restored.runtime_companion;
  eq(restored,bs,"Only reviewed bound369/selector/packaging spec differences");
  eq(ps.source_files,bs.source_files.concat([ps.runtime_companion.selected_source]),"Only one selector row appended");need(ps.source_files.length===12&&new Set(ps.source_files.map(x=>x.path)).size===12,"Exactly12 distinct runtime rows");
  const replaceOnce=(s,a,b,label)=>{only(s,a,label);return s.replace(a,b);};
  let expectedHost=replaceOnce(H.baseline_host_source.body,'SPEC_GIT = "'+norm(H.baseline_host_spec.record).computed_git_blob+'"','SPEC_GIT = "'+norm(H.host_spec.record).computed_git_blob+'"',"Single spec pin");
  expectedHost=replaceOnce(expectedHost,'len(spec["source_files"]) == 11 and len({x["path"] for x in spec["source_files"]}) == 11','len(spec["source_files"]) == 12 and len({x["path"] for x in spec["source_files"]}) == 12',"Single selector row count");
  expectedHost=replaceOnce(expectedHost,'require(len(records) == 16,"Exact11 runtime sources + host/spec/workflow + two actual reviews required")','require(len(records) == 17,"Exact12 runtime sources + host/spec/workflow + two actual reviews required")',"Single preflight count");
  need(expectedHost===H.host_source.body,"Whole producer equals exact three source spans");
  let wf=replaceOnce(H.baseline_host_workflow.body,norm(H.baseline_host_source.record).computed_git_blob,norm(H.host_source.record).computed_git_blob,"Workflow host pin");
  wf=replaceOnce(wf,norm(H.baseline_host_spec.record).computed_git_blob,norm(H.host_spec.record).computed_git_blob,"Workflow spec pin")+D.producer.optional_workflow_suffix;need(wf===H.host_workflow.body,"Exact preserved workflow prefix plus optional suffix");
  const policy=ps.runtime_companion;
  need(policy.complete_regular_files===3&&policy.complete_byte_cap===1073741824&&policy.selector_wall_seconds===180&&policy.selector_external_timeout_seconds===180&&policy.selector_external_cleanup_seconds===3,"Finite3-file/1GiB/180+3 optional contract");
  need(policy.post_primary_upload_only===true&&policy.requires_complete_collector===true&&policy.selection_required_for_native_success===false&&policy.original_primary_bytes_changed===false&&policy.native_scope_unchanged===true,"Optional selection isolated after immutable complete primary");
  for(const k of ["provider_requests","native_processes","new_mathematical_credit"])need(policy[k]===0,"Optional zero operation "+k);
  for(const k of ["current_artifact","current_manifest_record","current_selection"])need(policy[k]===null,"Future optional field NULL "+k);
  eq(norm(policy.compact_record),{bytes:622486777,computed_git_blob:"23b23a543042e4c1725fe5554f66bb1b58b9f63f",sha256:"5f130206584b02d846e1f8cba1adbcba82095bae6e1a15538a3f13d7b3d599a3"},"Exact local compact320 runtime record");
  need(policy.manifest_member==="selection.json"&&policy.compact_member==="retained/compact320.zip"&&policy.binding_member==="primary-artifact-bindings.original.json","Exact three companion paths");
  eq(C.scope,out.scope,"Native scope unchanged by outer delta");eq(C.full_interfaces,out.full_interfaces,"Complete full93 interfaces unchanged");eq(C.native_raw,out.native_raw,"Literal native49 plus2 binding contract");
  const nulls=["terminal_jobs","original_log","execution","runner_temp","activation","activation_delta","root_source_review","fresh_clearance","native_decoder","binding_decoder","artifacts_metadata_original","artifacts_metadata","original_log_acquisition_requests","current_output_archive_body_requests","current_output_archive_bodies_held"];
  eq(Object.entries(H).filter(([k,v])=>v===null).map(([k])=>k),nulls,"All15 current outer fields NULL");
  for(const k of ["current_execution","current_originals","current_optional_manifest_body","current_optional_artifact","current_native_admission"])need(D[k]===null,"Unobserved current input "+k);
  need(Object.values(D.operations).every(x=>x===0)&&D.history.reruns===0,"No author411/actual/fixture/decoder/native/original/ref action");
  const hg=[
    ['source.value.selected_files===17',"Observed source preflight17"],['Exactly49 full-success native originals',"Every native success original"],['Both separate binding originals without adding native members',"Both separate bindings"],['report.native_raw_members_added===0',"Actual native raw zero-field"],['arts.length>=1&&arts.length<=2',"One primary plus at most one companion"],['primaryRows.length===1&&runtimeRows.length<=1&&primaryRows.length+runtimeRows.length===arts.length',"Only exact output names"],['new Set(arts.map(a=>a.id)).size===arts.length',"Distinct artifact IDs"],['a.workflow_run.id===e.run_id&&a.workflow_run.head_sha===e.source_commit',"Upload metadata/current source joins"],['marker("FOUNDATION93_RUNTIME_COMPACT",false)',"Optional marker"],['SELECTED_BUT_NO_RUNTIME_ARTIFACT_OBSERVED',"Selection without upload qualified"],['runtimeArtifact===null,"Omission marker has no uploaded runtime artifact"',"Omission prohibits companion"],['runtimeArtifact===null,"No runtime artifact without its genuine complete selector marker"',"Artifact requires actual marker"],['selectorStep.conclusion==="success"&&runtimeUploadStep.conclusion==="success"',"Uploaded companion requires both successful steps"],['runtimeUploadStep.conclusion!=="success"',"Missing upload not invented"],['bindingRecord,norm(c.binding_record)',"Same whole primary binding"],['norm(r.compact_record),norm(policy.compact_record)',"Exact compact source record"],['r.complete_uncompressed_bytes===optionalUncompressedBytes',"Exact three-file byte sum"],['optionalUncompressedBytes<=policy.complete_byte_cap',"OneGiB bound"],['Array.from(r.failure.message).length<=1000',"Bounded omission reason"],['manifest_body_held:false',"Manifest remains unheld"],['manifest_body_in_primary:false',"Post-primary manifest separation"],['manifest_identity_is_selector_report_only:true',"Manifest identity qualification"],['archive_payload_identity_authenticated:false',"No artifact-byte inspection claim"],['exact_member_bijection_verified_from_archive:false',"No unperformed archive bijection"],['native_admission_affected:false',"No optional native credit"],['current_output_archive_body_requests===0',"No current archive fetch"],['original_log_acquisition_requests===1',"One genuine future LOG"],['mathematical_parent:scope.admitted_parent',"Mathematical base25 distinction"],['full34_objects_imported_into_native_context:0',"Zero extra accepted objects"]
  ];hg.forEach(([s,l])=>has(host,s,l));
  eq(JSON.parse(host.match(/const expectedNativeMembers=(\[[^\n]*\]);/)[1]),success,"Final outer exact native49 set");
  need(D.producer.optional_workflow_suffix.split("continue-on-error: true").length===3,"Both optional steps isolate errors");
  for(const k of ["SELECTED_COMPLETE_RUNTIME_COMPANION","OMITTED_NO_RUNTIME_COMPANION","complete_artifact_regular_files","complete_uncompressed_bytes","primary_binding_record","compact_record","primary_retained","native_acceptance_changed","partial_owned_directory_may_remain_unuploaded"])has(H.host_selector.body,k,"Literal selector emits "+k);
  need(D.producer.peer_index==="483b7d9e291895223863d9201bffac1f3fb33462"&&D.producer.peer_review==="4468b6085875eb8826b4595a4558b35e35973b49"&&D.pool[D.producer.peer_index]&&D.pool[D.producer.peer_review],"Existing source391 peer included without rerun");
  for(const s of [native,decoder,generic,host])new Function(s);checks.push("Four selected executable sources parse; entry points remain uninvoked");
  const outerSummary={verifier:selected("host").record,template:selected("host_template").record,contract:selected("contract").record,producer_sources:hp,current_null_fields:nulls,inverse:{record:D.pool[D.inverse].record,pairs:4,stages:deltaStages},policy,source_peer:D.producer.peer_index};

  return {
    schema:"p196-foundation-full93-independent-source-review-result-v1",
    status:"PASS_INDEPENDENT_FULL93_ACTUAL_CONTROLS_SOURCE_ONLY_UNINVOKED",
    checks,check_count:checks.length,
    selected_native:F["VerifyNativeActual.js"].record,
    selected_binding_decoder:F["DecodeHostBindings.js"].record,
    generic_native_decoder:F["DecodeNativeRaw.js"].record,
    full_interfaces:fullInterfaces,
    context_counts:{parent_objects:25,parent_files:60,initial_objects:25,initial_files:64,final_objects:27,final_files:66},
    exact_native_original_members:success,
    separate_binding_contract:bContract,
    stage_order:stages,
    original_inverse:originalInverse,
    outer_successor:outerSummary,
    source_review_only:true,current_originals:null,current_native_outcome:null,current_artifact:null,
    operations:{author411_reruns:0,old_native_or_source_suite_reruns:0,actual_verifier_invocations:0,synthetic_fixture_invocations:0,decoder_invocations:0,provider_or_original_requests:0,native_actions:0,ref_changes:0},
    authorship_disclosure:"The reviewer authored inherited compact/native and outer-control components in the preceding lineage. CurrentGaps authored these full93 actual controls. This independent gate checks the new source/interface adaptation and preserved original-data requirements, without repeating the mathematical proof work or invoking an actual-output verifier."
  };
}

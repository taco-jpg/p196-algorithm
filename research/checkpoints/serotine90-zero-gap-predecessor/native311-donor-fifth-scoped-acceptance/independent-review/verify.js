function verifyNative311DonorFifthAdmission(input) {
  const U=Function(input.utility_factory)(),checks=[];
  const ok=(name,value)=>{if(!value)throw new Error(name);checks.push({name,pass:true});};
  const eq=(a,b)=>U.equalLosslessValues(a,b);
  const rid=s=>U.rawIdentity(U.utf8Encode(s));
  const view=r=>({bytes:r.bytes,computed_git_blob:r.computed_git_blob||r.git_blob,sha256:r.sha256});
  const samePin=(a,b)=>eq(view(a),view(b));
  ok("whole saved original311 log exact",samePin(rid(input.original_log),input.recovery.original_log));
  ok("recovery exact identity",samePin(rid(input.recovery_raw),input.recovery_record));
  ok("recovery literal parse",eq(JSON.parse(input.recovery_raw),input.recovery));
  const lines=input.original_log.split("\n"), frames=[];
  for(let i=0;i<lines.length;i++){
    const m=lines[i].match(/^\uFEFF?\d{4}-\d\d-\d\dT\S+Z ORIGINAL18_NATIVE_RAW_(BEGIN|CHUNK|COMPLETE) (.*)$/);
    if(m)frames.push({line:i+1,kind:m[1],data:JSON.parse(m[2])});
  }
  ok("original31 begin29 chunks31 complete",frames.filter(x=>x.kind==="BEGIN").length===31&&frames.filter(x=>x.kind==="CHUNK").length===29&&frames.filter(x=>x.kind==="COMPLETE").length===31);
  ok("complete recovery boundary",input.recovery.status==="COMPLETE_HASH_JOINED_EXPORTED_MEMBERS"&&input.recovery.file_count===31&&input.recovery.files.length===31&&input.recovery.errors.length===0&&input.recovery.missing_members.length===0&&input.recovery.incomplete_transfers.length===0);
  const F={},V={}; let sum=0;
  for(const f of input.recovery.files){
    const raw=U.decodeCanonicalBase64(f.base64),id=U.rawIdentity(raw);
    ok("raw identity "+f.member,samePin(id,f.record));
    ok("unique member "+f.member,!F[f.member]);
    const related=frames.filter(x=>x.data.transfer===f.transfer),b=related[0],e=related[related.length-1],chunks=related.filter(x=>x.kind==="CHUNK");
    ok("complete file frame "+f.member,b&&e&&b.kind==="BEGIN"&&e.kind==="COMPLETE"&&b.line===f.begin_line&&e.line===f.complete_line&&eq(b.data,e.data)&&b.data.member===f.member&&b.data.schema==="p196-original18-native-raw-export-file-v1"&&b.data.raw_bytes_not_reserialized===true&&b.data.chunk_bytes===49152&&samePin(b.data.record,id)&&b.data.chunks===chunks.length);
    const joined=new Uint8Array(raw.length);let off=0;
    for(let n=0;n<chunks.length;n++){
      const c=chunks[n].data,part=U.decodeCanonicalBase64(c.base64);
      ok("chunk "+f.member+" "+n,c.schema==="p196-original18-native-raw-export-chunk-v1"&&c.member===f.member&&c.number===n&&c.offset===off&&samePin(c.file_record,id)&&samePin(U.rawIdentity(part),c.chunk_record)&&part.length===Math.min(49152,raw.length-off));
      joined.set(part,off);off+=part.length;
    }
    ok("complete joined bytes "+f.member,off===raw.length&&U.equalBytes(joined,raw));
    const text=U.utf8Decode(raw);
    F[f.member]={record:id,raw:text};
    if(f.member.endsWith(".json"))V[f.member]=U.parseLosslessJSON(text).value;
    sum+=raw.length;
  }
  ok("whole raw exported byte count",sum===326131&&sum===input.recovery.raw_bytes);
  ok("five empty streams",input.recovery.empty_members.length===5&&input.recovery.empty_members.every(m=>F[m].record.bytes===0));
  ok("no continuation acceptance exported",!F["continuation-acceptance.json"]&&input.recovery.continuation_acceptance_exported===false);
  const module=input.target.module, endpoint=input.target.endpoints[0];
  const srcPath=input.target.context_source, objPath=input.target.context_object, auditPath=input.target.context_audit;
  ok("selected d4 source exact",rid(input.source).computed_git_blob==="d4b6f559cc710bdebdbb065bafc4f58d2f9e10cd"&&samePin(rid(input.source),input.target));
  ok("full17 audit exact",rid(input.audit).computed_git_blob==="42159e4d624478f44d5e22db2294abcc9f08ce53"&&samePin(rid(input.audit),input.target.audit));
  ok("full17 public header literal",input.target.full_statements.length===1&&input.target.full_statements[0].explicit_arguments===17&&input.source.includes(input.target.full_statements[0].full_header+" := by"));
  const clean=s=>s.replace(/\s+/g,"");
  const meta=input.target.full_statements[0],auditHead=input.audit.slice(input.audit.indexOf("example"),input.audit.indexOf(":= by",input.audit.indexOf("example"))).trim();
  ok("entire expanded imported statement",clean(auditHead)===clean(meta.audit_header.replace("theorem __audit0","example")));
  ok("all17 actual supplied arguments",clean(input.audit).includes(clean(meta.audit_application))&&meta.arguments.length===17);
  ok("actual source pin in saved console",input.original_log.includes(input.execution.source_commit)&&input.original_log.includes("original18-retained302-remaining5-"+input.execution.run_id+"-1"));
  const runtime="/home/runner/work/_temp/p196-original18-retained-r95-runtime",context="/home/runner/work/_temp/p196-original18-standalone/context";
  const flags=["-j1","-DautoImplicit=false","-DElab.async=false","-DwarningAsError=true"];
  const expectCommands={
    "12-compile":[runtime+"/"+input.runtime.lean_relative_path,...flags,"--root="+context,"-o",objPath,srcPath],
    "13-replay":[runtime+"/"+input.runtime.checker_relative_path,"-v",module],
    "14-audit":[runtime+"/"+input.runtime.lean_relative_path,...flags,"--root="+context,auditPath]
  };
  const records=["12-compile","13-replay","14-audit"].map(n=>V["stage-results/"+n+".json"]);
  const retained=V["retained302-validation.json"],attempt=V["attempt-result.json"];
  const before=records[0].context_before,after=records[2].context_after;
  ok("initial20 retained objects",Object.keys(before).filter(x=>x.endsWith(".olean")).length===20&&eq(Object.fromEntries(Object.entries(before).filter(([p])=>p.endsWith(".olean")).map(([p,r])=>[p.slice(0,-6).replaceAll("/","."),r])),retained.retained_current_object_epoch));
  ok("source audit object context sizes",Object.keys(before).length===55&&Object.keys(after).length===56&&Object.keys(after).filter(x=>x.endsWith(".olean")).length===21);
  ok("all25 source identities match fixed selection",input.context_sources.length===25&&input.context_sources.every(r=>samePin(before[r.context_path],r)));
  ok("all10 audit identities match fixed selection",input.context_audits.length===10&&input.context_audits.every(r=>samePin(before[r.path],r)));
  let prior=null;
  for(let j=0;j<3;j++){
    const name=["12-compile","13-replay","14-audit"][j],kind=["compile","replay","audit"][j],r=records[j],p=V["stages/"+name+"/process-result.json"],start=V["stages/"+name+"/started.json"],si=V["stage-inputs/"+name+".json"];
    ok(name+" genuine PASS semantics",r.schema==="p196-original18-native-stage-v1"&&r.status==="PASS"&&r.kind===kind&&r.module===module&&r.classification==="NEW_SOURCE"&&r.error===null);
    ok(name+" no synthetic key ledger or trace",r.canonical_replay_key===null&&r.ledger_written===false&&r.trace_synthesized===false);
    ok(name+" embedded process exact",eq(r.process,p));
    ok(name+" actual exit cleanup complete",p.schema==="p196-original18-owned-stage-result-v1"&&p.status==="PASS"&&p.returncode===0&&p.timed_out===false&&p.interrupted_signal===null&&p.stream_limit_exceeded===false&&p.raw_streams_complete===true&&p.residual_group_after_leader_exit===false&&p.cleanup_error===null&&p.failure===null&&p.warning_seen===false);
    ok(name+" exact current source and context",p.source_commit===input.execution.source_commit&&p.cwd===context&&p.environment.LEAN_PATH===context);
    ok(name+" native resource controls",p.virtual_memory_bytes===8589934592&&p.default_stack_unchanged===true&&p.cpu_affinity.length===1&&p.environment.LEAN_NUM_THREADS==="1"&&p.environment.KERNEL_REPLAY_JOBS==="1"&&p.environment.KERNEL_REPLAY_BATCH_SIZE==="1");
    ok(name+" exact stage command",eq(r.command,expectCommands[name])&&eq(p.command,expectCommands[name]));
    ok(name+" started receipt join",start.schema==="p196-original18-owned-stage-start-v1"&&start.status==="STARTED"&&Object.entries(start).filter(([k])=>!["schema","status"].includes(k)).every(([k,v])=>eq(p[k],v)));
    ok(name+" input context and source join",eq(si.context_before,r.context_before)&&eq(si.source,r.context_before[srcPath])&&samePin(si.source,rid(input.source))&&si.module===module&&si.classification==="NEW_SOURCE");
    ok(name+" direct dependency same object",eq(si.direct_dependency_objects,r.direct_dependency_objects)&&eq(Object.keys(r.direct_dependency_objects),input.target.imports)&&Object.entries(r.direct_dependency_objects).every(([m,v])=>eq(v,r.context_before[m.replaceAll(".","/")+".olean"])));
    ok(name+" full interface marker",si.full_interface_count===(kind==="audit"?1:null));
    ok(name+" stdout stderr identities",samePin(p.stdout,F["stages/"+name+"/stdout.bin"].record)&&samePin(p.stderr,F["stages/"+name+"/stderr.bin"].record));
    ok(name+" all existing fingerprints preserved",Object.entries(r.context_before).every(([k,v])=>eq(r.context_after[k],v)));
    if(prior)ok(name+" exact epoch continuity",eq(prior,r.context_before));
    if(kind==="compile")ok(name+" exactly one object created",!(objPath in r.context_before)&&eq(Object.keys(r.context_after).sort(),[...Object.keys(r.context_before),objPath].sort()));
    else ok(name+" no object/source mutation",eq(r.context_before,r.context_after));
    const expectedAxioms={[endpoint]:["Classical.choice","Quot.sound","propext"]};
    if(kind==="replay")ok(name+" actual replay stdout no invented axioms",r.observed_axioms===null&&F["stages/"+name+"/stdout.bin"].raw==="replaying "+module+"\n");
    else ok(name+" actual standard axioms",eq(r.observed_axioms,expectedAxioms)&&F["stages/"+name+"/stdout.bin"].raw==="'"+endpoint+"' depends on axioms: [propext,\n Classical.choice,\n Quot.sound]\n");
    ok(name+" empty stderr",F["stages/"+name+"/stderr.bin"].raw==="");
    prior=r.context_after;
  }
  ok("target source audit persist",samePin(after[srcPath],rid(input.source))&&samePin(after[auditPath],rid(input.audit)));
  ok("actual object identity",samePin(after[objPath],{bytes:1749944,computed_git_blob:"592f910725fb8a3f4dd9b04fab29bbbbfa41f756",sha256:"5ebb8a22847b62ecd5b09e5f67c99953b9a7fbd9620a3e53a2c68feb8d52c438"}));
  const failed=V["stage-results/15-compile.json"],fp=V["stages/15-compile/process-result.json"];
  ok("later stage15 failure is retained",failed.status==="FAILED"&&failed.module==="P196.Actual196NongrowthAdjacency.ZeroGapTwoElevenThreeSevenSevenImpossible"&&failed.context_after===null&&failed.error!==null&&eq(failed.context_before,after)&&failed.process===null&&fp.source_commit===input.execution.source_commit&&fp.status==="FAILED"&&fp.returncode===1&&fp.timed_out===false);
  ok("failed15 stdout is actual unused-binder evidence",F["stages/15-compile/stdout.bin"].record.computed_git_blob==="9bb038126da8eaa5b6d5d79e37551404ed2f83eb"&&[53,60,66].every(n=>F["stages/15-compile/stdout.bin"].raw.includes(".lean:"+n+":17: error: unused variable `hx`")));
  ok("attempt has exactly one fresh accepted module",attempt.schema==="p196-original18-retained302-attempt-result-v1"&&attempt.status==="FAILED_NO_NEW_FULL_ACCEPTANCE"&&attempt.last_started_stage==="15-compile"&&eq(attempt.fresh_accepted_modules,[module])&&attempt.canonical_ledger_written===false&&attempt.raw_export_errors.length===0);
  ok("attempt four recorded stages",eq(attempt.current_stage_records.map(x=>[x.name,x.status]),[["12-compile","PASS"],["13-replay","PASS"],["14-audit","PASS"],["15-compile","FAILED"]]));
  ok("attempt raw stage pins",attempt.current_stage_records.every(x=>samePin(x.record,F["stage-results/"+x.name+".json"].record)));
  ok("attempt preserves completed d4 object",eq(attempt.present_output_objects[module],after[objPath])&&attempt.partial_objects_are_not_acceptance===true);
  ok("historical302 retained without new execution",retained.schema==="p196-original18-retained302-live-prefix-validation-v1"&&retained.status==="FOUR_INFRASTRUCTURE_AND_ROWID_RETAINED_WITHOUT_REEXECUTION"&&retained.current_compilations===0&&retained.current_replays===0&&retained.canonical_ledger_entries_added===0&&retained.partial_failed_object_admitted===false);
  ok("historical295 ledger identity retained as observed",samePin(retained.retained_original295_whole_ledger,{bytes:16516,computed_git_blob:"d0df78fd7bdc8be9ce4820b145f0f8ce7164e864",sha256:"3eb5c1fd0d2285abf697b863f7655aa23a99c2440d3dbbe65de3181b4d17dce6"}));
  const compiler=V["compiler-before-native.json"],cp=V["stages/compiler-before-native/process-result.json"];
  ok("exact compiler version observed",compiler.schema==="p196-original18-exact-compiler-observation-v1"&&compiler.status==="EXACT_VERSION_PASSED"&&compiler.version===input.runtime.expected_version&&compiler.stderr_used_for_version===false&&eq(compiler.process,cp)&&cp.status==="PASS"&&cp.returncode===0);
  ok("compiler stdout and binary identity",F["stages/compiler-before-native/stdout.bin"].raw===input.runtime.expected_version+"\n"&&samePin(cp.stdout,F["stages/compiler-before-native/stdout.bin"].record)&&compiler.lean_identity.sha256===input.runtime.lean_sha256);
  ok("custody summary literal saved-log join",input.recovery.summaries.every(s=>samePin(rid(s.raw_utf8),s.record)&&lines[s.line-1].endsWith(s.marker+" "+s.raw_utf8)));
  const custody=JSON.parse(input.recovery.summaries.find(s=>s.marker==="ORIGINAL18_REMAINING5_CUSTODY").raw_utf8);
  ok("completed custody does not assert batch acceptance",custody.status==="COMPLETE_OUTPUT_INVENTORY"&&custody.custody_errors===0&&custody.unverified_files===0&&custody.files===406&&custody.native_acceptance===false&&custody.whole_current_carrier_verified===true);
  ok("no review-side runtime/provider/ref",input.actions.native===0&&input.actions.provider===0&&input.actions.ref===0&&input.actions.artifact_download===0);
  return {schema:"p196-native311-donor-fifth-scoped-independent-checks-v1",status:"PASS_SCOPED_ONE_MODULE_FULL17_NATIVE_EVIDENCE",count:checks.length,checks,execution:input.execution,module,endpoint,source:rid(input.source),audit:rid(input.audit),observed_object:view(after[objPath]),scoped_counts:{fresh_modules:1,full_endpoints:1,explicit_arguments:17,retained_objects:20,final_objects:21},canonical_replay_key:null,ledger_written:false,later_batch_failure:"15-compile",binary_bytes_read_by_reviewer:false,full_artifact_binding_read_by_reviewer:false};
}

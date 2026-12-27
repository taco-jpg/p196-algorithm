function verifyActual317(input,U){
  let checks=0;const need=(p,m)=>{if(!p)throw Error(m);checks++};
  const pin=r=>({bytes:r.bytes,git_blob:r.git_blob||r.computed_git_blob,sha256:r.sha256});
  const eq=(a,b)=>U.equalLosslessValues(a,b);
  const same=(a,b)=>eq(pin(a),pin(b));
  const files={};
  for(const f of input.raw.files){const bytes=U.decodeCanonicalBase64(f.base64);need(same(U.rawIdentity(bytes),f.record),"raw "+f.member);files[f.member]={raw:U.utf8Decode(bytes),record:f.record};}
  const parsed=n=>U.parseLosslessJSON(files[n].raw).value;
  const a=parsed("continuation-acceptance.json"),attempt=parsed("attempt-result.json");
  need(input.raw.status==="COMPLETE_HASH_JOINED_EXPORTED_MEMBERS"&&input.raw.file_count===86&&input.raw.errors.length===0&&input.raw.missing_members.length===0&&input.raw.incomplete_transfers.length===0,"complete raw86");
  need(a.source_commit===input.run.source&&a.base_commit===input.run.base&&a.run_id===input.run.run&&a.job_id===input.run.job&&a.attempt===1,"actual source/run");
  need(a.status==="FOUR_REMAINING_MODULES_FIVE_FULL_ENDPOINTS_ACCEPTED_WITH_RETAINED311_PREFIX"&&attempt.status===a.status&&attempt.failure===null,"actual successful status");
  need(a.fresh_module_count===4&&a.fresh_full_endpoint_count===5&&a.fresh_explicit_arguments===69&&a.fresh_same_object_replays===4,"exact fresh scope");
  need(a.canonical_ledger_entries_added===0&&a.trace_synthesized===false&&a.whole_genuine_ledger_unchanged===true&&attempt.canonical_ledger_written===false,"ledger and trace boundary");
  need(a.retained_prefix_recompilations===0&&a.retained_prefix_replays===0&&a.retained_prefix_imported_audit_reruns===0&&a.infrastructure_new_mathematical_credit===0,"no old rerun");
  for(const x of input.audit_transforms){need(same(U.rawIdentity(U.utf8Encode(x.original)),x.original_pin)&&same(U.rawIdentity(U.utf8Encode(x.executed)),x.execution_pin),"whole audit transform pins");need(x.executed===x.original+x.suffix,"literal audit print suffix only");}
  const targets=input.scope.targets.filter(t=>Object.hasOwn(a.fresh_modules,t.module));
  need(targets.length===4&&targets.reduce((s,t)=>s+t.full_statements.reduce((z,f)=>z+f.explicit_arguments,0),0)===69,"target union");
  const expectedNames=Array.from({length:12},(_,i)=>String(15+i)+"-"+["compile","replay","audit"][i%3]);
  need(eq(a.current_stage_records.map(x=>x.name),expectedNames),"exact twelve stages");
  let context=Object.fromEntries(Object.entries(input.prior_context).map(([k,v])=>[k,pin(v)]));
  const changed=input.scope.targets.find(t=>t.git_blob==="829795348d9a806c05d88c48f8745f137b978ae3");
  need(!!changed,"selected source");
  context[changed.context_source]=pin(changed);
  const contextPins=x=>Object.fromEntries(Object.entries(x).sort(([a],[b])=>a.localeCompare(b)).map(([k,v])=>[k,pin(v)]));
  need(Object.keys(context).length===56&&Object.keys(a.current_object_epoch_before).length===21,"baseline context");
  const observations=[];
  for(let i=0;i<expectedNames.length;i++){
    const name=expectedNames[i],stage=parsed("stage-results/"+name+".json"),rawprocess=parsed("stages/"+name+"/process-result.json"),start=parsed("stages/"+name+"/started.json"),si=parsed("stage-inputs/"+name+".json"),row=a.current_stage_records[i],t=targets[Math.floor(i/3)],kind=["compile","replay","audit"][i%3],p=stage.process;
    need(same(row.record,files["stage-results/"+name+".json"].record),"original stage receipt "+name);
    need(stage.module===t.module&&row.module===t.module&&si.module===t.module&&stage.kind===kind&&row.kind===kind,"stage identity "+name);
    need(stage.status==="PASS"&&row.status==="PASS"&&p.status==="PASS"&&p.returncode===0&&stage.error===null,"successful stage "+name);
    need(eq(p,rawprocess)&&eq(stage.command,p.command)&&p.source_commit===input.run.source,"same process "+name);
    need(p.warning_seen===false&&p.timed_out===false&&p.failure===null&&p.cleanup_error===null&&p.residual_group_after_leader_exit===false&&p.interrupted_signal===null&&p.stream_limit_exceeded===false&&p.raw_streams_complete===true,"strict flags "+name);
    need(same(p.stdout,files["stages/"+name+"/stdout.bin"].record)&&same(p.stderr,files["stages/"+name+"/stderr.bin"].record)&&p.stderr.bytes===0,"full streams "+name);
    need(stage.ledger_written===false&&stage.trace_synthesized===false&&stage.canonical_replay_key===null,"no ledger "+name);
    need(eq(contextPins(stage.context_before),contextPins(context))&&eq(contextPins(si.context_before),contextPins(context)),"context before "+name);
    need(same(stage.context_before[t.context_source],t)&&same(stage.context_before[t.context_audit],t.audit_execution||t.audit),"source/full audit "+name);
    if(kind==="compile"){
      for(const f of ["-j1","-DautoImplicit=false","-DElab.async=false","-DwarningAsError=true"])need(p.command.includes(f),"compile flags "+name);
      need(p.command[0].endsWith("/lean")&&p.command.includes(t.context_source)&&p.command.includes(t.context_object),"compile arguments "+name);
      context[t.context_object]=pin(a.fresh_modules[t.module].object);
    }else if(kind==="replay"){
      need(p.command[0].endsWith("/lean4checker")&&p.command.includes(t.module),"official replay "+name);
    }else{
      for(const f of ["-j1","-DautoImplicit=false","-DElab.async=false","-DwarningAsError=true"])need(p.command.includes(f),"audit flags "+name);
      need(p.command[0].endsWith("/lean")&&p.command.includes(t.context_audit),"full audit command "+name);
    }
    need(eq(contextPins(stage.context_after),contextPins(context)),"context after "+name);
    if(kind!=="replay"){need(eq(Object.keys(stage.observed_axioms).sort(),t.endpoints.slice().sort()),"all endpoint axiom records "+name);for(const xs of Object.values(stage.observed_axioms))need(xs.every(x=>input.scope.allowed_axioms.includes(x)),"axiom allowlist "+name);}
    observations.push({name,module:t.module,kind,status:"PASS",record:pin(files["stage-results/"+name+".json"].record),elapsed_seconds:p.elapsed_seconds});
  }
  for(const t of targets){
    const r=a.fresh_modules[t.module];
    need(same(r.source,t)&&eq(r.endpoints,t.endpoints)&&eq(r.full_statements,t.full_statements),"complete public interface "+t.module);
    need(same(a.final_context_records[t.context_object],r.object)&&same(a.current_object_epoch_after[t.module],r.object),"same accepted object "+t.module);
    need(r.canonical_replay_key===null&&r.ledger_written===false&&r.trace===null,"standalone scope "+t.module);
  }
  need(eq(contextPins(context),contextPins(a.final_context_records))&&Object.keys(context).length===60&&Object.keys(a.current_object_epoch_after).length===25,"final25/60 context");
  for(const[m,r]of Object.entries(a.current_object_epoch_before))need(same(r,a.current_object_epoch_after[m])&&same(r,input.prior_context[m.replaceAll(".","/")+".olean"]),"old object unchanged "+m);
  for(const phase of ["before-native","after-native"]){const c=a.compiler_observations[phase];need(c.status==="EXACT_VERSION_PASSED"&&c.lean_identity.sha256===input.scope.runtime.lean_sha256&&c.version===input.scope.runtime.expected_version,"same Lean version "+phase);}
  return {schema:"p196-root179-actual317-root-original-checks-v1",status:"PASS_EXACT_ORIGINAL_NATIVE_FOUR_MODULES",checks,source:input.run.source,base:input.run.base,run:input.run.run,job:input.run.job,modules:4,endpoints:5,arguments:69,objects_before:21,objects_after:25,context_before:56,context_after:60,stages:observations,canonical_ledger_written:false,trace_synthesized:false,global_P196:"UNRESOLVED"};
}

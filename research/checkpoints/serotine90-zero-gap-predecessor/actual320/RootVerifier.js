function verifyActual320(input,U){
 const checks=[], check=(name,p)=>checks.push({name,pass:!!p});
 const parse=s=>U.parseLosslessJSON(s).value, equal=(a,b)=>U.equalLosslessValues(a,b);
 const id=s=>U.rawIdentity(U.utf8Encode(s));
 const pin=r=>r&&({bytes:r.bytes,git_blob:r.git_blob||r.computed_git_blob,sha256:r.sha256});
 const eqpin=(a,b)=>equal(pin(a),pin(b)), pins=m=>Object.fromEntries(Object.entries(m).map(([k,r])=>[k,pin(r)]));
 const raw=n=>{if(typeof input.original_raw[n]!=="string")throw Error("Missing "+n);return input.original_raw[n];};
 const obj=n=>parse(raw(n));
 const a=obj("interoperability-acceptance.json"),p=obj("parent25-validation.json"),at=obj("attempt-result.json");
 const spec=parse(input.component_spec_raw),parent=parse(input.root317_raw),binding=parse(input.activation_raw);
 check("immutable spec",id(input.component_spec_raw).computed_git_blob==="adaac70c5e7033e8f1205ea77e8afc17f5996043");
 check("immutable activation",id(input.activation_raw).computed_git_blob==="02281558a5ff475f97760de301f32aba277ccc7b");
 check("Root317 admission",id(input.root317_raw).computed_git_blob==="d06efefc91a98e9d7b1c8c749182c71212160a20");
 check("job success",input.observed_jobs.jobs.length===1&&input.observed_jobs.jobs[0].id===input.job_id&&input.observed_jobs.jobs[0].conclusion==="success"&&input.observed_jobs.jobs[0].steps.every(x=>x.conclusion==="success"));
 check("raw37 complete",Object.keys(input.original_raw).length===37&&input.original_index.file_count===37&&input.original_index.begin_records===37&&input.original_index.chunk_records===43&&input.original_index.complete_records===37&&input.original_index.raw_byte_total===630815);
 for(const f of input.original_index.files)check("original "+f.member,eqpin(id(raw(f.member)),f.record));
 check("source execution",a.source_commit===input.source_commit&&a.base_commit===input.base_commit&&a.run_id===input.run_id&&a.job_id===input.job_id&&a.attempt===1&&binding.base_commit===input.base_commit);
 check("actual status",a.status==="TWO_EXISTING_RUNTIME36_OBJECTS_REPLAYED_AND_FULL8_68_AUDITED_IN_EXACT_R95");
 check("four native processes full8/68",a.object_replays===2&&a.full_audit_files===2&&a.full_endpoints===8&&a.explicit_arguments===68&&a.stage_records.length===4);
 check("no new proof or ledger",a.source_compiles===0&&a.parent_replays===0&&a.provider_requests_by_component===0&&a.new_mathematical_credit===0&&a.canonical_keys===null&&a.canonical_ledger_written===false&&a.trace_synthesized===false&&a.whole_genuine_ledger_changed===false);
 check("exact R95",a.runtime_manifest_sha256===input.runtime_manifest_sha256&&p.runtime_manifest.sha256===input.runtime_manifest_sha256);
 check("validated parent25",p.status==="EXACT_PARENT25_AND_RUNTIME_AUTHENTICATED"&&p.runtime36_dependency_substitution===false);
 check("original parent60",Object.keys(p.historical_context_records).length===60&&equal(pins(p.historical_context_records),pins(parent.retained_context)));
 check("restored parent60",equal(pins(p.restored_context_records),pins(parent.retained_context)));
 check("same actual317 authority",equal(a.parent_authority,p.parent)&&p.parent.source_commit==="103f220a8b01f6adac22aab770041b0fb2965356"&&p.parent.run_id===52043087589&&p.parent.job_id===160916187701&&p.parent.artifact_id===17949691791&&a.parent_acceptance_record.git_blob==="d9150bd2476f080b2cbd1aa45779fafe9cc1790b"&&eqpin(a.parent_acceptance_record,p.parent_acceptance_raw_record));
 check("whole317 carried",a.whole_carrier_retained.bytes===4717784413&&a.whole_carrier_retained.sha256==="c97b4bc39b15e922df9d847a141620c3e84dd252813e55c384ecc8c297d75d79"&&eqpin(a.whole_carrier_retained,p.whole_carrier_record));
 const ctx=pins(parent.retained_context),objects=Object.fromEntries(Object.entries(ctx).filter(([k])=>k.endsWith(".olean")).map(([k,r])=>[k.slice(0,-6).replaceAll("/","."),r]));
 check("retained25 map",Object.keys(objects).length===25&&equal(pins(a.retained25_objects),objects));
 check("exact two modules",equal(Object.keys(a.candidate_modules).sort(),spec.targets.map(t=>t.module).sort()));
 let ne=0,na=0;

 for(let i=0;i<2;i++){
  const t=spec.targets[i],held=input.candidate_sources[i],c=a.candidate_modules[t.module];
  check("source "+t.module,eqpin(id(held.source_raw),t.source)&&eqpin(c.source,t.source));
  check("audit "+t.module,eqpin(id(held.audit_raw),t.audit)&&eqpin(c.audit,t.audit));
  check("full statements "+t.module,equal(c.full_statements,t.full_statements));
  check("capsule payloads "+t.module,eqpin(c.original_capsule,t.capsule)&&equal(c.original_payloads,t.payload_members));
  const ob=t.payload_members.find(x=>x.path.endsWith(".olean")).identity,il=t.payload_members.find(x=>x.path.endsWith(".ilean")).identity;
  check("same binary pair "+t.module,eqpin(c.object,ob)&&eqpin(c.ilean,il));
  check("candidate status "+t.module,c.status==="EXISTING_RUNTIME36_OBJECT_REPLAY_AND_FULL_AUDIT_PASSED_IN_R95"&&c.new_mathematical_credit===0&&c.ledger_written===false&&c.canonical_replay_key===null&&c.trace===null);
  ctx[t.context_source]=pin(t.source);ctx[t.context_audit]=pin(t.audit);ctx[t.context_object]=pin(ob);ctx[t.context_ilean]=pin(il);objects[t.module]=pin(ob);
  for(const st of t.full_statements){
   ne++;na+=st.explicit_arguments;
   check("whole types "+st.endpoint,held.source_raw.includes(st.public_header)&&held.audit_raw.includes(st.full_header)&&st.argument_names.length===st.explicit_arguments&&st.argument_types.length===st.explicit_arguments);
   check("axioms "+st.endpoint,equal(c.observed_axioms[st.endpoint],["Classical.choice","Quot.sound","propext"]));
  }
  for(let j=0;j<2;j++){
   const kind=j?"audit":"replay",n=String(2*i+j+1).padStart(2,"0")+"-"+kind;
   const r=obj("stage-results/"+n+".json"),si=obj("stage-inputs/"+n+".json"),pr=obj("stages/"+n+"/process-result.json"),start=obj("stages/"+n+"/started.json"),sr=a.stage_records[2*i+j];
   check("stage link "+n,eqpin(sr.record,id(raw("stage-results/"+n+".json")))&&sr.name===n&&sr.status==="PASS"&&sr.kind===kind&&sr.module===t.module);
   check("process command "+n,equal(r.process,pr)&&equal(r.command,pr.command)&&equal(start.command,pr.command));
   check("clean PASS "+n,r.status==="PASS"&&r.error===null&&r.module===t.module&&r.kind===kind&&pr.returncode===0&&pr.status==="PASS"&&pr.failure===null&&pr.cleanup_error===null&&pr.interrupted_signal===null&&pr.raw_streams_complete===true&&pr.timed_out===false&&pr.warning_seen===false&&pr.stream_limit_exceeded===false&&pr.residual_group_after_leader_exit===false);
   check("thread/source "+n,pr.source_commit===input.source_commit&&equal(pr.cpu_affinity,[0])&&pr.default_stack_unchanged===true&&pr.environment.LEAN_NUM_THREADS==="1"&&pr.environment.KERNEL_REPLAY_JOBS==="1"&&pr.environment.KERNEL_REPLAY_BATCH_SIZE==="1");
   const root="/home/runner/work/_temp/p196-original18-standalone/context",rt="/home/runner/work/_temp/p196-retained317-exact-r95-runtime/runtime";
   const cmd=kind==="replay"?[rt+"/checker/.lake/build/bin/lean4checker","-v",t.module]:[rt+"/toolchain/bin/lean","-j1","-DautoImplicit=false","-DElab.async=false","-DwarningAsError=true","--root="+root,t.context_audit];
   check("official command "+n,equal(pr.command,cmd)&&pr.cwd===root&&pr.environment.LEAN_PATH===root);
   check("raw streams "+n,eqpin(pr.stdout,id(raw("stages/"+n+"/stdout.bin")))&&eqpin(pr.stderr,id(raw("stages/"+n+"/stderr.bin")))&&raw("stages/"+n+"/stderr.bin")==="");
   check("input types "+n,eqpin(si.source,t.source)&&eqpin(si.audit,t.audit)&&equal(si.full_statements,t.full_statements)&&si.source_compilation===false);
   check("full context "+n,equal(pins(si.context_before),ctx)&&equal(pins(r.context_before),ctx)&&equal(pins(r.context_after),ctx));
   const direct=Object.fromEntries(t.imports.map(m=>[m,objects[m]]));
   check("same dependencies "+n,equal(pins(si.direct_dependency_objects),direct)&&equal(pins(r.direct_dependency_objects),direct));
   check("no stage credit "+n,r.source_compiles===0&&r.new_mathematical_credit===0&&r.ledger_written===false&&r.canonical_replay_key===null&&r.trace===null);
   const out=raw("stages/"+n+"/stdout.bin");
   if(kind==="replay")check("checker module "+n,out==="replaying "+t.module+"\n");
   else{const found={};for(const m of out.matchAll(/'([^']+)' depends on axioms: \[([\s\S]*?)\]/g))found[m[1]]=m[2].split(",").map(x=>x.trim()).sort();check("full audit axiom lines "+n,equal(found,t.expected_axioms)&&equal(r.observed_axioms,t.expected_axioms));}
  }
 }

 check("8 endpoints 68 arguments",ne===8&&na===68);
 check("final27",Object.keys(a.final27_objects).length===27&&equal(pins(a.final27_objects),objects));
 check("final68",Object.keys(a.final68_context_records).length===68&&equal(pins(a.final68_context_records),ctx));
 for(const phase of ["before-native","after-native"]){
  const co=obj("compiler-"+phase+".json"),pr=obj("stages/compiler-"+phase+"/process-result.json");
  check("compiler raw "+phase,equal(a.compiler_observations[phase],co)&&equal(co.process,pr));
  check("exact compiler "+phase,co.lean_identity.sha256===input.compiler_sha256&&co.lean_identity.bytes===8880&&co.status==="EXACT_VERSION_PASSED"&&co.version==="Lean (version 4.19.0, x86_64-unknown-linux-gnu, commit 6caaee842e94, Release)"&&raw("stages/compiler-"+phase+"/stdout.bin")===co.version+"\n");
  check("version success "+phase,pr.returncode===0&&pr.raw_streams_complete===true&&pr.status==="PASS"&&pr.failure===null&&pr.warning_seen===false);
 }
 check("attempt complete",at.status===a.status&&at.failure===null&&at.parent25_validation_completed===true&&at.raw_export_errors.length===0&&at.present_objects_are_not_acceptance===true&&equal(at.stage_records,a.stage_records));
 const cc=input.custody_console;
 check("custody complete",cc.status==="COMPLETE_OUTPUT_INVENTORY"&&cc.whole317_verified===true&&cc.files===410&&cc.custody_errors===0&&cc.unverified_files===0&&cc.native_acceptance===false);
 check("one original317 intake",equal(cc.request_counts,{current_job_metadata_requests:1,parent_archive_endpoint_requests:1,parent_storage_transfers:1}));
 check("compact25 metadata",input.compact_console.status==="EXACT_COMPACT25_SELECTION_READY"&&input.compact_console.files===211&&input.compact_console.bytes===622352851&&input.compact_console.new_mathematical_credit===0);
 for(const [num,name,bytes,digest] of [[17951910982,"retained317-r95-interop-52048424960-1",5398616627,"sha256:a9d884a839e4eee3d7993482ebbade4e24f527c0f61ccbf36a986f72bc97d2e6"],[17951617177,"compact25-r95-52048424960-1",622486777,"sha256:5f130206584b02d846e1f8cba1adbcba82095bae6e1a15538a3f13d7b3d599a3"]]){
  const ar=input.observed_artifacts.artifacts.find(x=>x.id===num);
  check("delivery "+num,ar&&ar.name===name&&ar.size_in_bytes===bytes&&ar.digest===digest&&!ar.expired&&ar.workflow_run.id===input.run_id&&ar.workflow_run.head_sha===input.source_commit);
 }
 return {schema:"p196-actual320-root-review-v1",passed:checks.filter(x=>x.pass).length,failed:checks.filter(x=>!x.pass).length,checks,native_executions:0,provider_requests:0,new_mathematical_credit:0};
}

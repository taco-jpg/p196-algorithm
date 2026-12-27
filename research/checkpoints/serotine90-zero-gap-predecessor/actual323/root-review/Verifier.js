function verifyActual323(I,U){
 const C=[],ck=(name,p)=>C.push({name,pass:!!p}),P=s=>U.parseLosslessJSON(s).value,E=(a,b)=>U.equalLosslessValues(a,b);
 const ID=s=>U.rawIdentity(U.utf8Encode(s)),pin=r=>r&&({bytes:r.bytes,git_blob:r.git_blob||r.computed_git_blob,sha256:r.sha256}),EP=(a,b)=>E(pin(a),pin(b)),PM=m=>Object.fromEntries(Object.entries(m).map(([k,v])=>[k,pin(v)]));
 const R=n=>{if(typeof I.original_raw[n]!=="string")throw Error(n);return I.original_raw[n]},O=n=>P(R(n));
 const a=O("fresh2-acceptance.json"),v=O("compact25-validation.json"),attempt=O("attempt-result.json"),s=P(I.spec),binding=P(I.activation),parent=P(I.parent);
 ck("fixed scope",ID(I.spec).computed_git_blob==="889d096e4c244ab96239003edff580196c223449");
 ck("fixed actual activation",ID(I.activation).computed_git_blob==="efe9329f9a61e9b84749e273b2b46b70b744ce5d");
 ck("admitted parent",ID(I.parent).computed_git_blob==="d06efefc91a98e9d7b1c8c749182c71212160a20");
 ck("terminal job",I.jobs.jobs.length===1&&I.jobs.jobs[0].id===160944391370&&I.jobs.jobs[0].conclusion==="success"&&I.jobs.jobs[0].steps.every(x=>x.conclusion==="success"));
 ck("original49 complete",Object.keys(I.original_raw).length===49&&I.index.file_count===49&&I.index.begin_records===49&&I.index.chunk_records===50&&I.index.complete_records===49&&I.index.raw_byte_total===714006);
 for(const f of I.index.files)ck("raw "+f.member,EP(ID(R(f.member)),f.record));
 ck("same execution",a.source_commit==="ae10913c3ba6034d36c095045057ff53528ffadc"&&a.base_commit==="72a6a4175b187fce03269a46b832a5e5f1e4e1ae"&&a.run_id===52051810530&&a.job_id===160944391370&&a.attempt===1&&binding.base_commit===a.base_commit);
 ck("complete new two",a.status==="TWO_NEW_MODULES_TWO_FULL_ENDPOINTS63_ACCEPTED"&&a.fresh_module_count===2&&a.fresh_full_endpoint_count===2&&a.fresh_explicit_arguments===63&&a.fresh_source_compilations===2&&a.fresh_same_object_replays===2&&a.fresh_full_imported_audits===2&&a.current_stage_records.length===6);
 ck("no old proof or ledger run",["retained_prefix_recompilations","retained_prefix_replays","retained_prefix_audit_reruns","provider_requests_by_component","infrastructure_new_mathematical_credit","canonical_ledger_entries_added"].every(k=>a[k]===0)&&a.canonical_ledger_written===false&&a.canonical_replay_key===null&&a.trace_synthesized===false&&a.whole_genuine_ledger_unchanged===true);
 ck("parent restoration",v.status==="EXACT25_PARENT_OBJECTS_AND_FULL60_CONTEXT_RESTORED"&&v.retained_objects===25&&v.retained_context_files===60&&v.accepted_object_recompilations===0&&v.accepted_object_replays===0&&v.runtime_provider_requests===0);
 ck("parent60 exact",E(PM(v.parent_context_epoch),PM(s.parent_context))&&E(PM(v.parent_context_epoch),PM(parent.retained_context))&&E(a.parent_context_epoch,v.parent_context_epoch));
 ck("actual317 authority",E(a.native_parent,v.native_parent)&&v.native_parent.source_commit==="103f220a8b01f6adac22aab770041b0fb2965356"&&v.native_parent.run_id===52043087589&&v.native_parent.job_id===160916187701&&v.native_parent.acceptance_record.git_blob==="d9150bd2476f080b2cbd1aa45779fafe9cc1790b");
 ck("whole compact",a.whole_compact_preserved.bytes===622486777&&a.whole_compact_preserved.sha256==="5f130206584b02d846e1f8cba1adbcba82095bae6e1a15538a3f13d7b3d599a3"&&E(a.whole_compact_preserved,v.whole_compact_record));
 ck("compact original authority",E(a.compact_carrier,v.compact_carrier)&&a.compact_carrier.artifact_id===17951617177&&a.compact_carrier.source_commit==="24480b4b14d9c3e90f155ced1e959dbd8e7308a2"&&a.compact_carrier.run_id===52048424960&&a.compact_carrier.job_id===160933437764);
 ck("selection without invented prehash",a.compact_carrier.selection_record===null&&a.compact_carrier.selection_identity_mode==="FIXED_MEMBER_OF_AUTHENTICATED_COMPACT_ZIP"&&a.compact_carrier.selected_files===211&&a.compact_carrier.archive_files===212);
 ck("original binding",a.compact_carrier.primary_binding_record.git_blob==="033691bdcc963099ab0754ec3067e1ce2d5011cc"&&a.compact_carrier.primary_binding_record.bytes===106759);
 ck("genuine ledger unchanged",EP(a.whole_genuine_current295_ledger,s.parent_contract.genuine_current295_ledger)&&EP(v.whole_genuine_ledger,a.whole_genuine_current295_ledger));
 const ctx=PM(v.parent_context_epoch),old=v.parent_object_epoch;
 ck("exact25 objects",Object.keys(old).length===25&&Object.entries(old).every(([m,r])=>EP(r,v.parent_context_epoch[m.replaceAll(".","/")+".olean"])));
 for(const t of s.targets){ctx[t.context_source]=pin(t.source);ctx[t.context_audit]=pin(t.audit);}
 const root="/home/runner/work/_temp/p196-original18-standalone/context",rt="/home/runner/work/_temp/p196-fresh2-exact-r95-runtime",lean=rt+"/"+s.runtime.lean_relative_path,checker=rt+"/"+s.runtime.checker_relative_path;
 const flags=["-j1","-DautoImplicit=false","-DElab.async=false","-DwarningAsError=true","--root="+root];
 function process(n,pr,start,cmd){
  ck("command "+n,E(pr.command,cmd)&&E(start.command,cmd));
  ck("native clean "+n,pr.name===n&&pr.source_commit===a.source_commit&&pr.status==="PASS"&&pr.returncode===0&&pr.failure===null&&pr.cleanup_error===null&&pr.interrupted_signal===null&&pr.timed_out===false&&pr.warning_seen===false&&pr.stream_limit_exceeded===false&&pr.residual_group_after_leader_exit===false&&pr.raw_streams_complete===true);
  ck("raw streams "+n,EP(pr.stdout,ID(R("stages/"+n+"/stdout.bin")))&&EP(pr.stderr,ID(R("stages/"+n+"/stderr.bin")))&&R("stages/"+n+"/stderr.bin")==="");
  ck("strict environment "+n,pr.cwd===root&&pr.environment.LEAN_PATH===root&&pr.environment.LEAN_SYSROOT===rt+"/runtime/toolchain"&&pr.environment.LEAN_NUM_THREADS==="1"&&pr.environment.KERNEL_REPLAY_JOBS==="1"&&pr.environment.KERNEL_REPLAY_BATCH_SIZE==="1"&&pr.virtual_memory_bytes===8589934592&&pr.default_stack_unchanged===true&&pr.cpu_affinity.length===1);
  ck("same start limits "+n,E(start.environment,pr.environment)&&E(start.timeout_seconds,pr.timeout_seconds)&&E(start.cpu_remaining_seconds,pr.cpu_remaining_seconds));
 }
 let prev=null,nargs=0,neps=0;
 for(let i=0;i<2;i++){
  const t=s.targets[i],h=I.targets[i],m=a.fresh_modules[t.module];
  ck("exact target texts "+t.module,EP(ID(h.source),t.source)&&EP(ID(h.audit),t.audit)&&EP(m.source,t.source));
  ck("complete target contract "+t.module,E(m.full_statements,t.full_statements)&&E(m.endpoints,t.endpoints)&&m.status==="STANDALONE_EXACT_SOURCE_SAME_OBJECT_FULL_INTERFACE_ACCEPTED"&&m.object.bytes>0&&m.ledger_written===false&&m.canonical_replay_key===null&&m.trace===null);
  for(const f of t.full_statements){nargs+=f.explicit_arguments;neps++;ck("full literal type "+f.endpoint,h.source.includes(f.public_header)&&h.audit.includes(f.full_header)&&h.audit.includes(f.full_call)&&f.argument_names.length===f.explicit_arguments);ck("allowed axioms "+f.endpoint,E(m.observed_axioms[f.endpoint],["Classical.choice","Quot.sound","propext"]));}
  for(let j=0;j<3;j++){
   const k=["compile","replay","audit"][j],n=String(i*3+j+1).padStart(2,"0")+"-"+k,r=O("stage-results/"+n+".json"),si=O("stage-inputs/"+n+".json"),pr=O("stages/"+n+"/process-result.json"),start=O("stages/"+n+"/started.json"),link=a.current_stage_records[i*3+j];
   const cmd=k==="compile"?[lean,...flags,"-o",t.context_object,t.context_source]:k==="audit"?[lean,...flags,t.context_audit]:[checker,"-v",t.module];
   ck("original stage link "+n,link.name===n&&link.kind===k&&link.module===t.module&&link.status==="PASS"&&EP(link.record,ID(R("stage-results/"+n+".json"))));
   ck("full process joined "+n,E(r.process,pr)&&E(r.command,cmd)&&r.status==="PASS"&&r.error===null&&r.kind===k&&r.module===t.module&&r.classification==="NEW_SOURCE");
   process(n,pr,start,cmd);
   ck("exact source imports "+n,EP(si.source,t.source)&&E(si.direct_dependency_objects,r.direct_dependency_objects)&&E(Object.keys(r.direct_dependency_objects).sort(),t.imports.slice().sort())&&Object.entries(r.direct_dependency_objects).every(([module,obj])=>E(obj,old[module])));
   ck("full before epoch "+n,E(PM(r.context_before),ctx)&&E(si.context_before,r.context_before)&&(!prev||E(prev,r.context_before)));
   ck("retained physical records "+n,Object.entries(r.context_before).every(([p,x])=>E(x,r.context_after[p]))&&Object.entries(v.parent_context_epoch).every(([p,x])=>E(x,r.context_before[p])));
   if(k==="compile")ctx[t.context_object]=pin(m.object);
   ck("only selected addition "+n,E(PM(r.context_after),ctx)&&Object.keys(r.context_after).length===65+i);
   ck("no fabricated trace "+n,r.canonical_replay_key===null&&r.ledger_written===false&&r.trace_synthesized===false);
   if(k==="replay")ck("same object replay "+n,r.observed_axioms===null&&R("stages/"+n+"/stdout.bin")==="replaying "+t.module+"\n"&&E(r.context_before,r.context_after));
   else {ck("source and audit axiom observations "+n,E(r.observed_axioms,m.observed_axioms)&&t.endpoints.every(ep=>R("stages/"+n+"/stdout.bin").includes("'"+ep+"' depends on axioms:")));if(k==="audit")ck("full imported audit "+n,si.full_interface_count===t.full_statements.length&&E(r.context_before,r.context_after)&&pr.timeout_seconds<=60);}
   prev=r.context_after;
  }
 }
 ck("full2/63",neps===2&&nargs===63);
 ck("complete final27/66",a.final_context_objects===27&&a.final_context_files===66&&Object.keys(a.final_context_records).length===66&&E(PM(a.final_context_records),ctx)&&E(a.final_context_records,prev)&&Object.keys(ctx).filter(p=>p.endsWith(".olean")).length===27);
 for(const phase of["before-native","after-native"]){const n="compiler-"+phase,r=O(n+".json"),pr=O("stages/"+n+"/process-result.json"),start=O("stages/"+n+"/started.json");ck("compiler observation "+phase,E(a.compiler_observations[phase],r)&&r.status==="EXACT_VERSION_PASSED"&&r.version===s.runtime.expected_version&&r.lean_identity.sha256===s.runtime.lean_sha256&&r.lean_identity.bytes===8880&&E(r.process,pr));process(n,pr,start,[lean,"--version"]);}
 ck("same compiler epoch",E(a.compiler_observations["before-native"].lean_identity,a.compiler_observations["after-native"].lean_identity));
 ck("attempt confirms full acceptance",attempt.status===a.status&&attempt.failure===null&&attempt.source_commit===a.source_commit&&attempt.run_id===a.run_id&&attempt.job_id===a.job_id&&E(attempt.completed_stage_records,a.current_stage_records)&&E(attempt.accepted_fresh_modules,a.fresh_modules)&&attempt.raw_export_errors.length===0);
 const art=I.artifacts.artifacts[0],c=I.custody;
 ck("one current artifact",I.artifacts.total_count===1&&art.id===17953300472&&art.size_in_bytes===1305798291&&art.digest==="sha256:f7485a1328bc9607183d47e614e1eab7ea94b0a7de0fd6d51ff271f972f1888c"&&art.workflow_run.head_sha===a.source_commit&&art.workflow_run.id===a.run_id);
 ck("complete custody",c.status==="COMPLETE_OUTPUT_INVENTORY"&&c.files===461&&c.custody_errors===0&&c.unverified_files===0&&c.whole_compact_verified===true&&c.native_acceptance===false&&c.binding_record.computed_git_blob==="4005d12e8fcbd6e480f04f4ceed8c62da5c5c714"&&c.binding_record.bytes===121841);
 ck("single compact transfer",E(c.request_counts,{current_job_metadata_requests:1,parent_archive_endpoint_requests:1,parent_storage_transfers:1}));
 const failed=C.filter(x=>!x.pass);return {schema:"p196-root179-actual323-checks-v1",status:failed.length?"FAIL":"PASS",checks:C.length,failures:failed.length,failed,results:C,lossless_native_record_comparisons:true,native_reexecution:false};
}
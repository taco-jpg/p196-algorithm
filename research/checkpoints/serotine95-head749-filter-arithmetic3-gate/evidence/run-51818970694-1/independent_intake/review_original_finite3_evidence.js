function reviewFiniteThreeNativeEvidence(input) {
  const {texts,members,bindings,priorOldModules,priorClosurePin}=input;
  const checks=[],results=[],receipts=[];
  const stable=x=>Array.isArray(x)?x.map(stable):x&&typeof x==="object"?Object.fromEntries(Object.keys(x).sort().map(k=>[k,stable(x[k])])):x;
  const eq=(a,b)=>JSON.stringify(stable(a))===JSON.stringify(stable(b));
  const ck=(id,ok,details)=>checks.push({id,status:ok?"PASS":"FAIL",details});
  const read=p=>{if(!(p in texts))throw Error("Missing original text "+p);return JSON.parse(texts[p]);};
  const pin=p=>{if(!(p in members))throw Error("Missing original member "+p);return members[p];};
  const mp=(m,s)=>m.replaceAll(".","/")+s;
  const axioms=log=>Object.fromEntries([...log.matchAll(/'([^']+)' depends on axioms:\s*\[([^\]]*)\]/g)].map(m=>[m[1],m[2].split(",").map(x=>x.trim()).filter(Boolean).sort()]));
  const run=bindings.original,observations=bindings.observed_original_acceptances;
  const manifest=read("artifact-bindings.json"),dep=read("dependency-context.json"),id=read("actual-run-identity.json"),out=read("native-attempt-result.json"),scope=read("controls/scope.json");
  const closure=read("controls/minimal-dependency-closure.json"),types=read("controls/FULL_TYPE_INVENTORY.json"),project=read("controls/PROJECT_CLOSURE.json"),inventory=read("actual-context-inventory.json"),runtime=read("actual-provider-files/runtime_manifest.json"),preflight=read("preflight.json");
  ck("manifest_identity",manifest.head===run.head_sha&&manifest.mode==="standalone",{head:manifest.head,mode:manifest.mode});
  ck("manifest_167_pins",Object.keys(manifest.files).length===167,Object.keys(manifest.files).length);
  ck("manifest_exact_set",eq(Object.keys(manifest.files).sort(),Object.keys(members).filter(p=>p!=="artifact-bindings.json").sort()),167);
  for(const [p,v] of Object.entries(manifest.files))ck("manifest:"+p,v.bytes===pin(p).bytes&&v.sha256===pin(p).sha256,v);
  ck("original_run_identity",id.source_commit===run.head_sha&&id.github_run_id===String(run.run_id)&&id.github_run_attempt===String(run.run_attempt)&&id.mode==="standalone",id);
  ck("no_canonical_credit",id.canonical_verifier_invoked===false&&id.canonical_ledger_written===false&&id.full_cohort_acceptance_present===true,id);
  ck("frozen_scope",scope.status==="FROZEN"&&scope.source_commit===bindings.original_source_packet_commit&&scope.targets.length===3&&scope.new_module_count===3&&scope.new_endpoint_count===3&&scope.new_native_stages===9,{status:scope.status,source_commit:scope.source_commit,modules:scope.new_module_count,endpoints:scope.new_endpoint_count,stages:scope.new_native_stages});
  ck("preflight_original",preflight.status==="PASS"&&preflight.head===run.head_sha&&preflight.base===scope.activation_base&&preflight.canonical_verifier_invoked===false&&eq(preflight.new_modules,scope.targets.map(x=>x.module))&&eq(preflight.new_endpoints,scope.targets.flatMap(x=>x.endpoints)),{status:preflight.status,head:preflight.head,base:preflight.base});
  ck("trusted_old_inventory",eq(project.old_modules,priorOldModules)&&project.old_module_count===7,project.old_module_count);
  ck("trusted_runtime_closure",pin("controls/minimal-dependency-closure.json").sha256===priorClosurePin.sha256&&pin("controls/minimal-dependency-closure.json").git_blob===priorClosurePin.git_blob,priorClosurePin);
  ck("restored_seven_original",dep.status==="RESTORED_ORIGINAL_ACCEPTED_CONTEXT"&&dep.head===run.head_sha&&dep.old_module_count===7&&Object.keys(dep.dependencies).length===7&&dep.source_object_files===14,{status:dep.status,head:dep.head,count:dep.old_module_count,source_object_files:dep.source_object_files});
  ck("zero_old_native",dep.old_builds===0&&dep.old_replays===0&&dep.new_tool_builds===0&&dep.lake_trace_synthesized===false&&dep.ledger_written===false&&inventory.original_dependency_native_calls===0,{builds:dep.old_builds,replays:dep.old_replays,tools:dep.new_tool_builds,trace:dep.lake_trace_synthesized,ledger:dep.ledger_written});
  const old=Object.fromEntries(project.old_modules.map(x=>[x.module,x]));
  ck("seven_names",eq(Object.keys(old).sort(),Object.keys(dep.dependencies).sort()),Object.keys(old));
  for(const [name,o] of Object.entries(old))for(const role of ["source","object"]){
    const expected={bytes:o[role+"_bytes"],sha256:o[role+"_sha256"]};
    ck("old:"+name+":"+role,eq(dep.dependencies[name][role],expected),expected);
    ck("old_inventory:"+name+":"+role,eq(inventory.files[mp(name,role==="source"?".lean":".olean")],expected),expected);
  }
  ck("official_checker_source",dep.checker_source_commit===closure.runtime.checker_commit,dep.checker_source_commit);
  for(const role of ["lean","checker"])ck("runtime:"+role,dep.toolchain[role].sha256===closure.toolchain[role].sha256,dep.toolchain[role]);
  ck("toolchain_version",runtime.toolchain==="leanprover/lean4:v4.19.0",runtime.toolchain);
  ck("standard_objects",eq(Object.fromEntries(dep.standard_imports.map(x=>[x.module,x.sha256])),Object.fromEntries(closure.standard_imports.map(x=>[x.module,x.sha256]))),dep.standard_imports);
  const standard={};
  for(const x of dep.standard_imports){
    const matching=runtime.files.filter(r=>r.type==="file"&&r.path==="runtime/toolchain/lib/lean/"+mp(x.module,".olean"));
    ck("runtime_file:"+x.module,matching.length===1&&matching[0].sha256===x.sha256,{module:x.module,files:matching});
    if(matching.length===1)standard[x.module]={bytes:matching[0].bytes,sha256:matching[0].sha256};
  }
  for(const [key,path] of [["scope_sha256","controls/scope.json"],["project_closure_sha256","controls/PROJECT_CLOSURE.json"],["closure_sha256","controls/minimal-dependency-closure.json"],["adapter_sha256","controls/restore_existing_head312_imports.py"],["legacy_imports_sha256","controls/LEGACY_IMPORTS.json"],["intake_sha256","controls/INTAKE.json"]]){
    ck("context_binding:"+key,dep[key]===pin(path).sha256&&preflight[key]===pin(path).sha256,pin(path).sha256);
  }
  ck("original_source_origins",eq(scope.targets.map(x=>x.source_origin_commit),["8d47ec40f8fe0c584290cd0f1af69feb2e5ba935","c8adc5a7322e081115b2e8d8b146bfe8dc61af08","7bd324e477c6e382bd67c32c61968e67577fdd87"]),scope.targets.map(x=>x.source_origin_commit));
  ck("three_original_observations",observations.length===3&&eq(observations.map(x=>x.module),scope.targets.map(x=>x.module)),observations.map(x=>x.module));
  const sourceMap=Object.fromEntries(scope.targets.map(x=>[x.module,x.source_sha256]));
  const objects=Object.fromEntries(project.old_modules.map(x=>[x.module,{bytes:x.object_bytes,sha256:x.object_sha256}]));
  const targetObjects={};
  for(let i=0;i<3;i++){
    const e=scope.targets[i],m=e.module,sn="actual-target-files/"+mp(m,".lean"),an="actual-imported-audits/ImportedAudit"+(i+1)+".lean.txt",s=texts[sn],a=texts[an],reviewPath="controls/"+e.original_source_review.local_file,review=read(reviewPath);
    for(const [role,p] of [["source",sn],["audit",an]])ck(role+":"+m,pin(p).bytes===e[role+"_bytes"]&&pin(p).sha256===e[role+"_sha256"]&&pin(p).git_blob===e[role+"_git_blob"],pin(p));
    for(const p of ["original-target-inputs/"+m+"/source.lean.txt","target-sources/"+mp(m,".lean.txt")])ck("source_copy:"+p,texts[p]===s,pin(p));
    for(const p of ["original-target-inputs/"+m+"/audit.lean.txt","ImportedAudit"+(i+1)+".lean.txt"])ck("audit_copy:"+p,texts[p]===a,pin(p));
    ck("imports:"+m,eq([...s.matchAll(/^import (.+)$/gm)].map(x=>x[1]),e.imports),e.imports);
    ck("audit_import:"+m,eq([...a.matchAll(/^import (.+)$/gm)].map(x=>x[1]),[m]),m);
    ck("axiom_commands:"+m,eq([...s.matchAll(/^#print axioms (.+)$/gm)].map(x=>x[1]),e.source_axiom_commands)&&eq([...a.matchAll(/^#print axioms (.+)$/gm)].map(x=>x[1]),e.audit_axiom_commands),e.endpoints);
    const rp=pin(reviewPath),er=e.original_source_review;
    ck("genuine_review_pin:"+m,rp.bytes===er.bytes&&rp.sha256===er.sha256&&rp.git_blob===er.git_blob,rp);
    ck("genuine_review_origin:"+m,review.reviewed_commit===e.source_origin_commit&&review.source.path===e.source_origin_path&&review.source.sha256===e.source_sha256&&review.audit.path===e.audit_origin_path&&review.audit.sha256===e.audit_sha256,{reviewed_commit:review.reviewed_commit,source_origin:e.source_origin_commit});
    ck("genuine_review_status:"+m,review.schema==="p196-independent-source-api-review-v1"&&review.checks_failed===0&&review.blockers.length===0&&review.native_acceptance===false,{status:review.status,checks_failed:review.checks_failed,native_acceptance:review.native_acceptance});
    const examples=[...a.matchAll(/^example\b([\s\S]*?)\s*:=/gm)].map(x=>x[1].trim()),ts=types.types.filter(x=>x.module===m);
    ck("full_type_count:"+m,examples.length===e.endpoints.length&&ts.length===e.endpoints.length&&e.explicit_imported_types===e.endpoints.length,{examples:examples.length,types:ts.length});
    for(let j=0;j<ts.length;j++){
      const x=ts[j],marker="theorem "+x.name,from=s.indexOf(marker),end=s.indexOf(":=",from),actual=from<0?"":s.slice(from+marker.length,end).trim();
      ck("full_type:"+x.endpoint,examples[j]===x.full_expanded_type.trim()&&actual===x.full_public_type.trim()&&actual===review.full_public_types[x.endpoint].trim()&&x.full_expanded_type===x.full_public_type,{endpoint:x.endpoint,bytes:x.full_type_utf8_bytes});
    }
    const on="actual-target-files/"+mp(m,".olean");
    targetObjects[m]={bytes:pin(on).bytes,sha256:pin(on).sha256};
    objects[m]=targetObjects[m];
    ck("accepted_object_pin:"+m,eq(targetObjects[m],observations[i].object),pin(on));
    ck("original_observed_source:"+m,e.source_sha256===observations[i].source_sha256&&e.source_bytes===observations[i].source_bytes&&scope.source_commit===observations[i].original_source_packet_commit&&run.head_sha===observations[i].source_commit,observations[i].source_sha256);
    results.push({module:m,target_index:i+1,source:pin(sn),audit:pin(an),source_origin_commit:e.source_origin_commit,source_origin_path:e.source_origin_path,audit_origin_path:e.audit_origin_path,endpoints:e.endpoints,full_public_types:Object.fromEntries(ts.map(x=>[x.endpoint,x.full_public_type])),original_source_review:{...er},object:pin(on),status:"STANDALONE_ACCEPTED_MODULE",trace:null,canonical_replay_key:null});
  }
  let aggregate=0;
  const logs={};
  for(const [i,kind,pass] of [1,2,3].flatMap(i=>["compile","replay","audit"].map(kind=>[i,kind,true]))){
    const e=scope.targets[i-1],m=e.module,n=String(i).padStart(2,"0")+"-"+kind,p="stages/"+n+".json",st=read(p),start=read("stages/"+n+".started.json"),lp="logs/"+n+".log",log=texts[lp],obj=targetObjects[m];
    const direct=Object.fromEntries(e.imports.map(x=>[x,objects[x]||standard[x]]));
    ck("stage_identity:"+n,st.module===m&&st.kind===kind,{module:st.module,kind:st.kind});
    ck("stage_outcome:"+n,pass?st.status==="PASS"&&st.returncode===0&&st.failure===null&&st.warning_seen===false:st.status==="FAILED"&&st.returncode===1&&st.warning_seen===false,{status:st.status,returncode:st.returncode,failure:st.failure});
    ck("stage_completion:"+n,st.timed_out===false&&st.interrupted===false,{timed_out:st.timed_out,interrupted:st.interrupted});
    ck("limits:"+n,st.address_space_limit_bytes===8589934592&&st.cpu_affinity.length===1&&st.elapsed_seconds>=0&&st.elapsed_seconds<=1200&&st.aggregate_wall_seconds>=aggregate&&st.aggregate_wall_seconds<=1200,{bytes:st.address_space_limit_bytes,cpu:st.cpu_affinity,elapsed:st.elapsed_seconds,aggregate:st.aggregate_wall_seconds});
    aggregate=st.aggregate_wall_seconds;
    ck("dependency_context:"+n,st.dependency_context_sha256===pin("dependency-context.json").sha256,st.dependency_context_sha256);
    ck("direct_imports:"+n,e.imports.every(x=>!!direct[x])&&eq(st.direct_dependency_bindings,direct),direct);
    ck("unchanged_sources:"+n,eq(st.source_hashes_before,st.source_hashes_after)&&eq(st.source_hashes_before,sourceMap),st.source_hashes_after);
    ck("object_after:"+n,eq(st.object_hashes_after[m],obj),st.object_hashes_after[m]);
    ck("other_target_objects:"+n,Object.entries(st.object_hashes_before).every(([name,v])=>name===m||eq(st.object_hashes_after[name],v)),true);
    const flags=["-j1","-DautoImplicit=false","-DElab.async=false","-DwarningAsError=true"];
    const command=kind==="compile"?[dep.toolchain.lean.path,...flags,"-o",mp(m,".olean"),mp(m,".lean")]:kind==="replay"?[dep.toolchain.checker.path,"-v",m]:[dep.toolchain.lean.path,...flags,"ImportedAudit"+i+".lean"];
    ck("strict_command:"+n,eq(st.command,command),st.command);
    ck("same_object_replay_audit:"+n,kind==="compile"?st.object_hashes_before[m]===null:eq(st.object_hashes_before,st.object_hashes_after),kind);
    for(const k of ["command","cwd","environment","module","kind","source_hashes_before","object_hashes_before","direct_dependency_bindings"])ck("start:"+n+":"+k,eq(start[k],st[k]),k);
    ck("start_source_timeout:"+n,start.source_sha256===e.source_sha256&&start.timeout_seconds>0&&start.timeout_seconds<=1200,{source:start.source_sha256,timeout:start.timeout_seconds});
    ck("one_thread:"+n,st.environment.LEAN_PATH===st.cwd&&["LEAN_NUM_THREADS","KERNEL_REPLAY_JOBS","KERNEL_REPLAY_BATCH_SIZE"].every(k=>st.environment[k]==="1"),st.environment);
    ck("log_hash:"+n,st.log_sha256===pin(lp).sha256,st.log_sha256);
    if(pass)ck("no_warning_sorry:"+n,!/\bwarning\s*:|declaration uses ['"]sorry|\bsorryAx\b/i.test(log),true);
    receipts.push({name:n,sha256:pin(p).sha256,status:st.status});logs[n]=log;
  }
  const acceptedRecords=[];
  for(let i=0;i<3;i++){
    const e=scope.targets[i],m=e.module,prefix=String(i+1).padStart(2,"0"),ap="accepted-modules/"+m+".json",accepted=read(ap),ca=axioms(logs[prefix+"-compile"]),rs=receipts.slice(3*i,3*i+3);
    ck("accepted_original_record:"+m,eq(accepted,observations[i]),pin(ap));
    ck("compile_axiom_names:"+m,eq(Object.keys(ca).sort(),accepted.endpoints.slice().sort()),ca);
    ck("compile_axiom_exact:"+m,eq(ca,accepted.observed_axioms)&&Object.values(ca).every(a=>eq(a,["propext"])),ca);
    ck("audit_axiom_exact:"+m,eq(axioms(logs[prefix+"-audit"]),ca),ca);
    ck("accepted_identity:"+m,accepted.status==="STANDALONE_ACCEPTED_MODULE"&&accepted.module===m&&accepted.source_commit===run.head_sha&&accepted.original_source_packet_commit===scope.source_commit&&eq(accepted.object,targetObjects[m]),{status:accepted.status,source_commit:accepted.source_commit,original_source_packet_commit:accepted.original_source_packet_commit});
    ck("accepted_full_audit:"+m,eq(accepted.endpoints,e.endpoints)&&accepted.explicit_imported_types===1,accepted.endpoints);
    ck("accepted_receipts:"+m,eq(accepted.stage_receipts,rs),rs);
    ck("accepted_checker:"+m,eq(accepted.checker,dep.toolchain.checker)&&accepted.dependency_context_sha256===pin("dependency-context.json").sha256,accepted.checker);
    ck("accepted_null_trace_key:"+m,accepted.trace===null&&accepted.canonical_replay_key===null,{trace:accepted.trace,key:accepted.canonical_replay_key});
    ck("accepted_zero_old_credit:"+m,accepted.old_module_builds===0&&accepted.old_module_replays===0&&accepted.old_mathematical_credit===0&&accepted.canonical_verifier_invoked===false&&accepted.ledger_written===false,0);
    ck("replay_names_same_module:"+m,logs[prefix+"-replay"].trim()==="replaying "+m,logs[prefix+"-replay"].trim());
    acceptedRecords.push(accepted);
  }
  const cohort=read("accepted-targets.json"),names=scope.targets.map(x=>x.module);
  ck("successful_whole_cohort",out.status==="STANDALONE_ACCEPTED_ALL_TARGETS"&&out.mode==="standalone"&&out.native_stage_count===9&&run.conclusion==="success",{status:out.status,count:out.native_stage_count});
  ck("nine_original_receipts",eq(out.receipts,receipts),out.receipts);
  ck("three_accepted_only",eq(out.completed_modules,names),out.completed_modules);
  ck("three_objects_exact",eq(out.produced_objects,targetObjects),out.produced_objects);
  ck("cohort_original_identity",cohort.status==="STANDALONE_ACCEPTED_ALL_TARGETS"&&cohort.source_commit===run.head_sha&&cohort.original_source_packet_commit===scope.source_commit,{status:cohort.status,source_commit:cohort.source_commit,packet:cohort.original_source_packet_commit});
  ck("cohort_original_modules",eq(cohort.modules,Object.fromEntries(acceptedRecords.map(x=>[x.module,x]))),Object.keys(cohort.modules));
  ck("cohort_counts",cohort.endpoint_count===3&&cohort.explicit_imported_types===3&&cohort.native_processes===9&&cohort.strict_compilations===3&&cohort.official_same_object_replays===3,{endpoints:cohort.endpoint_count,processes:cohort.native_processes,compile:cohort.strict_compilations,replay:cohort.official_same_object_replays});
  ck("cohort_zero_old_native",cohort.old_module_builds===0&&cohort.old_module_replays===0&&cohort.old_mathematical_credit===0&&cohort.old_source_object_files_unchanged===14&&cohort.new_tool_builds===0&&cohort.new_trace_files===0&&cohort.new_ledger_entries===0,{builds:cohort.old_module_builds,replays:cohort.old_module_replays,old_files:cohort.old_source_object_files_unchanged});
  ck("cohort_no_canonical_credit",cohort.canonical_verifier_invoked===false&&cohort.canonical_replay_ledger_used===false,{canonical_verifier:cohort.canonical_verifier_invoked,ledger:cohort.canonical_replay_ledger_used});
  ck("cohort_context_scope",cohort.dependency_context_sha256===pin("dependency-context.json").sha256&&cohort.scope_sha256===pin("controls/scope.json").sha256,cohort.dependency_context_sha256);
  ck("cohort_aggregate_bound",cohort.aggregate_wall_seconds>=aggregate&&cohort.aggregate_wall_seconds<=1200&&out.aggregate_wall_seconds>=cohort.aggregate_wall_seconds&&out.aggregate_wall_seconds<=1200,{last_stage:aggregate,cohort:cohort.aggregate_wall_seconds,outcome:out.aggregate_wall_seconds});
  ck("only_nine_stage_records",Object.keys(members).filter(p=>new RegExp("^stages/[0-9]+-[a-z]+[.]json$").test(p)).length===9,9);
  ck("no_new_trace",scope.targets.every(x=>!("actual-target-files/"+mp(x.module,".trace") in members)),true);
  const failed=checks.filter(x=>x.status!=="PASS");
  return {schema:"p196-finite-three-original-native-evidence-validation-v1",status:failed.length?"FAIL":"PASS",checks_passed:checks.length-failed.length,checks_failed:failed.length,checks,results,original_cohort_status:"STANDALONE_ACCEPTED_ALL_TARGETS",accepted_modules:names,original_receipts:receipts,accepted_receipts:acceptedRecords,cohort_receipt:cohort,full_type_inventory:types,old_module_native_calls:0};
}
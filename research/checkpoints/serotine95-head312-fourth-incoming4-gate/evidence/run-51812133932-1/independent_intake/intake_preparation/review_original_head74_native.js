function reviewHead74NativeProgress(input) {
const {texts,members,expected,progress,project,typeInventory}=input;
const checks=[],results=[],receipts=[];
const stable=x=>Array.isArray(x)?x.map(stable):x&&typeof x==="object"?Object.fromEntries(Object.keys(x).sort().map(k=>[k,stable(x[k])])):x;
const eq=(a,b)=>JSON.stringify(stable(a))===JSON.stringify(stable(b));
const ck=(id,ok,details)=>checks.push({id,status:ok?"PASS":"FAIL",details});
const read=p=>{if(!(p in texts))throw Error("Missing original text "+p);return JSON.parse(texts[p]);};
const pin=p=>{if(!(p in members))throw Error("Missing original member "+p);return members[p];};
const mp=(m,s)=>m.replaceAll(".","/")+s;
const axioms=log=>Object.fromEntries([...log.matchAll(/'([^']+)' depends on axioms:\s*\[([^\]]*)\]/g)].map(m=>[m[1],m[2].split(",").map(x=>x.trim()).filter(Boolean).sort()]));
const manifest=read("artifact-bindings.json"),dep=read("dependency-context.json"),id=read("actual-run-identity.json"),out=read("native-attempt-result.json"),scope=read("controls/scope.json");
const closure=read("controls/minimal-dependency-closure.json"),types=read("controls/FULL_TYPE_INVENTORY.json"),run=expected.original_run;
ck("manifest_identity",manifest.head===run.head_sha&&manifest.mode==="standalone",{head:manifest.head,mode:manifest.mode});
ck("manifest_179_pins",Object.keys(manifest.files).length===179,179);
ck("manifest_exact_set",eq(Object.keys(manifest.files).sort(),Object.keys(members).filter(p=>p!=="artifact-bindings.json").sort()),179);
for(const [p,v] of Object.entries(manifest.files))ck("manifest:"+p,v.bytes===pin(p).bytes&&v.sha256===pin(p).sha256,v);
ck("original_run_identity",id.source_commit===run.head_sha&&id.github_run_id===String(run.id)&&id.github_run_attempt==="1"&&id.mode==="standalone",id);
ck("no_canonical_credit",id.canonical_verifier_invoked===false&&id.canonical_ledger_written===false&&id.full_cohort_acceptance_present===false,id);
ck("frozen_scope",scope.status==="FROZEN"&&scope.source_commit===expected.accepted_modules[0].expected.original_source_packet_commit&&scope.targets.length===4&&scope.new_module_count===4&&scope.new_endpoint_count===7&&scope.new_native_stages===12,{status:scope.status,source_commit:scope.source_commit,modules:scope.new_module_count,endpoints:scope.new_endpoint_count,stages:scope.new_native_stages});
ck("trusted_type_inventory",eq(types,typeInventory),types.endpoint_count);
ck("trusted_project_inventory",eq(read("controls/PROJECT_CLOSURE.json"),project),project.old_module_count);
ck("restored_seven_original",dep.status==="RESTORED_ORIGINAL_ACCEPTED_CONTEXT"&&dep.head===run.head_sha&&dep.old_module_count===7&&Object.keys(dep.dependencies).length===7,{status:dep.status,head:dep.head,count:dep.old_module_count});
ck("zero_old_native",dep.old_builds===0&&dep.old_replays===0&&dep.new_tool_builds===0&&dep.lake_trace_synthesized===false&&dep.ledger_written===false,{builds:dep.old_builds,replays:dep.old_replays,tools:dep.new_tool_builds,trace:dep.lake_trace_synthesized,ledger:dep.ledger_written});
const old=Object.fromEntries(project.old_modules.map(x=>[x.module,x]));
ck("seven_names",eq(Object.keys(old).sort(),Object.keys(dep.dependencies).sort()),Object.keys(old));
for(const [name,o] of Object.entries(old))for(const role of ["source","object"])ck("old:"+name+":"+role,eq(dep.dependencies[name][role],{bytes:o[role+"_bytes"],sha256:o[role+"_sha256"]}),dep.dependencies[name][role]);
ck("official_checker_source",dep.checker_source_commit===closure.runtime.checker_commit,dep.checker_source_commit);
for(const role of ["lean","checker"])ck("runtime:"+role,dep.toolchain[role].sha256===closure.toolchain[role].sha256,dep.toolchain[role]);
ck("standard_objects",eq(Object.fromEntries(dep.standard_imports.map(x=>[x.module,x.sha256])),Object.fromEntries(closure.standard_imports.map(x=>[x.module,x.sha256]))),dep.standard_imports);
ck("original_scope_hash",dep.scope_sha256===pin("controls/scope.json").sha256,dep.scope_sha256);
const targets=[...expected.accepted_modules,expected.partial_module],sourceMap=Object.fromEntries(scope.targets.map(x=>[x.module,x.source_sha256]));
const objects=Object.fromEntries(project.old_modules.map(x=>[x.module,{bytes:x.object_bytes,sha256:x.object_sha256}]));
for(const x of targets)objects[x.expected.module]=x.expected_object;
let aggregate=0;
for(let i=1;i<=3;i++){
 const spec=targets[i-1],e=spec.expected,m=e.module,partial=i===3;
 const sn="actual-target-files/"+mp(m,".lean"),on="actual-target-files/"+mp(m,".olean"),an="actual-imported-audits/ImportedAudit"+i+".lean.txt";
 const s=texts[sn],a=texts[an],obj={bytes:pin(on).bytes,sha256:pin(on).sha256};
 ck("target_index:"+m,e.target_index===i,i);
 for(const [role,p]of [["source",sn],["audit",an]])ck(role+":"+m,pin(p).bytes===e[role].bytes&&pin(p).sha256===e[role].sha256&&pin(p).git_blob===e[role].git_blob,pin(p));
 ck("object:"+m,eq(obj,spec.expected_object),pin(on));
 ck("imports:"+m,eq([...s.matchAll(/^import (.+)$/gm)].map(x=>x[1]),e.source_imports),e.source_imports);
 ck("audit_queries:"+m,eq([...a.matchAll(/^#print axioms (.+)$/gm)].map(x=>x[1]),e.audit_axiom_commands),e.audit_axiom_commands);
 const examples=[...a.matchAll(/^example\b([\s\S]*?)\s*:=/gm)].map(x=>x[1].replace(/^\s*:\s*/,"").trim()),ts=types.types.filter(x=>x.module===m);
 ck("audit_count:"+m,examples.length===e.endpoints.length&&ts.length===e.endpoints.length,{examples:examples.length,endpoints:e.endpoints.length});
 for(let j=0;j<ts.length;j++){const t=ts[j];ck("full_type:"+m+"."+t.name,t.full_expanded_type!==undefined?examples[j]===t.full_expanded_type.trim():a.includes(t.exact_original_full_typed_example),{kind:t.full_expanded_type!==undefined?"EXACT_FULL_TYPE":"EXACT_TYPED_EXAMPLE",name:t.name});}
 const direct=Object.fromEntries(e.imports.map(x=>[x,objects[x]])),rs=[],logs={};
 for(const kind of ["compile","replay","audit"]){
  const n=String(i).padStart(2,"0")+"-"+kind,p="stages/"+n+".json",st=read(p),start=read("stages/"+n+".started.json"),lp="logs/"+n+".log",log=texts[lp],pass=!(partial&&kind==="audit");
  ck("stage_identity:"+n,st.module===m&&st.kind===kind,{module:st.module,kind:st.kind});
  ck("stage_outcome:"+n,pass?st.status==="PASS"&&st.returncode===0&&st.failure===null&&st.warning_seen===false:st.status==="FAILED"&&st.returncode!==0,{status:st.status,returncode:st.returncode,warning_seen:st.warning_seen});
  ck("stage_completion:"+n,st.timed_out===false&&st.interrupted===false,{timed_out:st.timed_out,interrupted:st.interrupted});
  ck("limits:"+n,st.address_space_limit_bytes===8589934592&&st.cpu_affinity.length===1&&st.elapsed_seconds>=0&&st.elapsed_seconds<=1200&&st.aggregate_wall_seconds>=aggregate&&st.aggregate_wall_seconds<=1200,{bytes:st.address_space_limit_bytes,cpu:st.cpu_affinity,elapsed:st.elapsed_seconds,aggregate:st.aggregate_wall_seconds});
  aggregate=st.aggregate_wall_seconds;
  ck("dependency_context:"+n,st.dependency_context_sha256===pin("dependency-context.json").sha256,st.dependency_context_sha256);
  ck("direct_imports:"+n,eq(st.direct_dependency_bindings,direct),direct);
  ck("unchanged_sources:"+n,eq(st.source_hashes_before,st.source_hashes_after)&&eq(st.source_hashes_before,sourceMap),st.source_hashes_after);
  ck("object_after:"+n,eq(st.object_hashes_after[m],obj),st.object_hashes_after[m]);
  ck("other_objects:"+n,Object.entries(st.object_hashes_before).every(([name,v])=>name===m||eq(st.object_hashes_after[name],v)),true);
  const flags=["-j1","-DautoImplicit=false","-DElab.async=false","-DwarningAsError=true"];
  const command=kind==="compile"?[dep.toolchain.lean.path,...flags,"-o",mp(m,".olean"),mp(m,".lean")]:kind==="replay"?[dep.toolchain.checker.path,"-v",m]:[dep.toolchain.lean.path,...flags,"ImportedAudit"+i+".lean"];
  ck("strict_command:"+n,eq(st.command,command),st.command);
  ck("same_object_replay_audit:"+n,kind==="compile"?st.object_hashes_before[m]===null:eq(st.object_hashes_before,st.object_hashes_after),kind);
  for(const k of ["command","cwd","environment","module","kind","source_hashes_before","object_hashes_before","direct_dependency_bindings"])ck("start:"+n+":"+k,eq(start[k],st[k]),k);
  ck("start_source_timeout:"+n,start.source_sha256===e.source.sha256&&start.timeout_seconds>0&&start.timeout_seconds<=1200,{source:start.source_sha256,timeout:start.timeout_seconds});
  ck("one_thread:"+n,st.environment.LEAN_PATH===st.cwd&&["LEAN_NUM_THREADS","KERNEL_REPLAY_JOBS","KERNEL_REPLAY_BATCH_SIZE"].every(k=>st.environment[k]==="1"),st.environment);
  ck("log_hash:"+n,st.log_sha256===pin(lp).sha256,st.log_sha256);
  if(pass)ck("no_warning_sorry:"+n,!/\bwarning\s*:|declaration uses ['"]sorry/i.test(log),true);
  if(partial)ck("original_partial_stage:"+n,eq({name:n,...st},progress.head74_completed_actions[{compile:"original_compile",replay:"original_replay",audit:"failed_original_audit"}[kind]]),pin(p).sha256);
  rs.push({name:n,sha256:pin(p).sha256,status:st.status});logs[kind]=log;
 }
 const ca=axioms(logs.compile);
 ck("compile_axiom_names:"+m,eq(Object.keys(ca).sort(),e.endpoints.slice().sort()),ca);
 ck("compile_axiom_allowlist:"+m,Object.values(ca).every(x=>eq(x,["Classical.choice","Quot.sound","propext"])),ca);
 if(!partial){
  const ap="accepted-modules/"+m+".json",accepted=read(ap);
  ck("accepted_original_record:"+m,eq(accepted,progress.accepted_modules[i-1]),pin(ap));
  ck("accepted_identity:"+m,accepted.status==="STANDALONE_ACCEPTED_MODULE"&&accepted.module===m&&accepted.source_commit===e.source_commit&&accepted.original_source_packet_commit===e.original_source_packet_commit&&accepted.source_sha256===e.source.sha256&&accepted.source_bytes===e.source.bytes&&eq(accepted.object,obj),{status:accepted.status,source_commit:accepted.source_commit,original_source_packet_commit:accepted.original_source_packet_commit});
  ck("accepted_full_audit:"+m,eq(accepted.endpoints,e.endpoints)&&accepted.explicit_imported_types===e.endpoints.length&&eq(accepted.observed_axioms,ca)&&eq(axioms(logs.audit),ca),accepted.observed_axioms);
  ck("accepted_receipts:"+m,eq(accepted.stage_receipts,rs),rs);
  ck("accepted_checker:"+m,eq(accepted.checker,dep.toolchain.checker)&&accepted.dependency_context_sha256===pin("dependency-context.json").sha256,accepted.checker);
  ck("accepted_null_trace_key:"+m,accepted.trace===null&&accepted.canonical_replay_key===null,{trace:accepted.trace,key:accepted.canonical_replay_key});
  ck("accepted_zero_old_credit:"+m,accepted.old_module_builds===0&&accepted.old_module_replays===0&&accepted.old_mathematical_credit===0&&accepted.canonical_verifier_invoked===false&&accepted.ledger_written===false,0);
 }else{
  ck("partial_receipts",eq(rs,progress.head74_completed_actions.original_stage_receipt_bindings),rs);
  ck("partial_no_acceptance",!("accepted-modules/"+m+".json" in members),false);
  ck("partial_original_object",eq(obj,progress.head74_completed_actions.object),obj);
  ck("audit_namespace_failure",(logs.audit.match(/error: unknown identifier 'iterPairs'/g)||[]).length===6,logs.audit);
 }
 receipts.push(...rs);
 results.push({module:m,index:i,status:partial?"COMPILE_REPLAY_PASS_AUDIT_FAILED":"STANDALONE_ACCEPTED_MODULE",source:pin(sn),audit:pin(an),object:pin(on),endpoints:e.endpoints,stage_receipts:rs,observed_compile_axioms:ca,trace:null,canonical_replay_key:null,full_acceptance:!partial});
}
const accepted=expected.accepted_modules.map(x=>x.expected.module),partial=expected.partial_module.expected.module,unattempted=progress.head749_original_descriptor.module;
ck("failed_whole_cohort",out.status==="FAILED"&&out.mode==="standalone"&&out.native_stage_count===9,{status:out.status,count:out.native_stage_count});
ck("nine_original_receipts",eq(out.receipts,receipts),out.receipts);
ck("two_accepted_only",eq(out.completed_modules,accepted),out.completed_modules);
ck("three_objects_only",eq(Object.keys(out.produced_objects).sort(),[...accepted,partial].sort())&&results.every(r=>eq(out.produced_objects[r.module],{bytes:r.object.bytes,sha256:r.object.sha256})),out.produced_objects);
ck("no_cohort_receipt",!("accepted-targets.json" in members),false);
ck("Head749_unattempted",!("actual-target-files/"+mp(unattempted,".olean") in members)&&!Object.keys(members).some(p=>p.startsWith("stages/04-"))&&!out.completed_modules.includes(unattempted),unattempted);
ck("no_new_trace",targets.every(x=>!("actual-target-files/"+mp(x.expected.module,".trace") in members)),true);
const failed=checks.filter(x=>x.status!=="PASS");
return {schema:"p196-head74-original-native-progress-validation-v1",status:failed.length?"FAIL":"PASS",checks_passed:checks.length-failed.length,checks_failed:failed.length,checks,results,original_cohort_status:"FAILED",accepted_modules:accepted,partial_module:partial,partial_completed_stages:["compile","replay"],partial_full_acceptance:false,unattempted_module:unattempted,original_receipts:receipts,full_type_inventory:types};
}

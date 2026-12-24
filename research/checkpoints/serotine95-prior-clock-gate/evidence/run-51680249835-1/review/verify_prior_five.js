(function verifyPriorFive(texts,pins,expectedScope){
 const fail=(ok,message)=>{if(!ok)throw Error(message);};
 const canonical=x=>Array.isArray(x)?x.map(canonical):x&&typeof x==="object"?Object.fromEntries(Object.keys(x).sort().map(k=>[k,canonical(x[k])])):x;
 const eq=(a,b)=>JSON.stringify(canonical(a))===JSON.stringify(canonical(b));
 const j=name=>{fail(typeof texts[name]==="string","Missing original JSON "+name);return JSON.parse(texts[name]);};
 const pin=name=>{fail(!!pins[name],"Missing independently checked file pin "+name);return {bytes:pins[name].bytes,sha256:pins[name].sha256};};
 const SOURCE="b6dffb96c4c740c9e3ab6d3b01c48106ecf7e4b2",BASE="07f31877e12b8d854c32dac831ffb65d11922f3c";
 const manifest=j("artifact-bindings.json");
 fail(manifest.head===SOURCE&&manifest.base===BASE&&manifest.mode==="standalone","Original manifest identity");
 for(const[name,p]of Object.entries(manifest.files))fail(eq(pin(name),p),"Original member pin mismatch "+name);
 const scope=j("controls/scope.json");fail(eq(scope,expectedScope),"Frozen scope mismatch");
 const context=j("dependency-context.json"),contextPin=pin("dependency-context.json");
 fail(context.status==="RESTORED_ORIGINAL_ACCEPTED_CONTEXT"&&context.head===SOURCE,"Restored dependency context identity");
 fail(context.old_module_count===186&&Object.keys(context.dependencies).length===186&&context.source_object_files===372,"Dependency count");
 fail(context.old_builds===0&&context.old_replays===0&&context.new_tool_builds===0&&context.lake_trace_synthesized===false&&context.ledger_written===false,"Unexpected old verification or synthetic ledger");
 fail(context.scope_sha256===pin("controls/scope.json").sha256&&context.closure_sha256===pin("controls/StrongEntry_minimal_closure.json").sha256&&context.intake_sha256===pin("controls/INTAKE.json").sha256,"Original control bindings");
 const inventory=j("actual-context-inventory.json");
 let oldFileCount=0;
 for(const e of Object.values(context.dependencies))for(const role of["source","object"]){const path=e[role+"_relative_path"];fail(eq(inventory.files[path],e[role]),"Final old dependency changed "+path);oldFileCount++;}
 fail(oldFileCount===372,"Final old file count");
 fail(!Object.keys(inventory.files).some(n=>n.endsWith(".trace")||n.endsWith("kernel-replay-ok.json")),"Unexpected trace or ledger in standalone context");
 const overall=j("accepted-targets.json"),attempt=j("native-attempt-result.json");
 fail(overall.status==="STANDALONE_ACCEPTED_ALL_THREE"&&attempt.status==="STANDALONE_ACCEPTED_ALL_THREE","Cohort not accepted");
 fail(overall.source_commit===SOURCE&&overall.original_source_packet_commit===scope.source_commit,"Acceptance source identity");
 fail(overall.endpoint_count===5&&overall.explicit_imported_types===5&&overall.strict_compilations===3&&overall.official_same_object_replays===3&&overall.native_processes===9,"Acceptance stage/type counts");
 fail(overall.old_source_object_files_unchanged===372&&overall.old_module_builds===0&&overall.old_module_replays===0&&overall.old_mathematical_credit===0&&overall.new_tool_builds===0,"Old dependency credit");
 fail(overall.canonical_verifier_invoked===false&&overall.canonical_replay_ledger_used===false&&overall.new_trace_files===0&&overall.new_ledger_entries===0,"Standalone identity misrepresented");
 fail(overall.scope_sha256===context.scope_sha256&&overall.dependency_context_sha256===contextPin.sha256,"Acceptance control binding");
 fail(attempt.native_stage_count===9&&attempt.receipts.length===9&&attempt.completed_modules.length===3,"Attempt inventory mismatch");
 const modules=scope.targets.map(t=>t.module);fail(eq(Object.keys(overall.modules).sort(),[...modules].sort())&&eq([...attempt.completed_modules].sort(),[...modules].sort()),"Accepted modules mismatch");
 const allowed=new Set(["propext","Classical.choice","Quot.sound"]);
 function axioms(log){
  const out={};
  const add=(name,values)=>{fail(!Object.prototype.hasOwnProperty.call(out,name),"Duplicate axiom output");fail(values.every(v=>allowed.has(v)),"Unapproved axiom");out[name]=[...values].sort();};
  for(const m of log.matchAll(/'([^']+)' depends on axioms:\s*\[([^\]]*)\]/g))add(m[1],m[2].split(",").map(x=>x.trim()).filter(Boolean));
  for(const m of log.matchAll(/'([^']+)' does not depend on any axioms/g))add(m[1],[]);
  return out;
 }
 const results=[],seenAccepted=new Map(),allReceipts=[];
 const flags=["-j1","-DautoImplicit=false","-DElab.async=false","-DwarningAsError=true"];
 for(let index=0;index<scope.targets.length;index++){
  const t=scope.targets[index],path=t.module.replaceAll(".","/"),number=String(index+1).padStart(2,"0");
  const sourcePin=pin("actual-target-files/"+path+".lean"),objectPin=pin("actual-target-files/"+path+".olean");
  fail(eq(sourcePin,{bytes:t.source_bytes,sha256:t.source_sha256}),"Actual source differs from original target "+t.module);
  const originalSource="original-target-inputs/"+t.source_path.split("/").at(-1),originalAudit="original-target-inputs/"+t.audit_path.split("/").at(-1);
  fail(eq(pin(originalSource),sourcePin),"Original source input changed");
  fail(eq(pin(originalAudit),{bytes:t.audit_bytes,sha256:t.audit_sha256}),"Original audit input changed");
  fail(eq(pin("actual-imported-audits/ImportedAudit"+(index+1)+".lean.txt"),pin(originalAudit)),"Actual expanded audit differs");
  fail((texts[originalAudit].match(/^example\b/gm)??[]).length===t.endpoints.length,"Expanded example count");
  const accepted=j("accepted-modules/"+t.module+".json");
  fail(eq(accepted,overall.modules[t.module]),"Module receipt differs from overall original receipt");
  fail(accepted.status==="STANDALONE_ACCEPTED_MODULE"&&accepted.source_commit===SOURCE&&accepted.original_source_packet_commit===scope.source_commit,"Module acceptance identity");
  fail(accepted.source_sha256===sourcePin.sha256&&accepted.source_bytes===sourcePin.bytes&&eq(accepted.object,objectPin),"Module source/object pin");
  fail(accepted.trace===null&&accepted.canonical_replay_key===null&&accepted.ledger_written===false&&accepted.canonical_verifier_invoked===false,"Synthetic canonical acceptance");
  fail(eq(accepted.endpoints,t.endpoints)&&accepted.explicit_imported_types===t.endpoints.length,"Module endpoint/type mapping");
  fail(accepted.dependency_context_sha256===contextPin.sha256&&eq(accepted.checker,context.toolchain.checker),"Module checker/context binding");
  const stageList=[];
  for(const kind of["compile","replay","audit"]){
   const name=number+"-"+kind,file="stages/"+name+".json",r=j(file),start=j("stages/"+name+".started.json"),log=texts["logs/"+name+".log"];
   fail(r.status==="PASS"&&r.returncode===0&&r.timed_out===false&&r.interrupted===false&&r.failure===null&&r.warning_seen===false,"Actual native stage failed "+name);
   fail(r.module===t.module&&r.kind===kind&&r.dependency_context_sha256===contextPin.sha256,"Stage identity mismatch");
   fail(r.log_sha256===pin("logs/"+name+".log").sha256,"Raw native log binding");
   fail(!/\bwarning\s*:|declaration uses ['"]sorry/im.test(log),"Unexpected native warning");
   fail(r.address_space_limit_bytes===8589934592&&r.cpu_affinity.length===1&&r.aggregate_wall_seconds<=1200&&start.timeout_seconds>0&&start.timeout_seconds<=1200,"Native resource bounds");
   const env=r.environment;fail(env.LEAN_NUM_THREADS==="1"&&env.KERNEL_REPLAY_JOBS==="1"&&env.KERNEL_REPLAY_BATCH_SIZE==="1"&&env.LEAN_PATH===r.cwd&&!Object.prototype.hasOwnProperty.call(env,"GITHUB_TOKEN")&&!Object.prototype.hasOwnProperty.call(env,"LEAN4CHECKER"),"Native environment");
   const command=kind==="compile"?[context.toolchain.lean.path,...flags,"-o",path+".olean",path+".lean"]:kind==="replay"?[context.toolchain.checker.path,"-v",t.module]:[context.toolchain.lean.path,...flags,"ImportedAudit"+(index+1)+".lean"];
   fail(eq(r.command,command)&&eq(start.command,command),"Unexpected actual native command");
   fail(eq(r.source_hashes_before,r.source_hashes_after),"Source changed during native stage");
   for(const target of scope.targets)fail(r.source_hashes_before[target.module]===target.source_sha256,"Wrong target source in stage");
   if(kind==="compile"){
    fail(r.object_hashes_before[t.module]===null&&eq(r.object_hashes_after[t.module],objectPin),"Compile did not create the actual target object");
    for(const other of modules)if(other!==t.module)fail(eq(r.object_hashes_before[other],r.object_hashes_after[other]),"Compile changed another object");
   }else fail(eq(r.object_hashes_before,r.object_hashes_after)&&eq(r.object_hashes_after[t.module],objectPin),"Replay/audit changed original object");
   const expectedDeps={};for(const dependency of t.imports){expectedDeps[dependency]=context.dependencies[dependency]?.object??seenAccepted.get(dependency);fail(!!expectedDeps[dependency],"Unavailable direct dependency");}
   fail(eq(r.direct_dependency_bindings,expectedDeps)&&eq(start.direct_dependency_bindings,expectedDeps),"Actual direct dependency mismatch");
   const bound={name,sha256:pin(file).sha256,status:"PASS"};stageList.push(bound);allReceipts.push(bound);
  }
  const compiled=axioms(texts["logs/"+number+"-compile.log"]),audited=axioms(texts["logs/"+number+"-audit.log"]);
  fail(eq(compiled,audited)&&eq(audited,accepted.observed_axioms)&&eq(Object.keys(audited).sort(),[...t.endpoints].sort()),"Expanded axiom audit mismatch");
  fail(eq(stageList,accepted.stage_receipts),"Module stage receipt digests");
  seenAccepted.set(t.module,objectPin);results.push({module:t.module,source:sourcePin,object:objectPin,endpoints:t.endpoints,observed_axioms:audited,stage_receipts:stageList});
 }
 fail(eq(allReceipts,attempt.receipts),"Original attempt receipt sequence mismatch");
 fail(overall.aggregate_wall_seconds<=1200&&attempt.aggregate_wall_seconds<=1200,"Aggregate wall budget exceeded");
 return {status:"INDEPENDENT_STANDALONE_PRIOR5_ACCEPTANCE_VERIFIED",source_commit:SOURCE,base:BASE,modules:results,strict_compilations:3,official_same_object_replays:3,explicit_imported_types:5,public_endpoints:5,native_processes:9,old_dependencies:186,final_old_source_object_bindings_unchanged:372,old_module_builds:0,old_module_replays:0,canonical_verifier_invoked:false,new_trace_files:0,new_ledger_entries:0,checker:context.toolchain.checker,checker_source_commit:context.checker_source_commit,aggregate_wall_seconds:overall.aggregate_wall_seconds};
})

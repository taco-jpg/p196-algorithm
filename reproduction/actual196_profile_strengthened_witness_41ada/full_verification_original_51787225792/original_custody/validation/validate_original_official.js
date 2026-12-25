function validateJointOriginalOfficial(input, sha256Text) {
  let checks=0;
  const need=(ok,label)=>{checks++;if(!ok)throw new Error(label);};
  const canon=v=>JSON.stringify(v&&typeof v==="object"?(Array.isArray(v)?v.map(x=>JSON.parse(canon(x))):Object.fromEntries(Object.keys(v).sort().map(k=>[k,JSON.parse(canon(v[k]))]))):v);
  const equal=(a,b,label)=>need(canon(a)===canon(b),label);
  const ROOT="/workspace/scratch/41adaf5a294f";
  const NATIVE=ROOT+"/anchored_successor_normalization/native/lean";
  const MOD="P196.FoldedDFAMonitor.AnchoredReachableOrder.ProfileStrengthenedWitness";
  const EP="Agent104.DFASafety.AnchoredReachableOrder.InactiveTail.ProfileWitness.StrengthenedWitness.concrete_strengthened_witness";
  const COMPILER="92c3d35b5bfaa5e0fea413a775d504cf46cd95e1345df61c2274f76779e7e023";
  const CHECKER="4265f596843b1f2e9cce8bcd0a3d2015f1f6dbe4ef578b40fc6489317e2eabf9";
  const SOURCE="470cfcae189c67c674eab2c7a2b1ce98e93c1d9ec64a1b96d440346f4338baca";
  const OBJECT="de56bd45618e070dd8b7eb8701bb2c460e870caab4b602e511eeb49f35c3a01e";
  const COMPILE="d44ff77e94628a1f81ee22352cbe04dbbd2f7aaedbc87dc7c29891af0336cc7b";
  const PLAN="f8e3dc320d128e949a86161fe545491216714881e360ae188a2261264585e502";
  const WRAPPER="60e6e7262d7503842c32a3f7ece48b0c00864f915806c7a94a75cf7e5e8cebbf";
  const HELPER="6060ede25bca29038521a3c6756fde10aaae89b5d9232bb217670ac51d047b1c";
  const HEAD="f3f66717aae37141cee925df8de89749df0bca59";
  const RUN=51787225792, JOB=160100051574;
  const body=role=>JSON.parse(input.files[role].utf8);
  need(Object.keys(input.files).length===17,"17 original byte bodies");
  need(input.records.length===20,"20 ordered producer roles");
  equal(input.records.filter(x=>x.status==="ABSENT_FROM_THIS_EXECUTION").map(x=>x.role),
    ["coordinator_failure","restoration_failure","native_runtime_failed"],"three recorded absences only");
  for(const [role,f] of Object.entries(input.files)){
    const h=sha256Text(f.utf8);
    equal(h,{sha256:f.sha256,bytes:f.bytes},"raw SHA and bytes "+role);
    equal(input.pins[role].sha256,f.sha256,"published SHA "+role);
    equal(input.pins[role].bytes,f.bytes,"published size "+role);
    equal(input.pins[role].path,f.path,"published source path "+role);
    need(/^[0-9a-f]{40}$/.test(input.pins[role].git_blob),"raw Git ID "+role);
  }
  const plan=JSON.parse(input.plan_raw), compile=JSON.parse(input.compile_raw), req=JSON.parse(input.requirements_raw);
  need(sha256Text(input.plan_raw).sha256===PLAN,"strict plan original SHA");
  need(sha256Text(input.compile_raw).sha256===COMPILE,"original compile receipt SHA");
  need(sha256Text(input.requirements_raw).sha256==="f7a6358f274230459316047c13b9ba29bde23dae5547605f48ba7430c131b334","restoration requirements SHA");
  const receipt=body("official_receipt"), invocation=body("official_invocation"), report=body("official_execution_report");
  const freeze=body("metadata_freezer_receipt"), started=body("official_invocation_started"), completed=body("coordinator_completion");
  const restored=body("restored_inputs"), ready=body("native_runtime_ready"), layout=body("runtime_layout_receipt");
  equal(plan.modules.length,1,"one target");
  const target=plan.modules[0];
  equal(target.module,MOD,"target module");equal(target.endpoints,["concrete_strengthened_witness"],"one endpoint");
  equal(target.source_sha256,SOURCE,"target source");equal(target.object_sha256,OBJECT,"target same object");
  equal(target.object_bytes,203512,"target object bytes");equal(target.compile_receipt_sha256,COMPILE,"compile source binding");
  equal([plan.module_count,plan.endpoint_count,plan.accepted_import_module_count],[1,1,82],"plan scope");
  equal(Object.keys(plan.files).length,1537,"relative protected plan files");
  equal(Object.keys(plan.accepted_module_pins).length,82,"accepted import pairs");
  const closure=plan.closures.ProfileStrengthenedWitness;
  equal(Object.keys(closure).length,83,"complete closure");
  equal(closure[MOD],{source:SOURCE,object:OBJECT},"closure target pair");
  for(const [m,pair] of Object.entries(plan.accepted_module_pins))equal(closure[m],pair,"unchanged accepted pair "+m);
  equal([plan.source_recompile,plan.accepted_imports_compiled,plan.accepted_imports_replayed],[false,0,0],"no old proof work in plan");
  equal([plan.per_step_seconds,plan.address_space_limit_bytes],[1200,8589934592],"original official limits");
  equal([plan.compiler_sha256,plan.checker_sha256],[COMPILER,CHECKER],"runtime identities");
  equal([plan.concrete_dimacs_map_claimed,plan.full_native_cnf_equivalence_claimed,plan.chosen_witness_only],[false,false,true],"exact theorem scope");
  equal(plan.original_cutoff_unknown_attempt_preserved,true,"original cutoff UNKNOWN history");
  equal(receipt.schema,"p196-new-transport-first-official-replay-v1","official receipt schema");
  equal(receipt.status,"PASS","official receipt PASS");equal(receipt.module,MOD,"official target");
  equal(receipt.endpoints,[EP],"ordered official endpoint");
  equal(receipt.before,closure,"official before full closure");equal(receipt.after,closure,"official after full closure");
  equal([receipt.checker_sha256,receipt.compiler_sha256],[CHECKER,COMPILER],"actual tools");
  equal([receipt.source_recompile,receipt.address_space_limit_bytes,receipt.timeout_per_step],[false,8589934592,1200],"actual limits and same object");
  equal(receipt.environment.LEAN_PATH,NATIVE,"actual Lean path");equal(receipt.environment.LEAN_NUM_THREADS,"1","actual one thread");
  equal(receipt.steps.length,2,"two actual official stages");
  const auditPath=ROOT+"/profile_strengthened_witness/first_compile/official_gate/transport_kernel_verification/ProfileStrengthenedWitness/attempt_0001/AxiomAudit.lean";
  const expectedCommands=[
    [ROOT+"/anchored_successor_normalization/toolchain/p196-checker-4265/bin/lean4checker","--verbose",MOD],
    [ROOT+"/anchored_successor_normalization/toolchain/lean-4.19.0-linux/bin/lean","-j1","-s65536","-DwarningAsError=true",auditPath]
  ];
  const stages=["official_kernel_replay","imported_axiom_audit"];
  const logs=["official_kernel_log","imported_axiom_audit_log"];
  for(let n=0;n<2;n++){
    equal(receipt.steps[n].stage,stages[n],"stage order "+n);
    equal(receipt.steps[n].command,expectedCommands[n],"exact actual command "+n);
    equal(receipt.steps[n].returncode,0,"actual return code "+n);
    need(typeof receipt.steps[n].seconds==="number"&&receipt.steps[n].seconds>=0&&receipt.steps[n].seconds<=1200,"actual bounded time "+n);
    equal(receipt.steps[n].log_sha256,input.files[logs[n]].sha256,"actual raw log binding "+n);
  }
  equal(input.files.official_kernel_log.utf8,"replaying "+MOD+"\n","original kernel log");
  equal(input.files.imported_axiom_audit_log.utf8,"'"+EP+"' depends on axioms: [propext,\n Classical.choice,\n Quot.sound]\n","original ordered axiom output");
  equal(invocation.status,"PASS","actual invocation PASS");equal(invocation.module,MOD,"invocation target");
  equal([invocation.plan_sha256,invocation.wrapper_sha256,invocation.helper_sha256],[PLAN,WRAPPER,HELPER],"invocation exact inputs");
  equal(invocation.expected_closure,closure,"invocation complete closure");
  const expectedProtected={};
  for(const [path,row] of Object.entries(plan.files)){
    need(!path.startsWith("/")&&!path.split("/").includes(".."),"relative protected path "+path);
    expectedProtected[path]=row.sha256;
  }
  for(const [m,pair] of Object.entries(plan.accepted_module_pins)){
    const stem=NATIVE+"/"+m.replace(/\./g,"/");
    for(const [ext,key] of [[".lean","source"],[".olean","object"]]){
      const path=stem+ext;
      need(!(path in expectedProtected),"distinct absolute import key "+path);
      expectedProtected[path]=pair[key];
    }
  }
  equal(Object.keys(expectedProtected).length,1701,"1537 relative plus 164 absolute keys");
  equal(Object.keys(invocation.protected_before).length,1701,"actual before key count");
  equal(Object.keys(invocation.protected_after).length,1701,"actual after key count");
  for(const [path,hash] of Object.entries(expectedProtected)){
    equal(invocation.protected_before[path],hash,"actual protected before "+path);
    equal(invocation.protected_after[path],hash,"actual protected after "+path);
  }
  equal(invocation.ordered_axiom_audit,{[EP]:["propext","Classical.choice","Quot.sound"]},"exact imported audit map");
  equal([invocation.source_recompile,invocation.accepted_import_replays,invocation.official_replays,invocation.fresh_endpoint_audits],[false,0,1,1],"actual proof call scope");
  equal(invocation.official_receipt_sha256,input.files.official_receipt.sha256,"invocation receipt raw binding");
  equal(compile.status,"COMPILER_SUCCESS","original compile only");equal(compile.module,MOD,"original compile module");
  equal([compile.source_sha256,compile.object_sha256,compile.object_bytes],[SOURCE,OBJECT,203512],"original compiled pair");
  equal(Object.keys(compile.protected_inputs_before).length,1254,"original compile before 1254");
  equal(Object.keys(compile.protected_inputs_after).length,1254,"original compile after 1254");
  equal(compile.protected_inputs_before,compile.protected_inputs_after,"original compile maps unchanged");
  for(const [path,hash] of Object.entries(compile.protected_inputs_before)){
    need(path.startsWith(ROOT+"/"),"original compile path rooted "+path);
    const rel=path.slice(ROOT.length+1);
    need(rel in plan.files,"every original compile path retained "+rel);
    equal(plan.files[rel].sha256,hash,"original compile expectation unchanged "+rel);
  }
  equal(restored.status,"EXACT_1556_SOURCE_BOUND_INPUTS_RESTORED","actual restored scope");
  equal([req.destinations.length,Object.keys(restored.restored_files).length],[1556,1556],"1556 restoration keys");
  const requirementsByPath={};
  for(const row of req.destinations){need(!(row.path in requirementsByPath),"unique restoration path "+row.path);requirementsByPath[row.path]=row.sha256;equal(restored.restored_files[row.path],row.sha256,"actual restoration bytes "+row.path);}
  for(const [path,row] of Object.entries(plan.files))equal(requirementsByPath[ROOT+"/"+path],row.sha256,"strict plan in restoration "+path);
  equal([restored.original_protected_paths,restored.actual_compile_protected_paths,restored.source_object_import_pairs],[1253,1254,82],"restored imported scope");
  equal([restored.original_bytes_reconstructed_or_recompiled,restored.compiled_target_restored_without_recompile,restored.p196_compilations,restored.p196_replays],[false,true,0,0],"byte-only restoration");
  equal([ready.status,ready.lean_sha256,ready.checker_sha256,ready.p196_compilations,ready.p196_replays],["READY_PINNED_TOOLS_ONLY",COMPILER,CHECKER,0,0],"exact isolated runtime");
  need(ready.lean.startsWith(ROOT+"/profile_strengthened_witness/first_compile/hosted_official_runtime/"),"disjoint official runtime");
  equal(layout.original_ready_sha256,input.files.native_runtime_ready.sha256,"runtime layout READY original hash");
  equal([layout.compiler_sha256,layout.checker_sha256,layout.p196_compilations,layout.p196_replays],[COMPILER,CHECKER,0,0],"canonical runtime link scope");
  equal([freeze.plan_sha256,freeze.wrapper_sha256,freeze.helper_sha256],[PLAN,WRAPPER,HELPER],"actual metadata freeze");
  equal([freeze.modules,freeze.endpoints,freeze.accepted_imports,freeze.closure_modules,freeze.protected_files],[1,1,82,83,1537],"actual freeze scope");
  equal([freeze.compiler_calls,freeze.checker_calls,freeze.controls_executed,freeze.old_proof_replays],[0,0,0,0],"metadata freezer no proof calls");
  equal([started.source_commit,started.run_id,started.object_sha256,started.compile_receipt_sha256],[HEAD,RUN,OBJECT,COMPILE],"actual wrapper start provenance");
  equal([report.source_commit,report.run_id,report.run_attempt],[HEAD,RUN,1],"actual hosted provenance");
  equal(report.status,"FULL_KERNEL_PASS_ONE_MODULE_ONE_ENDPOINT","actual hosted proof result");
  equal([report.module_count,report.endpoint_count,report.accepted_dependencies,report.target_closure],[1,1,82,83],"actual hosted scope");
  equal(report.complete_closure,closure,"actual report complete closure");
  equal([report.original_protected_paths,report.original_compile_protection_entries,report.official_plan_files,report.actual_official_protection_entries],[1253,1254,1537,1701],"actual report protection sizes");
  equal([report.source_sha256,report.object_sha256,report.object_bytes,report.original_compile_receipt_sha256],[SOURCE,OBJECT,203512,COMPILE],"hosted same original object");
  equal([report.official_plan_sha256,report.wrapper_sha256,report.helper_sha256],[PLAN,WRAPPER,HELPER],"hosted frozen source");
  equal([report.official_receipt_sha256,report.invocation_sha256],[input.files.official_receipt.sha256,input.files.official_invocation.sha256],"hosted raw receipts");
  equal(report.fresh_ordered_audits,invocation.ordered_axiom_audit,"hosted audit map");
  equal([report.all_restored_bytes_unchanged,report.same_object_replays,report.source_recompiles,report.old_import_compiles,report.old_proof_replays],[true,1,0,0,0],"actual only new same-object stages");
  equal(report.P196,"UNRESOLVED","no global problem claim");
  equal(completed.status,report.status,"coordinator completed actual status");
  equal([completed.official_execution_report_sha256,completed.official_receipt_sha256,completed.invocation_sha256],[input.files.official_execution_report.sha256,input.files.official_receipt.sha256,input.files.official_invocation.sha256],"completion raw bindings");
  equal([input.run.id,input.run.head_sha,input.run.run_attempt,input.run.status,input.run.conclusion],[RUN,HEAD,1,"completed","success"],"original provider run");
  equal(input.jobs.jobs.length,1,"one original job");
  const job=input.jobs.jobs[0];equal([job.id,job.run_id,job.status,job.conclusion],[JOB,RUN,"completed","success"],"original provider job");
  for(const step of job.steps)equal([step.status,step.conclusion],["completed","success"],"provider step "+step.name);
  equal(input.artifacts.total_count,1,"one successful original artifact");
  const art=input.artifacts.artifacts[0];
  equal([art.id,art.size_in_bytes,art.digest,art.expired],[17849616904,12547862,"sha256:4dc8c00202b2e14e395678de298f8a8068cdef4d2e0033151eee75cd349c9736",false],"original untouched artifact metadata");
  equal([art.workflow_run.id,art.workflow_run.head_sha],[RUN,HEAD],"artifact provenance");
  return {schema:"p196-joint-original-official-metadata-validation-v1",status:"PASS_ORIGINAL_OFFICIAL_BYTES_QUERY_SOURCE_PENDING",checks,run_id:RUN,job_id:JOB,source_commit:HEAD,module:MOD,module_count:1,endpoint_count:1,accepted_imports:82,complete_closure:83,original_compile_protected_paths:1254,strict_plan_relative_paths:1537,official_protected_keys:1701,raw_original_bodies:17,producer_roles:20,original_stdout_fetches:1,original_stdout_decodes:1,archive_downloads:0,archive_scans:0,new_proof_calls:0,original_same_object_replays:1,original_imported_audits:1,original_axiom_query:{path:auditPath,raw_bytes_retained:false,sha256:null,status:"MISSING_ORIGINAL_BODY_DO_NOT_RECONSTRUCT"},global_P196:"UNRESOLVED"};
}
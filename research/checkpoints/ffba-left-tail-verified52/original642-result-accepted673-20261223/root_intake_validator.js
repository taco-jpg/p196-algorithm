function verify(input,H) {
 const checks=[];
 const check=(name,ok,detail)=>{checks.push({name,pass:!!ok,...(detail===undefined?{}:{detail})});if(!ok)throw Error(name);};
 const equal=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
 const sorted=a=>[...a].sort();
 const C=input.candidate,R=input.run,J=input.job,P=input.plan,O=input.result;
 check("Original terminal run identity",R.id===52079273754&&R.head_sha===C&&R.run_attempt===1&&R.event==="push"&&R.status==="completed"&&R.conclusion==="failure");
 check("Original branch and workflow",R.head_branch==="ci/ffba-late-repeated-repair642-20261223"&&R.path===".github/workflows/ffba-late-repeated-native642.yml"&&R.workflow_id===470059833);
 check("Original job terminal and same run",J.id===161031899411&&J.run_id===R.id&&J.status==="completed"&&J.conclusion==="failure");
 for(const name of ["Checkout the exact triggering commit","Verify exact inputs, Python ASTs and unchanged real resource guards","Copy the exact337 saved pairs and existing runtime ZIP from original641","Restore the already-copied runtime ZIP without another download or tool execution","Preserve originals, partial evidence, copied bytes and exact controls"])check("Job step: "+name,J.steps.some(s=>s.name===name&&s.conclusion==="success"));
 check("Original console one acquisition closed",input.console_acquisitions===1&&input.console_closed===true&&input.console_full_readback===true);
 check("Full original console identity",H.sha256(input.console)===input.console_identity.sha256&&H.git(input.console)===input.console_identity.git_blob&&H.utf8(input.console).length===86910);
 check("Core671 full authority",input.core.accepted_count===671&&input.core.pairs.length===671&&H.sha256(input.core_text)==="75ba73e9e153f2c86188a939b0164176ab3f7bf11fea79c248dacfa1e22354de");
 check("Fixed current plan",H.sha256(input.plan_text)==="1e307246c13f46058c023c8fcc22f6e2b0a786e6c91d747f829049f32f931076"&&P.targets.length===22);
 check("Real preflight",input.preflight.status==="PASS_STATIC_INPUTS_AST_AND_REAL_RESOURCES"&&input.preflight.compiler_calls===0&&input.preflight.checker_calls===0);
 check("Copy337 only",input.provider.status==="PASS_BYTE_COPY_ORIGINAL641_SELECTED337_AND_RUNTIME_ONLY"&&input.provider.copied_pairs===337&&input.provider.copied_source_files===337&&input.provider.copied_object_files===337&&input.provider.copied_runtime_archives===1);
 for(const k of ["accepted_replays","compiler_calls","checker_calls","original_log_reads","old_intake_calls","runtime_builds"])check("Provider no extra execution: "+k,input.provider[k]===0);
 check("Exact provider archive",input.provider.artifact_id===17961227578&&input.provider.artifact_run_id===52072994172&&input.provider.actual_zip_sha256==="abfd57b79a2ee1edeee0964c3543dd78cab4c7981e84049816ddd5ba8fd5492c"&&input.provider.download_attempts===1);
 check("Provider complete exact selection",input.provider.selected_bytes===821532118&&input.provider.selected_pair_bytes===261115540&&input.provider.opened_archive_member_bodies===675&&input.provider.core671_sha256===O.core_sha256);
 check("Runtime reuse",input.runtime.status==="PASS_EXISTING_RUNTIME_RESTORED_WITHOUT_TOOL_EXECUTION"&&input.runtime.download_attempts===0&&input.runtime.accepted_replays===0&&input.runtime.runtime_builds===0);
 check("Runtime exact compiler and checker",input.runtime.lean.sha256==="92c3d35b5bfaa5e0fea413a775d504cf46cd95e1345df61c2274f76779e7e023"&&input.runtime.checker.sha256==="4265f596843b1f2e9cce8bcd0a3d2015f1f6dbe4ef578b40fc6489317e2eabf9");
 check("Incomplete batch explicitly retained",O.status==="FAILED_OR_INCOMPLETE_BATCH_PREFIX_EVIDENCE_RETAINED"&&O.builder_call_attempts===3&&O.completed_targets.length===2&&O.active_target.position===3&&O.root_intake_pending===true&&O.automatic_catalog_append===false);
 check("Unchanged original inputs",O.all337_and22_sources_tools_and_verified_prefix_unchanged===true&&O.all337_provider_pairs_runtime_zip_and_receipts_unchanged===true&&equal(O.tools_before,O.tools_after));
 check("Exact original binding",O.core_sha256===H.sha256(input.core_text)&&O.plan_sha256===H.sha256(input.plan_text)&&O.closure_sha256==="c52b56d4440bb9264cad1569e40f63f60fe19bf8baf6c62767a1feb7f48ae37b"&&O.accepted_catalog_unchanged===671&&O.selected_accepted_pairs===337);
 check("Exactly three new builder invocations",equal(O.builder_targets,P.targets.slice(0,3).map(t=>t.module)));
 const newJob={GITHUB_REF_NAME:R.head_branch,GITHUB_RUN_ATTEMPT:"1",GITHUB_RUN_ID:String(R.id),GITHUB_SHA:C};
 const available=new Set(input.core.pairs.map(p=>p.module));
 const accepted=[],all=[...O.completed_targets,O.active_target];
 for(let i=0;i<all.length;i++){
  const t=all[i],p=P.targets[i],rec=t.original_builder_result,prefix="target"+(i+1)+": ";
  const s=input.sources[p.source_file],id=H.id(s);
  check(prefix+"literal planned source",id.sha256===p.source_sha256&&id.bytes===p.source_bytes&&id.git_blob===p.source_git_blob&&t.source_sha256===p.source_sha256&&rec.source_sha256===p.source_sha256);
  check(prefix+"position and module",t.position===i+1&&t.module===p.module&&rec.module===p.module);
  check(prefix+"original same job",equal(t.new_job,newJob)&&t.accepted_catalog_unchanged===671&&t.selected_accepted_pairs===337&&t.automatic_retry===false);
  check(prefix+"complete expected audit authority",equal(t.expected_audits,p.expected_audits));
  check(prefix+"compiler identity",rec.lean_sha256===input.runtime.lean.sha256&&rec.checker_sha256===input.runtime.checker.sha256);
  check(prefix+"source unchanged",rec.source_unchanged===true);
  check(prefix+"real memory guard",t.memory_available_before_build>=8858370048);
  check(prefix+"exact native receipt",input.receipts[i].module===p.module&&H.sha256(input.receipts[i].text)===t.original_builder_receipt.sha256);
  // Structural equality below deliberately ignores JSON object key order.
  const canonical=x=>x&&typeof x==="object"?(Array.isArray(x)?x.map(canonical):Object.fromEntries(Object.keys(x).sort().map(k=>[k,canonical(x[k])]))):x;
  check(prefix+"complete reconstructed receipt matches parsed record",equal(canonical(JSON.parse(input.receipts[i].text)),canonical(rec)));
  check(prefix+"three receipts byte exact",H.sha256(input.receipts[i].text)===t.original_builder_receipt.sha256);
  const sourcePath="/home/runner/work/_temp/p196_native642_late_repeated_remaining/lean/"+p.module.replaceAll(".","/")+".lean";
  check(prefix+"same source and output path",rec.source===sourcePath&&equal(rec.steps[0].command,[input.runtime.lean.path,"-j1","-o",sourcePath.replace(/\.lean$/,".olean"),sourcePath]));
  check(prefix+"public source policy",!/^\s*(?:private\s+)?axiom\b/m.test(s)&&! /\b(sorry|admit|native_decide|unsafe)\b/.test(s.replace(/\/\-[\s\S]*?\-\//g,"").replace(/--[^\n]*/g,"")));
  check(prefix+"prior object records",t.new_predecessor_objects.length===i&&t.new_predecessor_objects.every((r,j)=>r.module===all[j].module&&r.object_sha256===all[j].object_sha256&&r.object_bytes===all[j].object_bytes));
  if(i<2){
   check(prefix+"accepted source prerequisites",p.direct_imports.every(m=>!m.startsWith("P196.")||available.has(m)));
   check(prefix+"strict compile and checker success",rec.passed===true&&rec.axiom_audit_passed===true&&rec.steps.length===2&&rec.steps[0].name==="compile"&&rec.steps[0].exit_code===0&&rec.steps[1].name==="official_kernel_replay"&&rec.steps[1].exit_code===0);
   check(prefix+"same module official checker",equal(rec.steps[1].command,[input.runtime.checker.path,p.module]));
   check(prefix+"exact object digest",/^[0-9a-f]{64}$/.test(t.object_sha256)&&t.object_sha256===rec.olean_sha256&&t.object_bytes>0&&t.object_path===sourcePath.replace(/\.lean$/,".olean"));
   check(prefix+"strict expected audit set",equal(sorted(Object.keys(rec.axioms)),sorted(p.expected_audits))&&equal(sorted(Object.keys(t.axioms)),sorted(p.expected_audits)));
   check(prefix+"allowed axioms only",Object.values(rec.axioms).every(a=>Array.isArray(a)&&a.every(x=>["propext","Classical.choice","Quot.sound"].includes(x))));
   check(prefix+"record and printed audit data",equal(canonical(rec.axioms),canonical(t.axioms)));
   const printed=input.printed.find(x=>x.module===p.module&&x.passed===true&&x.receipt);
   check(prefix+"separate original printed success",printed&&printed.receipt===t.original_builder_receipt.path&&equal(canonical(printed.axioms),canonical(rec.axioms)));
   for(const step of rec.steps){const printedStep=input.printed.find(x=>x.module===p.module&&x.name===step.name);check(prefix+"separate printed "+step.name,printedStep&&equal(canonical(Object.fromEntries(Object.entries(printedStep).filter(([k])=>k!=="module"))),canonical(step)));}
   check(prefix+"original input guards remain",t.accepted_inputs_sources_tools_predecessors_unchanged===true);
   available.add(p.module);
   accepted.push({ordinal:672+i,module:p.module,source_sha256:p.source_sha256,object_sha256:t.object_sha256,source_bytes:p.source_bytes,object_bytes:t.object_bytes,imports:p.direct_imports,source_git_blob:p.source_git_blob,bodies:p.theorem_body_count,audits:p.expected_audits.length,receipt:input.receipts[i].identity});
  }else{
   check(prefix+"failure not accepted",rec.passed===false&&rec.steps.length===1&&rec.steps[0].exit_code===1&&!rec.olean_sha256&&!t.object_sha256);
   check(prefix+"entire original compiler log",H.sha256(input.failure_log)===rec.steps[0].log_sha256&&H.utf8(input.failure_log).length===2377);
   check(prefix+"failure diagnostics explicit",input.failure_log.includes(":253:23: error: ambiguous, possible interpretations")&&input.failure_log.includes("NeutralRunInverse.aligned : List Nat → Nat → Nat → List Nat")&&input.failure_log.includes("N152CarrySeparation.aligned : N152CarrySeparation.Frame → Prop"));
  }
 }
 check("Two new accepted tuples",accepted.length===2&&accepted.reduce((n,t)=>n+t.bodies,0)===33&&accepted.reduce((n,t)=>n+t.audits,0)===13);
 check("Nineteen unattempted targets",P.targets.slice(3).length===19&&!O.builder_targets.some(m=>P.targets.slice(3).some(t=>t.module===m)));
 check("One exact retained artifact",input.artifacts.length===1&&input.artifacts[0].id===17963728668&&input.artifacts[0].size_in_bytes===1117023216&&input.artifacts[0].digest==="sha256:de4b2ae3db1a25ef26e25df61f173647525710cf2c7f0aa1d88e40abc4a519a1"&&input.artifacts[0].expired===false&&input.artifacts[0].workflow_run.head_sha===C);
 check("No Root binary acquisition",input.root_payload_acquisitions===0);
 return {schema:"p196-native642-root-original-intake/v1",status:"PASS_TWO_ORIGINALS_FAILED_THIRD_RETAINED",checks,accepted,new_accepted_count:673,prior_accepted_count:671,failed_position:3,unattempted:19,full_batch_success:false,original_console_acquisitions:1,original_console_status:"PERMANENTLY_CLOSED",root_payload_acquisitions:0,source_of_evidence:"One original full console and exact hashed original builder receipts; retained artifact metadata. No binary or old console acquisition."};
}
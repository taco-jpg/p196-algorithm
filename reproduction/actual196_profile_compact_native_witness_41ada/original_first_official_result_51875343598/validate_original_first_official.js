function validateNativeWitnessActualOfficial(x,H,C) {
 const checks=[];const eq=(a,b)=>JSON.stringify(C(a))===JSON.stringify(C(b));
 const need=(v,label)=>{checks.push({label,pass:!!v});if(!v)throw Error(label);};
 const ROOT="/workspace/scratch/41adaf5a294f", D=ROOT+"/profile_compact_native_witness/compile_repair_0001";
 const fs=x.files,P=x.hosted,EP=x.expected,req=x.requirements,inventory=x.inventory;
 const j=r=>{need(fs[r]&&typeof fs[r].utf8==="string","actual raw role "+r);return JSON.parse(fs[r].utf8);};
 const rec=j("official_stage_receipt"),iv=j("official_invocation"),rp=j("official_execution_report");
 const freeze=j("actual_freeze_receipt"),ctx=j("coordinator_context"),restored=j("restored_inputs"),ready=j("new_runtime_ready"),done=j("coordinator_completion");
 const plan=j("actual_official_plan"),started=j("official_started"),is=j("official_invocation_started");
 const module=P.module,endpoint=P.endpoints[0],closure=EP.closures.ProfileCompactNativeWitness;
 const source="223bea5ceedf38bc326ce13009779ca0d6de2452",run=51875343598,job=160381874937;
 need(x.run.id===run&&x.run.head_sha===source&&x.run.run_attempt===1&&x.run.status==="completed"&&x.run.conclusion==="success","terminal source/run identity");
 need(x.run.head_branch===P.branch&&x.run.path===P.workflow_path&&x.run.event==="push","exact workflow branch and event");
 need(x.jobs.length===1&&x.jobs[0].id===job&&x.jobs[0].run_id===run&&x.jobs[0].status==="completed"&&x.jobs[0].conclusion==="success","sole original terminal job");
 need(x.artifact.workflow_run.id===run&&x.artifact.workflow_run.head_sha===source&&!x.artifact.expired&&x.artifact.id===17884550618,"unread source-bound artifact metadata");
 need(x.log_acquisitions===1&&x.decode_invocations===1&&x.custody_exact===true,"single original acquisition and decode, immutable custody");
 need(x.decoder_status==="PASS_EXACT_RAW_DIAGNOSTIC_BYTES_ONLY","exact decoded original raw bytes");
 need(!fs.coordinator_failure&&!fs.restoration_failure&&!fs.new_runtime_failed,"no emitted failure records");
 need(Object.keys(fs).length===22,"all 22 success diagnostic roles");
 for(const [role,f] of Object.entries(fs)){need(typeof f.utf8==="string"&&H(f.utf8)===f.sha256&&unescape(encodeURIComponent(f.utf8)).length===f.bytes,"raw body identity "+role);}
 need(H(fs.actual_official_plan.utf8)===P.official_plan_sha256&&eq(plan,EP),"actual runtime plan equals independently reviewed expected plan");
 need(ctx.status==="EXACT_REVIEWED_FIRST_HOSTED_CONTEXT"&&ctx.source_commit.sha===source&&eq(ctx.source_commit.parents.map(v=>v.sha),["c1356bc6a0fe5d189c1a0f9ba9c1503bc22ce282"]),"actual activation has sole reviewed parent");
 need(ctx.original_run.id===run&&ctx.original_run.run_attempt===1&&ctx.original_run.head_sha===source,"coordinator original run");
 need(eq(ctx.dispatch,x.dispatch)&&ctx.independent_review_sha256==="f268470e1c78f4be46a3c85da34299f531c7a403e5c4d6932f4e35de20dcd533","coordinator binds independent execution review and dispatch");
 need(ctx.compiler_helper_invocations===0&&ctx.official_replays===0,"preflight had no subject execution");
 need(ctx.source_run_listing.total_count<100,"complete bounded workflow listing");
 const matches=ctx.source_run_listing.workflow_runs.filter(v=>v.head_sha===source&&v.path===P.workflow_path);
 need(matches.length===1&&matches[0].id===run,"sole original workflow attempt");
 need(started.source_commit===source&&started.run_id===run&&started.hosted_plan_sha256===x.hosted_sha256&&started.target_source_compilations===0&&started.old_proof_replays===0&&started.official_wrapper_invocations===0,"restoration started identity and zero prior calls");
 need(is.source_commit===source&&is.run_id===run&&is.hosted_plan_sha256===x.hosted_sha256&&is.official_plan_sha256===P.official_plan_sha256&&is.wrapper_sha256===P.wrapper_sha256&&is.object_sha256===P.object_sha256&&is.compile_receipt_sha256===P.compile_receipt_sha256,"first actual official invocation binds same compiled object");
 for(const k of ["source_recompiles","old_import_compiles","old_proof_replays"])need(is[k]===0,"official-start zero "+k);
 need(H(fs.original_runtime_ready.utf8)===P.original_runtime_ready.sha256&&fs.original_runtime_ready.bytes===P.original_runtime_ready.bytes,"original runtime receipt preserved byte for byte");
 need(ready.status==="READY_PINNED_TOOLS_ONLY"&&ready.lean_sha256===P.runtime.compiler_sha256&&ready.checker_sha256===P.runtime.checker_sha256&&ready.bundle_sha256===P.runtime.bundle_sha256&&ready.manifest_sha256===P.runtime.manifest_sha256,"fresh runtime exact accepted tools");
 need(ready.p196_compilations===0&&ready.p196_replays===0&&ready.records_verified===5145,"runtime restored without subject proofs");
 need(restored.status==="EXACT_3633_SOURCE_BOUND_INPUTS_RESTORED"&&restored.requirements_sha256===P.requirements_sha256&&restored.source_object_import_pairs===90,"full source-bound restoration receipt");
 const restoredExpected=Object.fromEntries(req.destinations.map(v=>[v.path,v.sha256]));
 need(req.destinations.length===3633&&Object.keys(restoredExpected).length===3633&&eq(restored.restored_files,restoredExpected),"every restored path matches source-bound requirements");
 need(restored.original_bytes_reconstructed_or_recompiled===false&&restored.compiled_target_restored_without_recompile===true&&restored.p196_compilations===0&&restored.p196_replays===0,"no reconstructed or recompiled accepted bytes");
 need(restored.original_protected_paths===2849&&restored.actual_compile_protected_paths===2850,"original strict protection counts retained");
 need(freeze.status==="SOURCE_BOUND_PLAN_PREPARED_NOT_A_PROOF","genuine metadata-only freeze receipt");
 for(const [k,v] of Object.entries({plan_sha256:P.official_plan_sha256,wrapper_sha256:P.wrapper_sha256,template_sha256:P.template_sha256,freezer_sha256:P.freezer_sha256,helper_sha256:P.helper_sha256,source_sha256:P.source_sha256,object_sha256:P.object_sha256,compile_receipt_sha256:P.compile_receipt_sha256,modules:1,endpoints:1,accepted_imports:90,closure_modules:91,protected_files:3546,compiler_calls:0,checker_calls:0,controls_executed:0,old_proof_replays:0}))need(freeze[k]===v,"actual freeze "+k);
 need(inventory.modules.length===90&&Object.keys(closure).length===91,"complete 90-import and 91-module closure");
 for(const m of inventory.modules)need(eq(closure[m.module],{source:m.source_sha256,object:m.object_sha256}),"accepted source/object pair "+m.module);
 need(eq(closure[module],{source:P.source_sha256,object:P.object_sha256})&&eq(closure,x.strict_report.complete_closure),"official closure is exactly accepted compiled closure");
 need(rec.schema==="p196-new-transport-first-official-replay-v1"&&rec.status==="PASS"&&rec.module===module&&eq(rec.endpoints,P.endpoints),"actual official receipt and exact endpoint");
 need(eq(rec.before,closure)&&eq(rec.after,closure)&&eq(iv.expected_closure,closure)&&eq(rp.complete_closure,closure),"same complete closure before/after replay and audit");
 need(rec.compiler_sha256===P.runtime.compiler_sha256&&rec.checker_sha256===P.runtime.checker_sha256&&rec.source_recompile===false&&rec.address_space_limit_bytes===8589934592&&rec.timeout_per_step===1200,"official tools and fixed resource limits");
 need(rec.environment.LEAN_PATH===ROOT+"/anchored_successor_normalization/native/lean"&&rec.environment.LEAN_NUM_THREADS==="1","official isolated Lean environment");
 need(rec.steps.length===2&&eq(rec.steps.map(v=>v.stage),["official_kernel_replay","imported_axiom_audit"]),"one replay followed by one fresh imported audit");
 const checker=ROOT+"/anchored_successor_normalization/toolchain/p196-checker-4265/bin/lean4checker";
 const compiler=ROOT+"/anchored_successor_normalization/toolchain/lean-4.19.0-linux/bin/lean";
 const audit=D+"/official_gate/transport_kernel_verification/ProfileCompactNativeWitness/attempt_0001/AxiomAudit.lean";
 need(eq(rec.steps[0].command,[checker,"--verbose",module]),"exact same-object replay command");
 need(eq(rec.steps[1].command,[compiler,"-j1","-s65536","-DwarningAsError=true",audit]),"exact imported endpoint-audit command");
 for(let i=0;i<2;i++){const s=rec.steps[i],role=i===0?"official_kernel_log":"imported_axiom_log";need(s.returncode===0&&typeof s.seconds==="number"&&s.seconds>=0&&s.seconds<=1200&&s.log_sha256===fs[role].sha256,"actual successful step and raw log "+i);}
 need(fs.official_kernel_log.utf8==="replaying "+module+"\n","single target replay log");
 need(fs.imported_axiom_source.utf8==="import "+module+"\n#print axioms "+endpoint+"\n","exact fresh imported audit query");
 need(fs.imported_axiom_log.utf8==="'"+endpoint+"' depends on axioms: [propext,\n Classical.choice,\n Quot.sound]\n","exact audited allowed axioms without sorryAx");
 need(eq(iv.ordered_axiom_audit,{[endpoint]:["propext","Classical.choice","Quot.sound"]})&&eq(rp.fresh_ordered_audits,iv.ordered_axiom_audit),"ordered axiom result linked to same endpoint");
 for(const [k,v] of Object.entries({status:"PASS",module,plan_sha256:P.official_plan_sha256,wrapper_sha256:P.wrapper_sha256,helper_sha256:P.helper_sha256,source_recompile:false,accepted_import_replays:0,official_replays:1,fresh_endpoint_audits:1}))need(iv[k]===v,"actual invocation "+k);
 need(eq(iv.protected_before,iv.protected_after)&&Object.keys(iv.protected_before).length===3726,"3726 raw protection keys unchanged");
 const normalized={};let aliases=0;
 for(const [path,sha] of Object.entries(iv.protected_before)){
  const k=path.startsWith(ROOT+"/")?path.slice(ROOT.length+1):path;
  if(k!==path)aliases++;
  need(normalized[k]===undefined||normalized[k]===sha,"consistent protection alias "+k);normalized[k]=sha;
 }
 const expectedFiles=Object.fromEntries(Object.entries(EP.files).map(([path,v])=>[path,v.sha256]));
 need(aliases===180&&Object.keys(normalized).length===3546&&eq(normalized,expectedFiles),"exact normalized frozen file protection union");
 for(const m of inventory.modules){need(iv.protected_before[ROOT+"/"+m.source]===m.source_sha256&&iv.protected_before[ROOT+"/"+m.object]===m.object_sha256,"accepted import absolute aliases "+m.module);}
 const receiptRelative=fs.official_stage_receipt.path.slice(ROOT.length+1),invRelative=fs.official_invocation.path.slice(ROOT.length+1);
 need(iv.official_receipt===receiptRelative&&iv.official_receipt_sha256===fs.official_stage_receipt.sha256,"invocation binds raw official receipt");
 const expReport={status:P.success_status,source_commit:source,run_id:run,run_attempt:1,module,module_count:1,endpoint_count:1,source_sha256:P.source_sha256,object_sha256:P.object_sha256,object_bytes:P.object_bytes,original_compile_receipt_sha256:P.compile_receipt_sha256,original_compiled_report_sha256:P.compiled_report_sha256,original_compile_source:P.original_compile_source,original_compile_run:P.original_compile_run,original_compile_artifact:P.original_compile_artifact,hosted_plan_sha256:x.hosted_sha256,official_plan_sha256:P.official_plan_sha256,wrapper_sha256:P.wrapper_sha256,helper_sha256:P.helper_sha256,official_receipt:receiptRelative,official_receipt_sha256:fs.official_stage_receipt.sha256,invocation_receipt:invRelative,invocation_sha256:fs.official_invocation.sha256,accepted_dependencies:90,target_closure:91,original_protected_paths:2849,original_compile_protection_entries:2850,official_plan_files:3546,actual_official_protection_entries:3726,all_restored_bytes_unchanged:true,same_object_replays:1,source_recompiles:0,old_import_compiles:0,old_proof_replays:0,P196:"UNRESOLVED"};
 for(const [k,v] of Object.entries(expReport))need(rp[k]===v,"actual execution report "+k);
 need(done.status===P.success_status&&done.official_execution_report_sha256===fs.official_execution_report.sha256&&done.official_receipt_sha256===fs.official_stage_receipt.sha256&&done.invocation_sha256===fs.official_invocation.sha256&&done.source_recompiles===0&&done.old_proof_replays===0,"completion binds all original raw result receipts");
 need(EP.original_invariant_premise_required===true&&EP.actual_Reach_cut_support_constructed===true&&EP.symbolic_compact_clauses_only===true&&EP.invariant_existence_asserted===false&&EP.full_native_cnf_equivalence_claimed===false,"exact mathematical scope retained");
 return {status:"PASS_ROOT_ACTUAL_NATIVE_WITNESS_FIRST_OFFICIAL_VERIFICATION",checks,check_count:checks.length,module_count:1,endpoint_count:1,accepted_dependencies:90,closure_modules:91,raw_protection_keys:3726,normalized_protected_files:3546,source_recompiles:0,old_import_compiles:0,old_proof_replays:0,fresh_kernel_replays:1,fresh_endpoint_audits:1,independent_actual_peer_pending:true,P196:"UNRESOLVED"};
}

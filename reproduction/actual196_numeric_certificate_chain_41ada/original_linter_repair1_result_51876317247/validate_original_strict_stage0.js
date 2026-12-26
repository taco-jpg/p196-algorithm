function validateCertificateRepair1StrictAndFailure(x,H,C){
 const checks=[],eq=(a,b)=>JSON.stringify(C(a))===JSON.stringify(C(b));
 const need=(v,label)=>{checks.push({label,pass:!!v});if(!v)throw Error(label);};
 const R="/workspace/scratch/41adaf5a294f",f=x.files,cr=JSON.parse(f["0_compile_receipt"].utf8),ci=JSON.parse(f["0_compile_invocation"].utf8),op=JSON.parse(f["0_official_plan"].utf8),os=JSON.parse(f["0_official_started"].utf8),failure=JSON.parse(f.coordinator_failure.utf8),P=x.plan,s=P.stages[0],sd=s.stage_directory;
 need(x.run.id===51876317247&&x.run.head_sha==="62b1788f2ba7f617234600f676c7a5224fb6b0a2"&&x.run.status==="completed"&&x.run.conclusion==="failure"&&x.run.run_attempt===1,"original terminal failed batch identity");
 need(x.jobs.length===1&&x.jobs[0].id===160384986987&&x.jobs[0].run_id===x.run.id&&x.jobs[0].conclusion==="failure","original sole terminal job");
 need(x.artifact.id===17884387028&&x.artifact.workflow_run.head_sha===x.run.head_sha&&x.artifact.workflow_run.id===x.run.id,"original unread artifact metadata");
 need(x.log_reads===1&&x.decodes===1&&x.custody_exact===true,"once-only original decode preserved in immutable custody");
 need(Object.keys(f).length===18&&!f["1_stage_started"]&&!f["0_official_invocation"]&&!f["0_official_receipt"]&&!f["0_kernel_log"]&&!f["0_audit_log"]&&!f["0_stage_verified"]&&!f.batch_verification,"exact original stage boundary");
 for(const[role,b]of Object.entries(f)){if(typeof b.utf8==="string")need(H(b.utf8)===b.sha256&&unescape(encodeURIComponent(b.utf8)).length===b.bytes,"exact raw UTF8 "+role);}
 need(cr.module===s.module&&cr.status==="COMPILER_SUCCESS"&&cr.returncode===0&&cr.source_sha256===s.source_sha256,"successful strict compilation of exact repaired source");
 need(f["0_source_snapshot"].sha256===s.source_sha256&&f["0_source_snapshot"].bytes===s.source_bytes,"exact repaired Lean source snapshot");
 need(cr.object_sha256===f["0_object"].sha256&&cr.object_bytes===f["0_object"].bytes&&cr.object_bytes===128520,"actual staged compiled object retained unchanged");
 need(cr.compiler_sha256==="92c3d35b5bfaa5e0fea413a775d504cf46cd95e1345df61c2274f76779e7e023"&&cr.harness_sha256===H(x.harness),"exact source-derived strict compiler and harness");
 const target=R+"/anchored_successor_normalization/native/lean/"+s.module.replace(/\./g,"/")+".lean";
 need(eq(cr.command,[R+"/anchored_successor_normalization/toolchain/lean-4.19.0-linux/bin/lean","-j1","-s262144","-DwarningAsError=true","-o",s.staging_directory+"/"+s.name+"/attempt_0001/module.olean",target]),"exact one-target warning-as-error compiler command");
 need(cr.official_replay===false&&cr.old_import_build===false&&cr.virtual_memory_limit_bytes===8589934592&&cr.timeout_seconds===60&&cr.wall_seconds<60,"original strict limits and no replay/import build");
 need(cr.compiler_log_sha256===f["0_compiler_log"].sha256,"raw compiler log bound");
 const eps=s.endpoints.map(e=>s.namespace+"."+e);
 const audit=eps.map(e=>"'"+e+"' depends on axioms: [propext,\n Classical.choice,\n Quot.sound]\n").join("");
 need(f["0_compiler_log"].utf8===audit,"three exact compiler endpoint outputs without sorryAx");
 need(eq(cr.protected_inputs_before,cr.protected_inputs_after)&&cr.protected_inputs_unchanged===true&&Object.keys(cr.protected_inputs_before).length===2513,"all 2513 strict protected keys unchanged");
 need(eq(ci.protected_before,cr.protected_inputs_before)&&ci.module===s.module&&ci.source_sha256===s.source_sha256&&ci.harness_sha256===cr.harness_sha256,"compile invocation binds original protections and source");
 need(ci.compile_helper_invocations===1&&ci.prior_verified_stages===0&&ci.new_source_compile_attempt===1&&ci.global_compile_ordinal===2&&ci.old_import_compiles===0&&ci.old_import_replays===0&&ci.official_helper_invocations===0,"one changed-source compile, no accepted-stage repetition");
 const before=cr.protected_inputs_before;
 need(x.base.protected_files.length===2352,"complete accepted base inventory");
 for(const v of x.base.protected_files)need(before[v.path]===v.sha256,"preserved accepted input "+v.path);
 for(const v of x.manifest.files)need(before[R+"/profile_numeric_certificate_chain/linter_repair_0001/prepared_source"+"/"+v.path]===v.sha256,"preserved reviewed batch source "+v.path);
 const expected={};for(const v of x.base.protected_files)expected[v.path]=v.sha256;
 for(const v of x.manifest.files)expected[R+"/profile_numeric_certificate_chain/linter_repair_0001/prepared_source"+"/"+v.path]=v.sha256;
 expected[R+"/profile_numeric_certificate_chain/linter_repair_0001/prepared_source"+"/source_manifest.json"]=x.manifest_sha256;
 expected[R+"/profile_numeric_certificate_chain/linter_repair_0001/prepared_source"+"/execution_review.json"]=x.execution_review_sha256;
 expected[R+"/profile_numeric_certificate_chain/linter_repair_0001/prepared_source"+"/dispatch.json"]=x.dispatch_sha256;
 for(const path of ["profile_numeric_certificate_chain/linter_repair_0001/execution_context.json",sd+"/harness/endpoint_plan.json",sd+"/harness/import_inventory.json"]){need(op.files[path]&&/^[0-9a-f]{64}$/.test(op.files[path].sha256),"retained generated metadata pin "+path);expected[R+"/"+path]=op.files[path].sha256;}
 expected[target]=s.source_sha256;
 need(Object.keys(expected).length===2513&&eq(before,expected),"exact reviewed-base/source/generated-metadata protection union");
 const closure={};for(const m of x.inventory.modules){need(before[R+"/"+m.source]===m.source_sha256&&before[R+"/"+m.object]===m.object_sha256,"same accepted source/object import "+m.module);closure[m.module]={source:m.source_sha256,object:m.object_sha256};}
 need(Object.keys(closure).length===86&&eq(op.accepted_module_pins,closure),"all 86 accepted dependencies retained");
 closure[s.module]={source:s.source_sha256,object:cr.object_sha256};
 need(eq(op.closures[s.name],closure)&&Object.keys(closure).length===87,"exact current 87-module closure");
 need(op.source_packet_commit===x.run.head_sha&&op.source_packet_subdirectory===P.package&&op.batch_plan_sha256===x.plan_sha256&&op.batch_review_sha256===x.execution_review_sha256,"generated plan binds exact activation and execution review");
 need(op.stage_index===0&&op.module_count===1&&op.endpoint_count===3&&op.modules.length===1&&op.modules[0].object_sha256===cr.object_sha256&&op.modules[0].compile_receipt_sha256===f["0_compile_receipt"].sha256,"stage0 official plan is bound to actual compiled object");
 const rest=JSON.parse(f.restored_inputs.utf8),ready=JSON.parse(f.native_runtime_ready.utf8);
 need(rest.requirements_sha256===P.requirements_sha256&&eq(rest.restored_files,Object.fromEntries(x.requirements.destinations.map(v=>[v.path,v.sha256])))&&Object.keys(rest.restored_files).length===2352,"original restoration exact source-bound requirements");
 need(rest.p196_compilations===0&&rest.p196_replays===0&&rest.original_bytes_reconstructed_or_recompiled===false,"restoration performed no subject proof");
 need(ready.status==="READY_PINNED_TOOLS_ONLY"&&ready.lean_sha256===cr.compiler_sha256&&ready.checker_sha256==="4265f596843b1f2e9cce8bcd0a3d2015f1f6dbe4ef578b40fc6489317e2eabf9"&&ready.p196_compilations===0&&ready.p196_replays===0,"accepted runtime tools");
 const mirrors=JSON.parse(f["0_compile_mirrors"].utf8);
 need(mirrors.receipt_sha256===f["0_compile_receipt"].sha256&&Object.values(mirrors.mirrors).every(v=>v.status==="MATCH"),"original stage/workspace mirrors match");
 need(os.stage_plan_sha256===f["0_official_plan"].sha256&&os.wrapper_sha256===H(x.failed_wrapper)&&os.object_sha256===cr.object_sha256&&os.source_recompile===false,"attempted wrapper binds exact saved object and metadata");
 need(x.failed_wrapper.includes("plan['source_packet_subdirectory'] == 'reproduction/actual196_numeric_certificate_chain_41ada/hosted_fixed_batch'"),"precise stale literal retained in original generated wrapper");
 need(op.source_packet_subdirectory==="reproduction/actual196_numeric_certificate_chain_41ada/hosted_linter_repair_0001","actual packet differs from stale wrapper literal");
 need(f["0_official_wrapper_log"].utf8.endsWith("RuntimeError: Sole fixed current-stage scope\n")&&f["0_official_wrapper_log"].utf8.includes("before = protected(plan)")&&f["0_official_wrapper_log"].utf8.includes("inventory = source_scope(plan)"),"original traceback locates preflight failure");
 const main=x.failed_wrapper.slice(x.failed_wrapper.indexOf("def main():"));
 need(main.indexOf("before = protected(plan)")>=0&&main.indexOf("before = protected(plan)")<main.indexOf("helper.main()")&&main.indexOf("before = protected(plan)")<main.indexOf("write(invocation, base)"),"failed source-scope guard precedes helper and original official invocation");
 need(failure.status==="INCOMPLETE_STOPPED_BEFORE_LATER_STAGES"&&failure.stage_index===0&&failure.completed_stages===0&&failure.compile_helper_invocations===1&&failure.official_helper_invocations===1&&failure.no_automatic_retry===true,"coordinator preserves failure without later-stage execution");
 return{status:"PASS_ROOT_STRICT_STAGE0_COMPILE_WITH_OFFICIAL_PREFLIGHT_FAILURE",checks,check_count:checks.length,compiled_module_count:1,compiled_endpoint_count:3,accepted_dependencies:86,closure_modules:87,source_compiles:1,official_wrapper_attempts:1,actual_kernel_replays:0,fresh_imported_endpoint_audits:0,completed_full_stages:0,stage1_started:false,full_kernel_acceptance:false,exact_failure:"Stale source_packet_subdirectory literal in generated official wrapper",same_object_recovery_required:true,source_recompile_for_recovery_allowed:false,P196:"UNRESOLVED"};
}

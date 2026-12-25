function(x,H){
 const checks=[], failures=[]; let count=0;
 function need(v,label,n=1){count+=n;checks.push({check:label,pass:!!v,entries:n});if(!v){failures.push(label);throw Error(label);}}
 const canonical=v=>v&&typeof v==="object"?(Array.isArray(v)?v.map(canonical):Object.fromEntries(Object.keys(v).sort().map(k=>[k,canonical(v[k])]))):v;
 const same=(a,b)=>JSON.stringify(canonical(a))===JSON.stringify(canonical(b));
 const j=k=>JSON.parse(x.raw[k]);
 const p=j("actual_official_plan"),f=j("actual_freeze_receipt"),o=j("official_stage_receipt"),v=j("official_invocation"),r=j("official_execution_report"),c=j("compile_receipt"),cr=j("compiled_report"),ctx=j("coordinator_context"),done=j("coordinator_completion"),rest=j("restored_inputs"),q=j("requirements"),root=j("execution_review"),ca=j("compile_acceptance");
 const W="/workspace/scratch/41adaf5a294f/",M="P196.FoldedDFAMonitor.AnchoredReachableOrder.ProfileTransitionImage",N="Agent104.DFASafety.AnchoredReachableOrder.InactiveTail.ProfileWitness.StrengthenedWitness.TransitionImage";
 const compiler="92c3d35b5bfaa5e0fea413a775d504cf46cd95e1345df61c2274f76779e7e023",checker="4265f596843b1f2e9cce8bcd0a3d2015f1f6dbe4ef578b40fc6489317e2eabf9",helper="6060ede25bca29038521a3c6756fde10aaae89b5d9232bb217670ac51d047b1c";
 const source="8bbae83122a184bdf517f1d348f488455d47d33a292b3f838e15f4b7264a7ce5",object="7ae5d02861d1f4a7fc502f285d9ad1cf3c573a70fdb6496bacbd8dfbd75da9f2";
 const endpoints=["image_definition_iff","canonical_image_definitions","joint_image_projection","concrete_image_witness"].map(e=>N+"."+e);
 const axioms=Object.fromEntries(endpoints.map((e,i)=>[e,i<2?[]:["propext","Classical.choice","Quot.sound"]]));
 for(const [role,pin] of Object.entries(x.pins)){const actual=H(x.raw[role]);need(actual.sha256===pin.sha256&&actual.bytes===pin.bytes,"Exact original or reviewed raw identity: "+role);}
 need(x.run.id===51835979562&&x.run.head_sha==="97a49921a7646bdf58e09b0c9b39169f3c197c4b"&&x.run.run_attempt===1&&x.run.status==="completed"&&x.run.conclusion==="success","Original provider run identity");
 need(x.job.id===160255447180&&x.job.run_id===51835979562&&x.job.status==="completed"&&x.job.conclusion==="success","Original provider job identity");
 need(x.artifact.id===17867713943&&x.artifact.workflow_run.id===51835979562&&x.artifact.workflow_run.head_sha===x.run.head_sha&&x.artifact.size_in_bytes===21494674&&x.artifact.digest==="sha256:09ec47a89ad7ab5a2b70d241c279793058fe00a1788a88aa345ba740cf2092cb","Original artifact metadata only");
 need(ctx.source_commit.sha===x.run.head_sha&&ctx.source_commit.parents.length===1&&ctx.source_commit.parents[0].sha==="57d3c76d8319bd180dfa3ef51e4821f555ec0bfe"&&ctx.original_run.id===x.run.id&&ctx.original_run.head_sha===x.run.head_sha&&ctx.original_run.run_attempt===1,"Original coordinator source and sole parent");
 need(ctx.dispatch.schema==="p196-profile-transition-image-hosted-first-official-dispatch-v1"&&ctx.dispatch.expected_parent===ctx.source_commit.parents[0].sha&&ctx.independent_review_sha256===x.pins.execution_review.sha256&&same(ctx.dispatch,x.dispatch),"Actual reviewed dispatch and execution review");
 need(root.status==="PASS_PROFILE_TRANSITION_IMAGE_FIRST_REPLAY_SOURCE_REVIEW"&&root.hosted_status==="PASS_PROFILE_TRANSITION_IMAGE_HOSTED_FIRST_OFFICIAL_PACKET"&&root.reviewed_commit===ctx.dispatch.expected_parent&&root.execution_authorized===true,"Root authorized exact original source");
 for(const k of ["plan_sha256","wrapper_sha256","helper_sha256","object_sha256","compile_receipt_sha256","hosted_plan_sha256","requirements_sha256"])need(root[k]===ctx.dispatch[k],"Root and original dispatch pin: "+k);
 need(x.raw.actual_official_plan===x.raw.expected_plan,"Actual freezer output is byte-identical to frozen strict plan");
 need(H(x.raw.expected_wrapper).sha256===v.wrapper_sha256&&v.wrapper_sha256===root.wrapper_sha256,"Actual invocation wrapper pin");
 need(p.module_count===1&&p.endpoint_count===4&&p.modules.length===1&&p.accepted_import_module_count===83&&p.accepted_imports_compiled===0&&p.accepted_imports_replayed===0&&p.source_recompile===false,"Exact one-module four-endpoint strict scope");
 const m=p.modules[0];
 need(m.module===M&&m.name==="ProfileTransitionImage"&&m.namespace===N&&same(m.endpoints,endpoints.map(e=>e.slice(N.length+1)))&&m.source_sha256===source&&m.object_sha256===object&&m.object_bytes===114272,"Exact mathematical source, same object and endpoint order");
 need(m.compile_receipt_sha256===x.pins.compile_receipt.sha256&&m.compile_log_sha256==="9883f3bea237d76da1a00183639a56683b2a0eb0773e17f12950e246110032c6"&&c.source_sha256===source&&c.object_sha256===object&&c.object_bytes===114272&&c.status==="COMPILER_SUCCESS"&&c.returncode===0,"Same genuine original strict compilation");
 need(c.official_replay===false&&c.old_import_build===false&&c.timeout_seconds===60&&c.virtual_memory_limit_bytes===8589934592&&c.compiler_sha256===compiler&&c.command[1]==="-j1"&&c.command[2]==="-s262144"&&c.command[3]==="-DwarningAsError=true","Original strict compiler limits and no prior proof call");
 need(c.protected_inputs_unchanged===true&&Object.keys(c.protected_inputs_before).length===1567&&same(c.protected_inputs_before,c.protected_inputs_after),"Original 1567 strict protected entries unchanged",1567);
 need(cr.source_commit==="9b4856c3d609f04065a68930f0e2631be6cc6a5e"&&cr.run_id===51821480640&&cr.new_target_compilations===1&&cr.old_import_compiles===0&&cr.old_proof_replays===0&&cr.official_replays===0&&cr.object_sha256===object&&cr.compile_receipt_sha256===x.pins.compile_receipt.sha256,"Original strict report provenance");
 need(ca.status==="PASS_PROFILE_TRANSITION_IMAGE_ORIGINAL_COMPILE_ACCEPTANCE"&&ca.compile_receipt_sha256===x.pins.compile_receipt.sha256&&ca.object_sha256===object&&ca.object_git_blob==="5c105838a50c4095a89115cd89ee584f4f3661b9"&&ca.closure===84,"Genuine independently accepted strict object");
 const closure=p.closures.ProfileTransitionImage;
 need(Object.keys(closure).length===84&&Object.keys(p.accepted_module_pins).length===83&&same(closure,{...p.accepted_module_pins,[M]:{source,object}}),"Exact 83 imports plus target closure",84);
 for(const [label,map] of [["compile report",cr.complete_closure],["official before",o.before],["official after",o.after],["invocation",v.expected_closure],["hosted report",r.complete_closure]])need(same(map,closure),"Exact 84-module closure: "+label,84);
 const expected=Object.fromEntries(Object.entries(p.files).map(([path,pin])=>[path,pin.sha256]));
 need(Object.keys(expected).length===1822,"Exact 1822 relative strict file keys");
 for(const [mod,pair] of Object.entries(p.accepted_module_pins)){
  const base=W+"anchored_successor_normalization/native/lean/"+mod.replace(/\./g,"/");
  for(const [ext,hash] of [[".lean",pair.source],[".olean",pair.object]]){need(!(base+ext in expected),"Separate exact absolute imported key "+mod+ext);expected[base+ext]=hash;}
 }
 need(Object.keys(expected).length===1988&&same(v.protected_before,expected)&&same(v.protected_after,expected),"All original 1988 exact keys and values preserved before and after",1988);
 let mapped=0;for(const [path,sha]of Object.entries(c.protected_inputs_before)){
  need(path.startsWith(W),"Original compile path anchored");const rel=path.slice(W.length);
  need(p.files[rel]?.sha256===sha,"Original compile expectation retained: "+rel);mapped++;
 }
 need(mapped===1567,"Complete strict-to-official protected path correspondence");
 need(o.schema==="p196-new-transport-first-official-replay-v1"&&o.status==="PASS"&&o.module===M&&o.source_recompile===false&&o.checker_sha256===checker&&o.compiler_sha256===compiler&&o.address_space_limit_bytes===8589934592&&o.timeout_per_step===1200,"Actual official PASS and unchanged tools/limits");
 need(o.environment.LEAN_PATH===W+"anchored_successor_normalization/native/lean"&&o.environment.LEAN_NUM_THREADS==="1","Original official import environment");
 need(o.steps.length===2&&o.steps[0].stage==="official_kernel_replay"&&o.steps[1].stage==="imported_axiom_audit"&&o.steps.every(s=>s.returncode===0&&Number.isFinite(s.seconds)&&s.seconds>0),"Exactly two successful original checker/audit stages");
 const queryPath=x.originalPaths.imported_axiom_source;
 need(same(o.steps[0].command,[W+"anchored_successor_normalization/toolchain/p196-checker-4265/bin/lean4checker","--verbose",M]),"Exact original same-object checker command");
 need(same(o.steps[1].command,[W+"anchored_successor_normalization/toolchain/lean-4.19.0-linux/bin/lean","-j1","-s65536","-DwarningAsError=true",queryPath]),"Exact original imported-audit command");
 need(o.steps[0].log_sha256===x.pins.official_kernel_log.sha256&&o.steps[1].log_sha256===x.pins.imported_axiom_log.sha256,"Both original step logs match raw preserved bytes");
 need(x.raw.official_kernel_log==="replaying "+M+"\n","Exact sole original replay log");
 need(same(o.endpoints,endpoints)&&same(Object.keys(v.ordered_axiom_audit),endpoints)&&same(v.ordered_axiom_audit,axioms)&&same(r.fresh_ordered_audits,axioms),"Four ordered original audits, first two empty");
 need(x.raw.imported_axiom_source==="import "+M+"\n"+endpoints.map(e=>"#print axioms "+e+"\n").join(""),"Verbatim original query matches sole target and four prints");
 const expectedAudit=endpoints.map((e,i)=>"'"+e+"' "+(i<2?"does not depend on any axioms\n":"depends on axioms: [propext,\n Classical.choice,\n Quot.sound]\n")).join("");
 need(x.raw.imported_axiom_log===expectedAudit,"All original audit-log bytes and axiom lists");
 need(v.status==="PASS"&&v.module===M&&v.plan_sha256===x.pins.actual_official_plan.sha256&&v.helper_sha256===helper&&v.official_receipt_sha256===x.pins.official_stage_receipt.sha256&&v.source_recompile===false&&v.accepted_import_replays===0&&v.official_replays===1&&v.fresh_endpoint_audits===4,"Original invocation reports one replay and four audits");
 need(f.status==="SOURCE_BOUND_PLAN_PREPARED_NOT_A_PROOF"&&f.plan_sha256===v.plan_sha256&&f.wrapper_sha256===v.wrapper_sha256&&f.freezer_sha256===root.freezer_sha256&&f.helper_sha256===helper&&f.source_sha256===source&&f.object_sha256===object&&f.compile_receipt_sha256===x.pins.compile_receipt.sha256&&f.modules===1&&f.endpoints===4&&f.accepted_imports===83&&f.closure_modules===84&&f.protected_files===1822&&f.compiler_calls===0&&f.checker_calls===0,"Original metadata-only freezer exact binding");
 need(r.status==="FULL_KERNEL_PASS_ONE_MODULE_FOUR_ENDPOINTS"&&r.source_commit===x.run.head_sha&&r.run_id===x.run.id&&r.run_attempt===1&&r.module===M&&r.module_count===1&&r.endpoint_count===4&&r.source_sha256===source&&r.object_sha256===object&&r.object_bytes===114272,"Genuine original hosted terminal report");
 need(r.official_receipt_sha256===x.pins.official_stage_receipt.sha256&&r.invocation_sha256===x.pins.official_invocation.sha256&&r.original_compile_receipt_sha256===x.pins.compile_receipt.sha256&&r.original_compiled_report_sha256===x.pins.compiled_report.sha256&&r.official_plan_sha256===v.plan_sha256&&r.wrapper_sha256===v.wrapper_sha256&&r.helper_sha256===helper,"Original report binds all exact original receipts");
 need(r.accepted_dependencies===83&&r.target_closure===84&&r.original_protected_paths===1566&&r.original_compile_protection_entries===1567&&r.official_plan_files===1822&&r.actual_official_protection_entries===1988&&r.all_restored_bytes_unchanged===true&&r.same_object_replays===1&&r.source_recompiles===0&&r.old_import_compiles===0&&r.old_proof_replays===0&&r.P196==="UNRESOLVED","Original report exact scope and zero repetitions");
 need(done.status===r.status&&done.official_execution_report_sha256===x.pins.official_execution_report.sha256&&done.official_receipt_sha256===x.pins.official_stage_receipt.sha256&&done.invocation_sha256===x.pins.official_invocation.sha256&&done.source_recompiles===0&&done.old_proof_replays===0,"Original coordinator completion binds genuine results");
 const restoredExpected=Object.fromEntries(q.destinations.map(a=>[a.path,a.sha256]));
 need(Object.keys(restoredExpected).length===1823&&Object.keys(rest.restored_files).length===1823&&same(rest.restored_files,restoredExpected),"All 1823 reviewed restored paths exactly retained",1823);
 need(rest.requirements_sha256===root.requirements_sha256&&rest.source_object_import_pairs===83&&rest.original_bytes_reconstructed_or_recompiled===false&&rest.compiled_target_restored_without_recompile===true&&rest.p196_compilations===0&&rest.p196_replays===0&&rest.git_blob_transport_http_retries===0,"Original restoration made no target calls or HTTP retries");
 need(H(x.raw.original_runtime_ready).sha256===p.original_runtime_ready_sha256&&p.original_runtime_ready_path==="profile_transition_image/first_compile/hosted_runtime/NATIVE_RUNTIME_READY.json"&&p.fresh_official_runtime_destination!==W+p.original_runtime_ready_path.split("/").slice(0,-1).join("/")&&q.new_runtime_destination===p.fresh_official_runtime_destination,"Original READY retained and new runtime separate");
 need(!q.destinations.some(a=>a.path.startsWith(q.new_runtime_destination+"/")),"Fresh official runtime disjoint from every protected restoration path",1823);
 return {schema:"p196-transition-image-original-official-evidence-validation-v1",status:"PASS_ORIGINAL_ONE_MODULE_FOUR_ENDPOINTS_EVIDENCE",metadata_checks:count,checks,original_run:51835979562,original_job:160255447180,source_commit:x.run.head_sha,module:M,module_count:1,endpoints:4,accepted_dependencies:83,closure_modules:84,protected_entries:1988,relative_plan_files:1822,original_compile_protection_entries:1567,restoration_paths:1823,original_kernel_seconds:o.steps[0].seconds,original_audit_seconds:o.steps[1].seconds,original_replays:1,original_endpoint_audits:4,original_source_recompiles:0,old_import_compiles:0,old_proof_replays:0,validation_compiler_calls:0,validation_checker_calls:0,validation_original_log_fetches:0,validation_original_log_decodes:0,artifact_downloads:0,archive_scans:0,independent_final_acceptance_pending:true,P196:"UNRESOLVED"};
}

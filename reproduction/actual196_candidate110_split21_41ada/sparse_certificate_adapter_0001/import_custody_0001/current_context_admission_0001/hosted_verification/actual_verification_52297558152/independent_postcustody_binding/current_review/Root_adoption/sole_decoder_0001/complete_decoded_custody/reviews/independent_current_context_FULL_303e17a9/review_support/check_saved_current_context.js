function auditSavedCurrentContext(D,C,M) {
  const rows=[];
  function canonical(x){if(Array.isArray(x))return x.map(canonical);if(x&&typeof x==="object")return Object.fromEntries(Object.keys(x).sort().map(k=>[k,canonical(x[k])]));return x;}
  const eq=(a,b)=>JSON.stringify(canonical(a))===JSON.stringify(canonical(b));
  const check=(id,actual,expected)=>{rows.push({id,pass:eq(actual,expected),actual:actual===undefined?{missing:true}:actual,expected:expected===undefined?{missing:true}:expected});};
  const fields=(id,a,b)=>{for(const [k,v] of Object.entries(b))check(id+"."+k,a?.[k],v);};
  const pin=x=>({bytes:x?.bytes,sha256:x?.sha256});
  const target="P196.FoldedDFAMonitor.Actual196Certificate";
  const extra="P196.FoldedDFAMonitor.NativeEncodingCompleteness.BooleanAssignment";
  const s=M.scope,a=M.invocation.actual,env=M.binding.actual_environment;
  const expectedActual={source_commit:"734e540e2e1ae8778528d90ae1ea8f418e8e2704",source_tree:"44d3f7a8ed8592ebd44826da1cf6c1633035a7a9",operations_parent:"df81df88df1cf5e3320e6ff5382728dfbeafc1b0",run_id:52297558152,job_id:161736061023,run_attempt:1,event:"push",branch:"research/41ada-actual196-certificate-current-context-admission-0001",workflow_path:".github/workflows/research-41ada-actual196-certificate-current-context-admission-0001.yml",job_name:"verify-current-context",workspace:"/home/runner/work/p196-algorithm/p196-algorithm",output_directory:"/home/runner/work/_temp/actual196-certificate-current-context-admission-output",provider_status:"completed",provider_conclusion:"success",provider_job_conclusion:"success"};
  fields("actual",a,expectedActual);check("manifest.actual",M.manifest.actual,a);check("Root_post.actual",M.Root_post.actual,a);
  check("candidate.sha",M.candidate_commit.sha,a.source_commit);check("candidate.tree",M.candidate_commit.tree.sha,a.source_tree);check("candidate.sole_parent",M.candidate_commit.parents.map(x=>x.sha),[a.operations_parent]);
  fields("provider.run",M.provider_run,{id:a.run_id,head_sha:a.source_commit,head_branch:a.branch,run_attempt:1,event:"push",path:a.workflow_path,status:"completed",conclusion:"success"});
  check("provider.job.count",M.provider_jobs.jobs.length,1);fields("provider.job",M.provider_jobs.jobs[0],{id:a.job_id,name:a.job_name,status:"completed",conclusion:"success",run_id:a.run_id});
  for(const step of M.provider_jobs.jobs[0].steps)fields("provider.step."+step.number,step,{status:"completed",conclusion:"success"});
  fields("binding",M.binding,{provider_job_id:String(a.job_id),provider_status:"completed",provider_conclusion:"success",template_only:false});
  check("binding.provider_run_sha256",M.binding.provider_run_sha256,M.provider_pins["provider_run.json"].sha256);check("binding.provider_jobs_sha256",M.binding.provider_jobs_sha256,M.provider_pins["provider_jobs.json"].sha256);
  check("binding.provider_metadata_commit",M.binding.provider_metadata_commit,M.Root_post.preintake.commit);
  check("environment",env,{candidate_sha:a.source_commit,run_id:String(a.run_id),attempt:"1",event:a.event,branch:a.branch,logical_job:a.job_name,repository:"taco-jpg/p196-algorithm"});
  fields("closed_allowances",s,{original:1,observer:1,decoder:1,archive:0,permanently_closed:true});
  fields("invocation.closed",M.invocation,{decoder_invocations:1,original_requests:1,observer_invocations:1,archive_requests:0,allowance_permanently_closed:true,arguments:2,function_name:"decodeActual196CertificateCurrentContextAdmissionDiagnostics",reservation_commit:"dad6a04fb45f408b65df2c5208ad5837e543ea6a"});
  check("invocation.final_binding",M.invocation.final_binding,M.binding_pin);check("Root_post.complete",M.Root_post.postcustody_complete,true);
  check("original.identity",M.manifest.original,M.invocation.original);check("decoded.original_sha",M.decoded.original_identity.sha256,M.invocation.original.sha256);check("decoded.original_bytes",M.decoded.original_identity.bytes,M.invocation.original.bytes);
  fields("complete_custody",M.manifest,{records:29,exported_files:29,unique_export_bodies:27,frames:180,original_and_decoder_permanently_closed:true,actual_mathematical_acceptance:false,P196:"UNRESOLVED"});
  check("saved_export_identites_all_pass",M.byte_checks.every(x=>x.pass),true);check("saved_export_identity_count",M.byte_checks.length,29);
  check("export_tree.identity",M.export_tree.sha,"bad04837edf99dbc6c8124661301a241f5137461");check("export_tree.truncated",M.export_tree.truncated,false);check("export_tree.count",M.export_tree.tree.length,29);
  check("manifest.unique_bodies",new Set(M.manifest.files.map(x=>x.git_blob)).size,27);
  for(const f of M.manifest.files){const leaf=M.export_tree.tree.find(x=>x.path===f.path.slice("raw_exports/".length)),df=M.decoded.files[f.role];fields("export_leaf."+f.role,leaf,{sha:f.git_blob,size:f.bytes,mode:"100644",type:"blob"});fields("decoded_file."+f.role,df,{role:f.role,path:f.original_path,status:"EXACT_RAW_BYTES",bytes:f.bytes,sha256:f.sha256});}
  const topExpected={"complete_custody_manifest.json":M.manifest_pin,"decoded_complete.json":M.decoded_pin,"sole_decoder_invocation.json":M.invocation_pin,"original_job.log":M.invocation.original};
  for(const [p,v] of Object.entries(topExpected)){const z=M.custody_directory.find(x=>x.name===p);fields("custody_top."+p,z,{sha:v.git_blob,size:v.bytes,type:"file"});}
  fields("decoded.complete",M.decoded,{status:"PASS_EXACT_COMPLETE_DIRECTORY_BYTES_ONLY",complete_admitted_directory_bytes:true,partial_file:null,diagnostic_abort:null,errors:[],original_identity_verified:true,binding_fields_verified:true,frames:180,chunk_frames:120,metadata_frames:60,raw_bytes_preserved:311758,archive_required_for_complete_diagnostics:false,context_acceptance_inferred:false,object_acceptance_inferred:false,proof_acceptance_inferred:false});
  check("decoded.context",M.decoded.diagnostic_begin.context,M.binding.expected_context);check("decoded.actual",M.decoded.diagnostic_begin.actual_environment,env);
  fields("inventory",D["@producer/directory_inventory.json"],{absent_expected_paths:["admission_failure.json","restoration/restoration_failure.json"],captured_directory_bytes:301266,captured_file_count:28,regular_file_count:28,entry_count:34,inventory_complete:true,snapshot_stable:true,complete_directory_bytes:true,errors:[],errors_truncated:false,artifact_required_for_omitted_bytes:false});
  check("directory.sum",M.manifest.files.filter(x=>x.role!=="directory_inventory").reduce((n,x)=>n+x.bytes,0),301266);
  check("directory.all_exports",D["@producer/directory_inventory.json"].files.map(x=>x.path).sort(),M.manifest.files.filter(x=>x.role!=="directory_inventory").map(x=>x.original_path).sort());
  for(const f of D["@producer/directory_inventory.json"].files){const row=M.manifest.files.find(x=>x.original_path===f.path);check("inventory.pin."+f.path,pin(f),pin(row));}
  const plan=C["plan.json"],req=C["requirements.json"],inv=C["import_inventory.json"],ctx=C["input_context.json"],ep=C["endpoint_plan.json"],contract=C["verification_contract.json"];
  const rootPartial=C["reference/Root_partial_import_adoption.json"],rootByte=C["reference/Root_target_byte_adoption.json"],rt=D["coordinator_runtime_controls.json"],prot=D["protection_before.json"],rest=D["restoration/restored_inputs.json"],cr=D["input_context_receipt.json"];
  check("plan.branch",plan.proposed_branch,a.branch);check("plan.workflow",plan.workflow_path,a.workflow_path);check("plan.logical_job",plan.logical_job,a.job_name);check("plan.workspace",plan.workspace,a.workspace);check("plan.output",plan.output_directory,a.output_directory);check("plan.module",plan.module,target);
  check("plan.resource_contract",plan.resources,contract.resources);check("plan.resources",plan.resources,{kernel_seconds:120,audit_seconds:60,address_space_bytes:8589934592,threads:1,stack_kib:262144,warnings_fatal:true});
  for(const path of ["actual_context.json","coordinator_receipt.json","coordinator_runtime_controls.json","input_context_receipt.json","kernel_receipt.json","axiom_receipt.json","official_invocation.json","official_report.json","operation_claim.json"]){check("stage_actual."+path,D[path].actual||D[path],env);}
  for(const [k,v] of Object.entries(plan.frozen_controls)){check("frozen_control."+k,rt.controls[k],v);}
  for(const [k,v] of Object.entries(rt.controls)){check("runtime_control_protection."+k,pin(prot.controls[k]),pin(v));if(M.control_pins[k])check("read_control."+k,pin(M.control_pins[k]),pin(v));}
  check("all_protection_bytes_unchanged",M.raw["protection_before.json"],M.raw["protection_after.json"]);
  check("protections.input_count",Object.keys(prot.inputs).length,48);check("protections.control_count",Object.keys(prot.controls).length,31);
  for(const p of ["actual_context.json","operation_claim.json","coordinator_runtime_controls.json"])check("runtime_record_protection."+p,pin(prot.controls["@runtime/"+p]),pin(M.export_pins[p]));
  fields("requirements",req,{accepted_dependencies:21,context_modules:22,target_reachable_closure:21,required_paths:48,distinct_payloads:48,source_compilations:0,accepted_dependency_kernel_replays:0});
  fields("inventory_counts",inv,{module:target,accepted_dependency_modules:21,pending_full_dependency_modules:[],restored_context_modules:22,target_reachable_dependencies:20,target_reachable_closure:21,extra_accepted_modules:[extra],source_compilations:0});
  fields("context_counts",ctx,{accepted_dependencies:21,context_modules:22,target_reachable_closure:21,restored_paths:48,exact_mismatched_cache_objects_replaced:true,copied_cache_context_admitted:false});
  fields("context_receipt",cr,{accepted_dependency_count:21,physical_context_modules:22,target_reachable_closure:21,source_compilations:0});
  fields("restoration_receipt",rest,{status:"EXACT_ALL_ACCEPTED_PRIOR_PATHS_RESTORED",accepted_dependency_pairs:21,restored_context_modules:22,target_reachable_closure:21,original_bytes_reconstructed_or_recompiled:false,p196_compilations:0,p196_replays:0,git_blob_transport_maximum_attempts:1,git_blob_transport_http_requests:0,git_blob_transport_http_retries:0});
  check("required_path_uniqueness",new Set(req.destinations.map(x=>x.path)).size,48);check("required_bytes",req.destinations.reduce((n,x)=>n+x.bytes,0),req.required_bytes);
  check("context_destinations",ctx.destinations,req.destinations);check("receipt_destinations",cr.restored_input_pins,req.destinations);
  for(const d of req.destinations){check("restored.sha."+d.path,rest.restored_files[d.path],d.sha256);check("protected.input."+d.path,prot.inputs[d.path],pin(d));check("content.pin."+d.path,pin(req.contents[d.content_key]),pin(d));}
  check("restored.exact_paths",Object.keys(rest.restored_files).sort(),req.destinations.map(x=>x.path).sort());
  check("partial.accepted_count",rootPartial.accepted_import_count,21);check("inventory.module_count",inv.modules.length,21);
  for(const m of inv.modules){const p=rootPartial.accepted_imports.find(x=>x.module===m.module);check("accepted_pair.source."+m.module,m.source,p?.source);check("accepted_pair.object."+m.module,m.object,p?.object);check("accepted_pair.restoration."+m.module,m.restoration,p?.restoration);for(const [kind,path] of [["source",m.source_path],["object",m.object_path]]){const d=req.destinations.find(x=>x.path===path);check("pair_destination."+m.module+"."+kind,pin(d),pin(m[kind]));}}
  const targetPins={source:M.export_pins["snapshots/Actual196Certificate.lean"],object:M.export_pins["snapshots/Actual196Certificate.olean"],trace:M.export_pins["snapshots/Actual196Certificate.trace"]};
  for(const k of ["source","object","trace"]){check("target.snapshot."+k,targetPins[k],contract.expected_target[k]);check("target.inventory."+k,inv.target[k],targetPins[k]);check("target.context."+k,cr.target[k],targetPins[k]);}
  check("target.byte_authority.source",rootByte.byte_key_binding.source,targetPins.source);check("target.byte_authority.object",rootByte.byte_key_binding.whole_object,targetPins.object);check("target.byte_authority.trace",rootByte.byte_key_binding.whole_trace,targetPins.trace);
  check("target.trace_key",inv.target.prior_accepted_key,rootByte.byte_key_binding.historical_key);
  check("target.source_imports",M.raw["snapshots/Actual196Certificate.lean"].split("\n").filter(x=>x.startsWith("import ")).map(x=>x.slice(7)),inv.target.imports);
  check("target.toolchain",M.raw["snapshots/lean-toolchain"],"leanprover/lean4:v4.19.0\n");
  check("rejected_cache.count",cr.rejected_cache_replacements.length,4);
  for(const x of cr.rejected_cache_replacements){const old=rootByte.context_differences.find(y=>y.module===x.module),now=inv.modules.find(y=>y.module===x.module);check("rejected_old."+x.module,x.rejected_cache_sha256,old?.observed.sha256);check("replacement."+x.module,x.expected,pin(now?.object));check("different_from_rejected."+x.module,now?.object.sha256!==x.rejected_cache_sha256,true);}
  const byModule=Object.fromEntries(inv.modules.map(x=>[x.module,x]));byModule[target]=inv.target;
  const reachable=new Set();function walk(k){if(reachable.has(k))return;const m=byModule[k];if(!m)throw Error("Unbound P196 import "+k);reachable.add(k);for(const q of m.imports||[])if(q.startsWith("P196."))walk(q);}walk(target);
  check("reachable.count",reachable.size,21);check("extra.outside_reachable",reachable.has(extra),false);
  for(const m of inv.modules)check("inventory.reachable."+m.module,m.target_reachable,reachable.has(m.module));
  const closure=Object.fromEntries([...reachable].sort().map(k=>[k,{source:byModule[k].source.sha256,object:byModule[k].object.sha256}]));
  const hr=D["official_gate/transport_kernel_verification/Actual196Certificate/attempt_0001/receipt.json"],kr=D["kernel_receipt.json"],ar=D["axiom_receipt.json"],report=D["official_report.json"];
  for(const [name,map] of [["helper_before",hr.before],["helper_after",hr.after],["kernel",kr.expected_closure],["audit",ar.expected_closure],["official_report",report.expected_closure]])check("closure."+name,map,closure);
  fields("helper",hr,{module:target,status:"PASS",source_recompile:false,address_space_limit_bytes:8589934592,timeout_by_stage:{official_kernel_replay:120,imported_axiom_audit:60},checker_sha256:req.runtime.checker_sha256,compiler_sha256:req.runtime.compiler_sha256});
  check("helper.environment",hr.environment,{LEAN_PATH:plan.project_root,LEAN_NUM_THREADS:"1",LD_LIBRARY_PATH:plan.runtime_root+"/loader_empty:"+plan.toolchain_root+"/lib:"+plan.toolchain_root+"/lib/lean"});
  check("helper.stage_count",hr.steps.length,2);
  const gate="official_gate/transport_kernel_verification/Actual196Certificate/attempt_0001/";
  const steps=[{stage:"official_kernel_replay",command:[plan.checker_path,"--verbose",target],returncode:0,timeout_seconds:120,seconds:0.16566892200000893,log_sha256:M.export_pins[gate+"official_kernel_replay.log"].sha256},{stage:"imported_axiom_audit",command:[plan.toolchain_root+"/bin/lean","-j1","-s262144","-DwarningAsError=true",a.output_directory+"/"+gate+"AxiomAudit.lean"],returncode:0,timeout_seconds:60,seconds:0.3660508890000074,log_sha256:M.export_pins[gate+"imported_axiom_audit.log"].sha256}];
  for(let n=0;n<2;n++){fields("stage."+n,hr.steps[n],steps[n]);check("stage.within_limit."+n,hr.steps[n].seconds<hr.steps[n].timeout_seconds,true);}
  check("kernel_receipt.stage",kr.stage,hr.steps[0]);check("audit_receipt.stage",ar.stage,hr.steps[1]);
  for(const [name,x] of [["kernel",kr],["audit",ar]]){check(name+".helper_identity",x.helper_receipt_sha256,M.export_pins[gate+"receipt.json"].sha256);check(name+".same_object",x.object,targetPins.object);check(name+".source_compilations",x.source_compilations,0);}
  check("kernel.fresh_query_flag",kr.fresh_audit_query_processed,false);check("audit.fresh_query_flag",ar.fresh_audit_query_processed,true);
  check("kernel.log.exact",M.raw[gate+"official_kernel_replay.log"],"replaying "+target+"\n");
  check("audit.query.exact",M.raw[gate+"AxiomAudit.lean"],ep.exact_query);check("audit.query.endpoints",hr.endpoints,ep.endpoints.map(x=>x.qualified_name));
  const logLines=M.raw[gate+"imported_axiom_audit.log"].trimEnd().split("\n"),parsed=logLines.map(line=>{const m=/^'([^']+)' depends on axioms: \[([^\]]*)\]$/.exec(line);return m?{qualified_name:m[1],axioms:m[2]?m[2].split(", "):[]}:null;});
  check("axioms.count",parsed.length,4);check("axioms.syntax",parsed.every(Boolean),true);
  const expected=[["propext","Quot.sound"],["propext","Quot.sound"],["propext","Classical.choice","Quot.sound"],["propext","Classical.choice","Quot.sound"]];
  for(let n=0;n<4;n++){check("axioms.endpoint."+n,parsed[n]?.qualified_name,ep.endpoints[n].qualified_name);check("axioms.exact_set."+n,parsed[n]?.axioms,expected[n]);check("axioms.allowed."+n,parsed[n]?.axioms.every(x=>ep.axiom_policy.allowed_foundational_axioms.includes(x)),true);check("axioms.unique."+n,new Set(parsed[n]?.axioms).size,parsed[n]?.axioms.length);}
  check("axioms.report",report.ordered_axioms,Object.fromEntries(parsed.filter(Boolean).map(x=>[x.qualified_name,x.axioms])));
  fields("official_report",report,{source_compilations:0,accepted_dependency_kernel_replays:0,restored_dependency_count:21,restored_context_modules:22,target_reachable_closure:21,extra_dependency_fresh_replay_claimed:false,historical_context_admission_claimed:false,Root_FULL_accepted:false,P196:"UNRESOLVED",target_checker_invocations:1,fresh_audit_lean_invocations:1,audit_query_is_new_lean_text:true,actual_kernel_events:[target],endpoint_audits:4,protected_inputs_unchanged:true});
  check("report.object",report.exact_target_object,targetPins.object);check("report.helper",report.helper_receipt_sha256,M.export_pins[gate+"receipt.json"].sha256);
  const ready=D["runtime_ready.json"],layout=D["restoration/runtime_layout_receipt.json"],download=D["restoration/download_receipt.json"];
  fields("runtime_ready",ready,{status:"READY_PINNED_TOOLS_ONLY",lean_sha256:req.runtime.compiler_sha256,checker_sha256:req.runtime.checker_sha256,bundle_sha256:req.runtime.bundle_sha256,manifest_sha256:req.runtime.manifest_sha256,p196_compilations:0,p196_replays:0,records_verified:5145,repository_catalog_outcome:"failure",whole_workflow_catalog_failure_preserved:true,version_output:"Lean (version 4.19.0, x86_64-unknown-linux-gnu, commit 6caaee842e94, Release)"});
  fields("runtime_layout",layout,{status:"EXACT_CANONICAL_RUNTIME_HARDLINKS",original_ready_sha256:M.export_pins["runtime_ready.json"].sha256,manifest_sha256:req.runtime.manifest_sha256,compiler_sha256:req.runtime.compiler_sha256,checker_sha256:req.runtime.checker_sha256,p196_compilations:0,p196_replays:0});
  check("runtime.log_alias",M.raw["runtime_ready.json"],M.raw["restoration/runtime_restoration.log"]);check("restoration_dispatch.empty",M.raw["restoration_dispatch.log"],"");
  check("download.bootstrap_ids",download.completed.map(x=>x.artifact_id),plan.bootstrap.artifact_ids);check("download.runtime_archive",download.completed[0].sha256,ready.artifact_sha256);check("download.p196_compilations",download.p196_compilations,0);
  check("restoration.transport_log",rest.git_blob_transport_log_sha256,M.export_pins["restoration/git_blob_transport_attempts.log"].sha256);
  const dispatch=C["dispatch.json"],auth=C["Root_admission_reservation.json"],ta=C["Root_transport_reservation.json"],claim=D["operation_claim.json"];
  fields("dispatch",dispatch,{operations_commit:a.operations_parent,plan_sha256:M.control_pins["plan.json"].sha256,coordinator_sha256:M.control_pins["run_current_context.py"].sha256,execution_authorized:true,materialization_pending:false});
  for(const [k,v] of Object.entries(dispatch.frozen_control_hashes))check("dispatch.frozen."+k,v,rt.controls[k]?.sha256);
  fields("reservation",auth,{authorized:true,attempt:1,event:"push",branch:a.branch,operations_commit:a.operations_parent,source_compilation_limit:0,accepted_dependency_replay_limit:0,target_kernel_limit:1,fresh_axiom_audit_limit:1,old_scope_reentry:false,automatic_retry:false});
  check("reservation.dispatch",auth.dispatch_sha256,M.control_pins["dispatch.json"].sha256);
  fields("claim",claim,{operations_commit:a.operations_parent,Root_reservation_commit:auth.Root_reservation_commit,plan_sha256:M.control_pins["plan.json"].sha256,authorization_sha256:M.control_pins["Root_admission_reservation.json"].sha256,source_compilations:0,target_kernel_limit:1,fresh_axiom_audit_limit:1,unknown_entry_consumes_attempt:true,old_scope_reentry:false});
  fields("transport_reservation",ta,{authorized:true,producer_limit:1,original_limit:1,observer_limit:1,decoder_limit:1,archive_limit:0,old_scope_reentry:false,candidate_controls_parent:a.operations_parent});
  check("transport.binding_parent",M.binding.expected_context.candidate_controls_parent,a.operations_parent);
  check("transport.binding_reservation",M.binding.expected_context.Root_reservation_commit,auth.Root_reservation_commit);
  check("operations.reviewed_commit",C["independent_operations_review.json"].reviewed_commit,a.operations_parent);
  check("decoder.reviewed_commit",C["independent_decoder_source_review.json"].reviewed_commit,a.operations_parent);
  check("Root_operations.reviewed_commit",C["Root_operations_adoption.json"].reviewed_commit,a.operations_parent);
  check("Root_operations.accepted",C["Root_operations_adoption.json"].operations_accepted,true);
  check("prior_context_authority",inv.partial_Root_authority.commit,"0b748778c156c8e2d34e9bb48d6e87e6c22fd51d");
  check("prior_target_authority",inv.target_byte_authority.commit,"9000b74372a77ff7ac591599d25c8496fe4e26f7");
  return {schema:"p196.independent.actual196_current_context.saved_evidence_checks.v1",rows,summary:{total:rows.length,passed:rows.filter(x=>x.pass).length,failed:rows.filter(x=>!x.pass).length},computed_closure:closure,ordered_axioms:parsed,source_or_proof_executions:0,original_or_decoder_calls:0};
}

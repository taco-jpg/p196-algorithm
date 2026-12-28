function reviewSameObjectAndAxioms(){
 const K="Sparse10805Actual:",L=n=>load(K+n),E=p=>L("export:"+p),D=p=>E(p).data;
 const p=L("plan").data,req=L("requirements").data,inv=L("inventory").data,h=D("official_helper_receipt.json"),r=D("official_report.json"),c=D("compiler_stage/receipt.json"),coordinator=D("coordinator_receipt.json"),runtime=D("runtime_controls.json"),endpointPlan=L("endpoint_plan").data;
 const inputPins={official_receipt:E("official_helper_receipt.json").pin,report:E("official_report.json").pin,compiler_receipt:E("compiler_stage/receipt.json").pin,object:E("compiler_stage/module.olean").pin,source:E("compiler_stage/source.lean.snapshot").pin,fresh_log:E("imported_axiom_audit.log").pin,kernel_log:E("official_kernel_replay.log").pin,endpoint_plan:L("endpoint_plan").pin,inventory:L("inventory").pin};
 const T=eval("("+L("comparison_common_code")+")")(K+"checks:same_object_axioms",inputPins),{eq,yes}=T;
 const pin2=x=>({bytes:x.bytes,sha256:x.sha256}),actual=L("actual_binding").data.actual_environment,source=E("compiler_stage/source.lean.snapshot").pin,object=E("compiler_stage/module.olean").pin;
 const sourcePath=p.project_root+"/"+p.module.replaceAll(".","/")+".lean",objectPath=sourcePath.replace(/\.lean$/,".olean");
 const closure=Object.fromEntries(inv.modules.map(x=>[x.module,{source:x.source.sha256,object:x.object.sha256}]));closure[p.module]={source:source.sha256,object:object.sha256};
 const endpoints=endpointPlan.endpoints.map(x=>x.qualified_name);
 for(const[key,expected]of Object.entries({module:p.module,endpoints,status:"PASS",checker_sha256:req.runtime.checker_sha256,compiler_sha256:req.runtime.compiler_sha256,source_recompile:false,address_space_limit_bytes:p.resources.address_space_bytes,timeout_by_stage:{official_kernel_replay:120,imported_axiom_audit:60}}))eq("official_helper_"+key,h[key],expected);
 eq("helper_stage_order",h.steps.map(x=>x.stage),["official_kernel_replay","imported_axiom_audit"]);
 const auditRelative="official/transport_kernel_verification/SparseCertificate0001/attempt_0001/AxiomAudit.lean";
 const kernelCommand=[p.runtime_root+"/toolchain/p196-checker-4265/bin/lean4checker","--verbose",p.module];
 const auditCommand=[p.runtime_root+"/toolchain/lean-4.19.0-linux/bin/lean","-j1","-s262144","-DwarningAsError=true",p.output_directory+"/"+auditRelative];
 eq("same_object_kernel_command",h.steps[0].command,kernelCommand);eq("fresh_imported_audit_command",h.steps[1].command,auditCommand);
 eq("kernel_returncode",h.steps[0].returncode,0);eq("audit_returncode",h.steps[1].returncode,0);eq("kernel_timeout",h.steps[0].timeout_seconds,120);eq("audit_timeout",h.steps[1].timeout_seconds,60);
 for(const stage of h.steps)yes("actual_stage_elapsed:"+stage.stage,Number.isFinite(stage.seconds)&&stage.seconds>0&&stage.seconds<stage.timeout_seconds);
 eq("kernel_log_identity",h.steps[0].log_sha256,E("official_kernel_replay.log").pin.sha256);eq("fresh_log_identity",h.steps[1].log_sha256,E("imported_axiom_audit.log").pin.sha256);
 eq("official_exact_environment",h.environment,{LEAN_PATH:p.project_root,LEAN_NUM_THREADS:"1",LD_LIBRARY_PATH:p.runtime_root+"/loader_empty:"+p.runtime_root+"/toolchain/lean-4.19.0-linux/lib:"+p.runtime_root+"/toolchain/lean-4.19.0-linux/lib/lean"});
 for(const[name,map]of Object.entries({before:h.before,after:h.after,report:r.closure})){eq("closure_exact_keys:"+name,Object.keys(map).sort(),Object.keys(closure).sort());eq("closure_count:"+name,Object.keys(map).length,23);for(const[module,pair]of Object.entries(closure))eq("same_object_closure_"+name+":"+module,map[module],pair);}
 const expectedPhysical=Object.fromEntries(req.destinations.map(x=>[x.path,pin2(x)]));expectedPhysical[sourcePath]=pin2(source);expectedPhysical[objectPath]=pin2(object);
 eq("official_base_protection_count",Object.keys(expectedPhysical).length,p.official_base_protected_paths);
 const expectedProtections={...expectedPhysical,...Object.fromEntries(Object.entries(runtime.controls).map(([path,pin])=>["@package/"+path,pin2(pin)])),...Object.fromEntries(["runtime_controls.json","actual_context.json","operation_claim.json"].map(path=>["@runtime/"+path,pin2(E(path).pin)]))};
 eq("official_all_protection_count",Object.keys(expectedProtections).length,91);
 for(const[name,map]of Object.entries({before:r.protected_before,after:r.protected_after})){eq("official_protection_exact_keys:"+name,Object.keys(map).sort(),Object.keys(expectedProtections).sort());for(const[path,pin]of Object.entries(expectedProtections))eq("official_protected_"+name+":"+path,map[path],pin);}
 eq("official_report_protected_unchanged",r.protected_unchanged,true);eq("official_report_actual",r.actual,actual);eq("official_report_module",r.module,p.module);eq("official_report_source",r.source,pin2(source));eq("official_report_object",r.object,pin2(object));eq("official_report_compile_receipt",r.compile_receipt,pin2(E("compiler_stage/receipt.json").pin));eq("official_report_helper_receipt",r.helper_receipt,pin2(E("official_helper_receipt.json").pin));
 for(const[key,expected]of Object.entries({status:"ACTUAL_STAGES_SUCCESS_INDEPENDENT_REVIEW_PENDING",source_compilations_in_official_stage:0,kernel_calls:1,fresh_axiom_audit_calls:1,old_import_kernel_replays:0,Root_FULL:false,P196:"UNRESOLVED"}))eq("official_report_"+key,r[key],expected);
 const invoke=D("official_invocation.json");for(const[key,expected]of Object.entries({status:"ENTERED_ONCE_NO_RETRY",actual,compile_receipt:pin2(E("compiler_stage/receipt.json").pin),object:pin2(object),source_compilations:0,planned_kernel_calls:1,planned_fresh_audit_calls:1}))eq("official_invocation_"+key,invoke[key],expected);
 eq("official_stage_claims",D("official_stage_claims.json"),{schema:"p196.sparse_certificate0001.first_compile.official_stage_claims.v1",stages_entered:["official_kernel_replay","imported_axiom_audit"],retries:0});
 eq("fresh_audit_source_exact",E(auditRelative).raw,"import "+p.module+"\n"+endpoints.map(n=>"#print axioms "+n+"\n").join(""));
 const freshLog=E("imported_axiom_audit.log").raw;const matches=[...freshLog.matchAll(/'([^']+)' depends on axioms:\s*\[([^\]]*)\]/g)];
 const axiomRows=matches.map(x=>({endpoint:x[1],axioms:x[2].trim()===""?[]:x[2].split(",").map(s=>s.trim())}));
 eq("fresh_axiom_complete_log_coverage",freshLog.replace(/'([^']+)' depends on axioms:\s*\[([^\]]*)\]/g,"").trim(),"");
 eq("fresh_axiom_ordered_endpoints",axiomRows.map(x=>x.endpoint),endpoints);eq("fresh_axiom_count",axiomRows.length,5);eq("fresh_axiom_unique_endpoints",new Set(axiomRows.map(x=>x.endpoint)).size,5);
 for(const row of axiomRows){yes("fresh_axioms_allowed:"+row.endpoint,row.axioms.every(x=>endpointPlan.axioms_policy.allowed.includes(x)));eq("fresh_axioms_unique:"+row.endpoint,new Set(row.axioms).size,row.axioms.length);yes("fresh_axioms_no_untrusted_reduction:"+row.endpoint,!row.axioms.includes("sorryAx")&&!row.axioms.includes("Lean.ofReduceBool"));}
 eq("official_report_actual_axioms",r.ordered_axiom_rows,axiomRows);
 eq("compiler_and_fresh_log_exact_bytes",E("compiler_stage/compiler.log").raw,freshLog);
 eq("official_nested_fresh_log",E(auditRelative.replace("AxiomAudit.lean","imported_axiom_audit.log")).raw,freshLog);
 eq("official_nested_kernel_log",E(auditRelative.replace("AxiomAudit.lean","official_kernel_replay.log")).raw,E("official_kernel_replay.log").raw);
 eq("official_nested_helper_receipt",E(auditRelative.replace("AxiomAudit.lean","receipt.json")).raw,E("official_helper_receipt.json").raw);
 eq("kernel_saved_log_exact",E("official_kernel_replay.log").raw,"replaying "+p.module+"\n");
 const stdout=E("official_wrapper_stdout.log").raw,nl=stdout.indexOf("\n");eq("official_stdout_helper_summary",JSON.parse(stdout.slice(0,nl)),h);eq("official_stdout_saved_audit_bytes",stdout.slice(nl+1),freshLog+"\n");
 eq("official_dispatch_status",JSON.parse(E("official_wrapper_dispatch.log").raw),{status:r.status,module:p.module});
 for(const[key,expected]of Object.entries({status:"ACTUAL_STAGES_SUCCESS_INDEPENDENT_REVIEW_PENDING",actual,phase:"SAME_OBJECT_KERNEL_AND_FRESH_AXIOM_AUDIT",entered:{restoration:1,source_installation:1,source_compile:1,official_helper:1},source:p.source,official_report:pin2(E("official_report.json").pin),context_FULL_commit:p.current_context_FULL.commit,Root_FULL:false,successful_sparse_certificate_claimed:false,P196:"UNRESOLVED"}))eq("coordinator_"+key,coordinator[key],expected);
 store(K+"actual_axiom_rows",axiomRows);store(K+"actual_complete_closure",closure);store(K+"actual_official_protection_map",expectedProtections);
 return T.finish({ordered_endpoints:endpoints,ordered_actual_axioms:axiomRows,accepted_imports:22,total_closure:23,official_base_protected_paths:50,current_runtime_and_package_protected_paths:41,total_official_protected_paths:91,source_compile_calls:1,same_object_kernel_calls:1,fresh_imported_audit_calls:1,old_import_source_compile_calls:0,old_import_kernel_replay_calls:0,source_body_recompiled_in_official_stage:false,actual_sparse_certificate_witness_supplied:false,P196:"UNRESOLVED"});
}

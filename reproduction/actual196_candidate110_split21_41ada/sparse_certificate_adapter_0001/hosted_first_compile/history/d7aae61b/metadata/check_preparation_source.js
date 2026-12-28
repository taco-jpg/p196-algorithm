function(input, describe) {
  const rows=[];
  const canonical=v=>Array.isArray(v)?v.map(canonical):v&&typeof v==="object"?Object.fromEntries(Object.keys(v).sort().map(k=>[k,canonical(v[k])])):v;
  const equal=(a,b)=>JSON.stringify(canonical(a))===JSON.stringify(canonical(b));
  const compact=v=>{const s=JSON.stringify(v);return s!==undefined&&s.length>600?{json_pin:describe(s),summary:"Exact JSON value retained once in the pinned input artifact."}:v;};
  const check=(id,a,e)=>{rows.push({id,pass:equal(a,e),actual:compact(a),expected:compact(e)});};
  const has=(id,path,fragment)=>check(id,input.files[path].raw.includes(fragment),true);
  const f=input.files,c=input.config;
  const j=p=>JSON.parse(f[p].raw);
  const rq=j("requirements.json"),iv=j("import_inventory.json"),pi=j("plan.json"),tp=j("transport/transport_plan.json"),gate=j("dependency_gate.json"),ep=j("endpoint_plan.json"),bi=j("source_API_binding.json");
  const imp=j("compile_inputs/imports.json"),execution=j("compile_inputs/execution_inputs.json"),ci=j("checkout_payload_index.json"),sc=j("source_materialization_contract.json");
  const dispatch=j("templates/dispatch.json"),ca=j("templates/Root_compile_reservation.json"),ta=j("templates/Root_transport_reservation.json"),ab=j("owned_decoder/actual_binding.template.json");
  for(const [path,v] of Object.entries(f))check("whole_prepared_body:"+path,describe(v.raw),v.pin);
  check("exact_source",f["source/SparseCertificate0001.lean"].pin,c.source);
  check("current_two_direct_imports",c.direct_imports,["P196.FoldedDFAMonitor.Actual196Certificate","P196.FoldedDFAMonitor.NativeEncodingCompleteness.BooleanAssignment"]);
  check("source_prints_to_current_endpoints",[...f["source/SparseCertificate0001.lean"].raw.matchAll(/^#print axioms (.+)$/gm)].map(x=>c.namespace+"."+x[1]),c.endpoints);
  check("source_API_record_pin",f["reference/Root_source_API_review.json"].pin,{bytes:c.Root_source_API.bytes,sha256:c.Root_source_API.sha256,git_blob:c.Root_source_API.git_blob});
  check("source_API_schema_status",[input.sourceAPI.schema,input.sourceAPI.status],[c.Root_source_API.schema,c.Root_source_API.status]);
  for(const [key,value] of Object.entries(bi.required_fields))check("current_source_API_binding:"+key,input.sourceAPI[key],value);
  check("current_dependency_counts",[iv.accepted_dependency_modules,iv.required_dependency_modules,iv.target_closure_modules,iv.modules.length],[21,22,23,22]);
  check("current_pending_exact",iv.pending_full_dependency_modules,c.pending_full_modules);
  check("partial_Root_count",input.partial.accepted_imports.length,21);
  const byModule=new Map(iv.modules.map(m=>[m.module,m]));
  for(const row of input.partial.accepted_imports){
    const m=byModule.get(row.module);
    check("unchanged_accepted_source_object:"+row.module,m&&{source:m.source,object:m.object,restoration:m.restoration,basis:m.basis},{source:row.source,object:row.object,restoration:row.restoration,basis:row.basis});
    check("accepted_state:"+row.module,m&&m.acceptance_state,"ACCEPTED_BY_ROOT_PARTIAL_IMPORT_ADOPTION");
  }
  const target=byModule.get(c.required_target_context.module);
  check("missing_FULL_target_bytes",{source:target.source,object:target.object},{source:c.required_target_context.source,object:c.required_target_context.object});
  check("missing_FULL_target_status",target.acceptance_state,"BYTE_CUSTODY_ACCEPTED_CURRENT_CONTEXT_FULL_PENDING");
  check("requirements_current_closure",[rq.target_reachable_closure,rq.target_closure,rq.required_dependencies,rq.context_modules],[23,23,22,22]);
  check("historical_context_count_preserved",rq.restored_actual196_reachable_closure,21);
  check("Sparse_all_imports_reachable",iv.modules.every(m=>m.target_reachable===true),true);
  check("distinct_import_names",new Set(iv.modules.map(m=>m.module)).size,22);
  check("restoration_counts",[rq.required_paths,rq.distinct_payloads,rq.destinations.length,Object.keys(rq.contents).length],[48,48,48,48]);
  check("restoration_byte_totals",[rq.destinations.reduce((s,x)=>s+x.bytes,0),Object.values(rq.contents).reduce((s,x)=>s+x.bytes,0)],[rq.required_bytes,rq.unique_bytes]);
  const dest=new Map(rq.destinations.map(x=>[x.path,x]));
  for(const d of rq.destinations){const v=rq.contents[d.content_key];check("destination_content:"+d.path,v&&{bytes:v.bytes,sha256:v.sha256},{bytes:d.bytes,sha256:d.sha256});}
  const expectedImportRows=iv.modules.flatMap(m=>[{path:m.source_path,bytes:m.source.bytes,sha256:m.source.sha256},{path:m.object_path,bytes:m.object.bytes,sha256:m.object.sha256}]);
  check("exact44_import_protections",imp.protected_files,expectedImportRows);
  check("exact48_execution_protections",execution.protected_files,rq.destinations.map(r=>({path:r.path,bytes:r.bytes,sha256:r.sha256})));
  check("plan_protection_counts",[pi.restoration_paths,pi.restoration_bodies,pi.import_source_object_paths,pi.compiler_protected_paths,pi.official_base_protected_paths],[48,48,44,49,50]);
  check("project_input_count",rq.destinations.filter(d=>d.path.startsWith(c.project+"/")).length,46);
  check("checkout_counts",[ci.entry_count,ci.entries.length,ci.total_payload_bytes,ci.maximum_payload_bytes],[25,25,595531,218799]);
  check("checkout_payload_tree",ci.git_tree,"3e9d36fc3179105a53df067bb692884af1131746");
  check("checkout_origin_requirements",ci.origin_requirements,f["requirements.json"].pin);
  for(const row of ci.entries){
    const alias=input.checkout.find(a=>a.path==="checkout_payloads/"+row.sha256);
    check("checkout_alias:"+row.sha256,alias&&{bytes:alias.bytes,sha256:alias.sha256,git_blob:alias.git_blob},{bytes:row.bytes,sha256:row.sha256,git_blob:row.git_blob});
  }
  check("exact_two_bootstraps",rq.artifacts.map(a=>({id:a.artifact_id,bytes:a.bytes,sha:a.sha256})),[
    {id:17786433755,bytes:563141676,sha:"5cdf271567c740aad0702542c340688ae79bd38a5b27a5ec5903d9d1a5fc40d8"},
    {id:17789011542,bytes:107088734,sha:"65b9c0f2f9bc5cd53844e8cdccab90b62ddf778013805fa5055e98824d8f3949"}]);
  check("pending_gate_before_effects",[gate.execution_ready,gate.pending_full_dependency_modules,gate.status],[false,c.pending_full_modules,"PENDING_GENUINE_ROOT_ACTUAL196_CURRENT_CONTEXT_FULL"]);
  check("pending_FULL_locator_values",Object.values(gate.current_context_FULL).every(v=>v===null),true);
  check("old_context_substitution",gate.historical_context_substitution_allowed,false);
  check("new_immutable_finalization",gate.finalization_requires_new_immutable_child,true);
  check("source_materialization_counts",[sc.protected_before_source_paths,sc.protected_after_source_paths,sc.old_source_rewrites,sc.old_import_builds],[48,49,0,0]);
  check("source_materialization_gate",sc.gate_helper,f["require_dependency_FULL.py"].pin);
  check("source_materialization_control",sc.protected_inputs,f["compile_inputs/execution_inputs.json"].pin);
  check("resources",pi.resources,{compile_seconds:120,same_object_kernel_seconds:120,fresh_axiom_audit_seconds:60,address_space_bytes:8589934592,threads:1,stack_kib:262144,warnings_fatal:true});
  check("endpoint_contract_names",ep.endpoints.map(x=>x.qualified_name),c.endpoints);
  check("ordered_plan_endpoints",pi.endpoints,c.endpoints);
  for(const [p,pin] of Object.entries(pi.frozen_controls))check("frozen_control:"+p,pin,f[p].pin);
  check("frozen_dispatch_control_hashes",dispatch.controls_sha256,Object.fromEntries(Object.entries(pi.frozen_controls).map(([p,pin])=>[p,pin.sha256])));
  check("pending_dispatch_reviews",Object.values(dispatch.review_records).every(p=>Object.values(p).every(v=>v===null)),true);
  check("pending_compile_authorization",[ca.authorized,ca.status,ca.Root_reservation_commit,ca.candidate_controls_parent],[false,"TEMPLATE_NOT_RESERVED",null,null]);
  check("pending_transport_authorization",[ta.authorized,ta.status,ta.Root_reservation_commit,ta.candidate_controls_parent],[false,"TEMPLATE_NOT_RESERVED",null,null]);
  check("pending_decoder_scope",[ab.status,ab.original.bytes,ab.actual_environment.candidate_sha,ab.provider_job_id,ab.gate.headers_observed],["INERT_TEMPLATE_NOT_READY_FOR_DECODE",null,null,null,0]);
  check("transport_expected_paths",[tp.expected_output_paths.length,tp.expected_output_paths], [35,c.expected_output_paths]);
  check("transport_expected_paths_unique_order",tp.expected_output_paths,[...new Set(tp.expected_output_paths)].sort());
  check("transport_pending_FULL",[tp.current_context_FULL.bytes,tp.current_context_FULL.sha256,tp.current_context_FULL_commit,tp.execution_ready],[null,null,null,false]);
  for(const [key,path] of Object.entries({producer:"transport/emit_owned_directory.py",decoder:"transport/decode_owned_directory.js",coordinator:"run_first_compile.py",compile_plan:"plan.json",import_inventory:"import_inventory.json",dependency_gate:"dependency_gate.json",Root_source_API:"reference/Root_source_API_review.json",partial_import_adoption:"reference/Root_partial_import_adoption.json"}))
    check("transport_control:"+key,tp[key],{path:c.future_package+"/"+path,...f[path].pin});
  check("transport_limits",tp.limits,{directory_bytes:67108864,virtual_inventory_bytes:1048576,total_transport_raw_bytes:68157440,file_bytes:16777216,directory_files:128,directory_entries:256,path_bytes:512,error_records:128,chunk_bytes:3072,record_bytes:8192,chunk_record_bytes:4608,protocol_bytes:117440512,original_bytes:134217728,chunk_frames:22315,metadata_frames:261});
  check("intake_transport_binding",j("original_intake_contract.json").transport_plan,f["transport/transport_plan.json"].pin);
  check("intake_current_limits",j("original_intake_contract.json").limits,{original_requests:1,bounded_observer_invocations:1,observer_headers:2,observer_header_bytes:8192,decoder_invocations:1,archive_requests:0,automatic_retry:false});
  const authRefs=[["templates/Root_compile_reservation.json","plan_sha256","plan.json"],["templates/Root_transport_reservation.json","transport_plan_sha256","transport/transport_plan.json"],["templates/Root_transport_reservation.json","compile_plan_sha256","plan.json"],["templates/Root_transport_reservation.json","import_inventory_sha256","import_inventory.json"],["templates/dispatch.json","coordinator_sha256","run_first_compile.py"],["templates/dispatch.json","plan_sha256","plan.json"]];
  for(const [path,key,targetPath] of authRefs)check("template_pin:"+path+":"+key,j(path)[key],f[targetPath].pin.sha256);
  for(const [key,path] of Object.entries({transport_plan_sha256:"transport/transport_plan.json",compile_plan_sha256:"plan.json",producer_sha256:"transport/emit_owned_directory.py",decoder_sha256:"transport/decode_owned_directory.js",coordinator_sha256:"run_first_compile.py",import_inventory_sha256:"import_inventory.json",dependency_gate_sha256:"dependency_gate.json"}))check("decoder_binding_pin:"+key,ab.expected_context[key],f[path].pin.sha256);
  for(const path of ["restore_inputs.py","install_new_source.py","compile_new_module.py","official/run_same_object.py","run_first_compile.py"])has("gate_helper_pin:"+path,path,f["require_dependency_FULL.py"].pin.sha256);
  has("restorer_requirement_pin","restore_inputs.py",f["requirements.json"].pin.sha256);
  has("restorer_checkout_pin","restore_inputs.py",f["checkout_payload_index.json"].pin.sha256);
  has("installer_contract_pin","install_new_source.py",f["source_materialization_contract.json"].pin.sha256);
  has("official_requirements_pin","official/run_same_object.py",f["requirements.json"].pin.sha256);
  has("official_inventory_pin","official/run_same_object.py",f["import_inventory.json"].pin.sha256);
  has("official_helper_pin","official/run_same_object.py",f["official/replay_owned_module.py"].pin.sha256);
  has("official_compile_pin","official/run_same_object.py",f["compile_new_module.py"].pin.sha256);
  has("coordinator_plan_pin","run_first_compile.py",f["plan.json"].pin.sha256);
  has("workflow_transport_pin","workflow.yml.draft",f["transport/transport_plan.json"].pin.sha256);
  const co=f["run_first_compile.py"].raw;
  check("coordinator_gate_precedes_runtime_creation",co.indexOf('admission = gate.verify(PACKAGE, "before_restoration")')<co.indexOf("ROOT.mkdir(); OUT.mkdir()"),true);
  has("coordinator_pending_guard","run_first_compile.py",'plan["execution_ready"] is True and plan["pending_full_dependency_modules"] == []');
  has("coordinator_actual_sole_parent","run_first_compile.py",'parent == auth["candidate_controls_parent"]');
  has("coordinator_top_level_reviewed_commit","run_first_compile.py",'review["reviewed_commit"] == auth["candidate_controls_parent"]');
  has("coordinator_no_retry","run_first_compile.py",'"ENTERED_ONCE_NO_RETRY"');
  has("installer_preserve_execute_bits","install_new_source.py",'p.chmod(p.stat().st_mode & 0o555)');
  has("compiler_no_old_import_build","compile_new_module.py",'"old_import_build":False');
  has("compiler_exact120","compile_new_module.py",'if args.seconds!=120:');
  has("compiler_exact_stack","compile_new_module.py",'if args.stack_kib!=262144:');
  has("compiler_fatal_warnings","compile_new_module.py",'"-DwarningAsError=true"');
  has("compiler_memory_bound","compile_new_module.py","resource.setrlimit(resource.RLIMIT_AS,(8*1024**3,8*1024**3))");
  has("official_same_installed_object","official/run_same_object.py",'checked(source.with_suffix(".olean"), obj_pin)');
  has("official_full_closure","official/run_same_object.py","helper.closure(MODULE) == expected_closure");
  has("official_ordered_stages","official/run_same_object.py",'expected = ["official_kernel_replay", "imported_axiom_audit"]');
  has("official_single_current_target","official/run_same_object.py","helper.TARGETS = {NAME:");
  has("official_namespaced_target","official/run_same_object.py",'helper.NS = "P196.FoldedDFAMonitor."');
  has("official_actual_fresh_audit","official/run_same_object.py",'_audit((OUT / "imported_axiom_audit.log").read_bytes(), names)');
  has("official_strict_no_extra_print","official/run_same_object.py",'need(order == endpoints, "Fresh axiom audit does not cover the exact ordered endpoints")');
  has("official_no_automatic_FULL","official/run_same_object.py",'"Root_FULL": False');
  has("producer_readonly_path_guard","transport/emit_owned_directory.py","os.O_NOFOLLOW");
  has("producer_exact_new_scope","transport/emit_owned_directory.py",c.protocol);
  has("producer_pending_guard","transport/emit_owned_directory.py",'gate["execution_ready"] is True and gate["pending_full_dependency_modules"] == []');
  has("producer_no_proof_inference","transport/emit_owned_directory.py",'"proof_status_not_inferred": True');
  has("decoder_two_arguments","transport/decode_owned_directory.js","function decodeSparseCertificate0001FirstCompileDiagnostics(log,binding)");
  has("decoder_whole_identity_before_frame_parse","transport/decode_owned_directory.js","Whole original identity must match before any frame observation");
  has("decoder_root_reservation","transport/decode_owned_directory.js","binding.gate.Root_decoder_reservation_commit");
  has("decoder_exact_pending_transport_status","transport/decode_owned_directory.js","proof_status_not_inferred===true");
  has("workflow_exact_branch","workflow.yml.draft","branches: ["+c.branch+"]");
  has("workflow_exact_job","workflow.yml.draft","  "+c.job+":");
  has("workflow_external_auth_pending","workflow.yml.draft","__ROOT_CURRENT_COMPILE_RESERVATION_SHA256_PENDING__");
  check("workflow_always_steps",(f["workflow.yml.draft"].raw.match(/if: always\(\)/g)||[]).length,2);
  has("workflow_whole_staging_hold","workflow.yml.draft",c.staging);
  has("workflow_owned_output_hold","workflow.yml.draft",c.output);
  for(const d of input.derivations){
    const donor=input.donors[d.path].raw;check("derivative_donor_pin:"+d.path,describe(donor),d.donor);
    let raw=donor,allCounts=true;
    for(const op of d.operations){const n=raw.split(op.old).length-1;if(n!==op.count){allCounts=false;break;}raw=raw.split(op.old).join(op.new);}
    check("derivative_literal_counts:"+d.path,allCounts,true);
    check("derivative_forward_whole:"+d.path,describe(raw),f[d.path].pin);
    let inverse=f[d.path].raw,good=true;
    for(const op of d.operations.slice().reverse()){
      for(const off of op.after_offsets_utf16.slice().reverse()){
        if(inverse.slice(off,off+op.new.length)!==op.new){good=false;break;}
        inverse=inverse.slice(0,off)+op.old+inverse.slice(off+op.new.length);
      }
      if(!good)break;
    }
    check("derivative_inverse_whole:"+d.path,{good,pin:describe(inverse)},{good:true,pin:d.donor});
  }
  check("reused_strict_audit_parser_exact",f["official/run_same_object.py"].raw.includes(input.auditParser.raw),true);
  check("draft_programs_unexecuted",c.actual_calls,0);
  check("draft_no_activation",[pi.execution_ready,pi.execution_authorized,pi.source_only],[false,false,true]);
  check("materialization_single_pending_dependency",j("materialization_draft.json").current_imports,{accepted:21,required:22,target_closure:23,pending_modules:c.pending_full_modules});
  check("no_workflow_in_active_tree",Object.keys(f).some(p=>p.startsWith(".github/")),false);
  return {schema:"p196.sparse_certificate0001.first_compile.static_preparation_checks.v1",status:rows.every(r=>r.pass)?"PASS_CURRENT_INERT_PREPARATION_BINDINGS":"FINDING_IN_PREPARATION_BINDINGS",scope:"Current source/control/text derivatives only; no subject execution and no accepted proof replay.",comparisons:rows.length,successful:rows.filter(r=>r.pass).length,failed:rows.filter(r=>!r.pass).length,rows,subject_calls:0};
}

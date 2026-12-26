function freezeNative15Proposal(H,assembled,built,facts,sourceBinding,oldBinding,simulation,author,baseline,additions) {
  const cache=new Map(),P=raw=>{if(!cache.has(raw))cache.set(raw,H.pinText(raw));return cache.get(raw);};
  const S=x=>JSON.stringify(x,null,2)+"\n",checks=[];
  const ok=(v,n)=>{if(!v)throw Error(n);checks.push(n);};
  const files=Object.assign({},assembled.files);
  for(const[path,raw]of Object.entries(additions)) {
    ok(typeof raw==="string","Exact final text supplied: "+path);
    ok(!Object.hasOwn(files,path)||files[path]===raw,"No final payload collision: "+path);
    files[path]=raw;
  }
  ok(files["AUTHOR_CHECKS.json"]===author.raw&&P(author.raw).git_blob==="8efa6ee162f77f71343573656de447607e7e4028","Exact completed author1980 report retained");
  ok(files["PREPARED_CONTROL.json"]===simulation.raw,"Exact310754-byte prepared control retained");
  ok(P(files[facts.driver]).sha256===simulation.files[facts.driver].sha256,"Driver and prepared control identity match");
  for(const path of["successor_gate.py","consumer_runtime_hydrate.py","lean_source.py","accepted_context_binding.py","source_authority_binding.py"])
    ok(P(files[path]).sha256===simulation.files[path].sha256,"Prepared helper identity: "+path);
  const pins={};
  for(const path of Object.keys(files).sort()) {
    ok(!path.startsWith("/")&&!path.split("/").some(x=>!x||x==="."||x==="..")&&!path.includes("\\"),"Safe final path: "+path);
    pins[path]=P(files[path]);
  }
  const manifest={schema:"p196-q5-whole-parent-fifteen-payload-v1",
    branch:facts.branch,scope:built.input.scope,prepared_control:simulation.pin,
    source_authority:P(files["SOURCE_AUTHORITIES.json"]),accepted_context_authority:P(files["ACCEPTED_CONTEXTS.json"]),
    files:Object.assign({},pins)};
  const manifestRaw=S(manifest),manifestPin=P(manifestRaw);
  files["payload_manifest.json"]=manifestRaw;pins["payload_manifest.json"]=manifestPin;
  const workflow=files["workflow.template.yml"].replace("__PAYLOAD_MANIFEST_SHA256__",manifestPin.sha256)
    .replaceAll("__PREPARED_CONTROL_SHA256__",simulation.pin.sha256);
  ok(!workflow.includes("__PAYLOAD_MANIFEST_SHA256__")&&!workflow.includes("__PREPARED_CONTROL_SHA256__"),"Workflow exact substitutions resolved");
  ok(workflow.split(manifestPin.sha256).length-1===1&&workflow.split(simulation.pin.sha256).length-1===3,"Exact rendered manifest/control hash occurrences");
  ok(Object.keys(manifest.files).length+1===Object.keys(files).length,"Manifest excludes only itself");
  const tree=H.computeGitTrees(pins);
  ok(tree.root.length===40,"Full actual payload tree computed");
  for(const[path,raw]of Object.entries(files)) {
    ok(JSON.stringify(P(raw))===JSON.stringify(pins[path]),"Final exact payload identity: "+path);
  }
  const original=JSON.parse(files["validation/original_contexts_report.json"]);
  const originalSource=JSON.parse(files["validation/source_authorities_report.json"]);
  const proposal={
    schema:"p196-r91-whole-parent-fifteen-complete-inactive-proposal-v1",
    status:"READY_FOR_INDEPENDENT_CONTROLLER_REVIEW_NO_NATIVE",
    repository:"taco-jpg/p196-algorithm",directory:facts.directory,branch:facts.branch,
    workflow_path:facts.workflow_path,driver:facts.driver,preparer:facts.preparer,scope:built.input.scope,
    files:Object.fromEntries(Object.keys(files).sort().map(path=>[path,{content:files[path],...pins[path]}])),
    expected_prepared_control:simulation.pin,manifest:manifestPin,
    workflow:{path:facts.workflow_path,content:workflow,...P(workflow)},
    computed_payload_tree:tree.root,computed_trees:tree.trees,payload_file_count:Object.keys(files).length,
    author_checks:{...author.pin,count:author.report.check_count,independent:false},
    author_program:P(files["AUTHOR_CHECKS.js"]),
    final_freeze_checks:{status:"PASS",count:checks.length,checks},
    source_authorities:{spec:sourceBinding.pin,modules:15,full_endpoints:19,independent_review_records:18,
      exact_source_report:P(files["validation/source_authorities_report.json"]),source_checks:originalSource.check_count,
      historical_q4_gap:sourceBinding.spec.historical_review_gap},
    source_inventory:sourceBinding.spec.modules.map((item,index)=>({module:item.module,source:item.source,audit:item.audit,
      packet:item.packet,endpoints:item.canonical_row.endpoints,full_count:sourceBinding.spec.endpoint_counts[index],
      current_review_chain:item.reviews.map(r=>r.pin)})),
    accepted_imports:{spec:oldBinding.pin,semantic_order:oldBinding.object.semantic_order,semantic_old_count:43,
      raw_original_text_members:216,approved_material_descriptors:91,original_context_count:7,
      original_contexts:original.original_context_groups,validation_only_modules:oldBinding.object.validation_only_source_modules,
      original_context_report:P(files["validation/original_contexts_report.json"]),original_context_checks:1652,
      current_old_native_processes:0,actual_old_binary_bodies_read_by_author:false,
      hosted_actual_material_byte_validation_required:true},
    baseline:{blob:facts.baseline,...P(baseline.raw)},baseline_payload_tree:JSON.parse(baseline.raw).computed_payload_tree,
    baseline_retained_files:168,baseline_retention_map:P(files["BASELINE_RETENTION.json"]),
    reversible_control_recipes:assembled.recipes.length,controller_delta:P(files["CONTROLLER_DELTA.json"]),
    new_data_helpers:{accepted_contexts:P(files["accepted_context_binding.py"]),source_authorities:P(files["source_authority_binding.py"])},
    native_invariants:{accepted_successor_helper:author.report.engine,run_stage_function_including_terminal_lf:author.report.run_stage,
      driver_three_stage_call_span:author.report.native_span,runtime_hydrator:P(files["consumer_runtime_hydrate.py"]),
      source_policy:P(files["lean_source.py"]),runtime_artifact:17786433755,memory_bytes:8589934592,
      cpu_seconds:1200,wall_seconds:1200,threads:1,warning_as_error:true,workflow_minutes:210},
    deterministic_preparation:{method:simulation.simulation.method,prepared_files:397,prepared_control:simulation.pin,
      old_materials:91,old_objects:43,old_traces:5,complete_project_sources:58,
      actual_binary_bodies_read:false,Python_executed:false,generated_preparer_executed:false},
    original_evidence_export:{literal_allowlist_members:242,raw_budget:24*1024*1024,console_budget:36*1024*1024,
      old_source_object_bodies_exported:false,text_before_new_objects:true,
      bounded_console_can_omit_late_new_objects:true,complete_uploaded_original_archive_authoritative:true},
    reproduction:{program:P(files["reproduction/reproduce.js"]),node_entrypoint:P(files["REPRODUCE.mjs"]),
      prepared_control_file:"PREPARED_CONTROL.json",all_input_bodies_contained_in_payload:true,
      optional_original_text_revalidation:true,Python_or_native_execution:false},
    controller_author:"verification_route",independent_controller_review_required:true,independent_controller_review:null,
    activation_and_original_custody_owner:"Root",candidate:null,proposed_primary_parent:facts.suggested_primary,
    primary_is_suggestion_root_fresh_binding_required:true,proposed_additional_commit_parents:[],
    branch_created:false,workflow_installed:false,activated:false,native_executions:0,old_native_executions:0,
    python_executed:false,ast_executed:false,generated_preparer_executed:false,
    provider_proof_archives_acquired:0,provider_log_acquisitions:0,ref_mutations:0,
    limitations:[
      "Static JavaScript text/data review and deterministic preparation projection only; independent review and actual original native outcomes remain pending.",
      "The exact Python helper port is authored and statically inspected, but Python and its AST were not executed in the offline environment.",
      "Original43 objects remain descriptor-bound in this proposal; the actual hosted preparer must fetch/hash their immutable bytes and all source/trace bytes before new execution.",
      "Prior local source diagnostics are not substituted for canonical receipt acceptance.",
      "Keep independent review/publication metadata outside this exact strict payload directory.",
      "The complete uploaded original artifact is authoritative when bounded console export omits late new objects."
    ]};
  const raw=S(proposal),pin=P(raw);
  return{proposal,raw,pin,summary:{scope:proposal.scope,payload_files:proposal.payload_file_count,payload_tree:tree.root,
    tree_count:Object.keys(tree.trees).length,author_checks:author.report.check_count,freeze_checks:checks.length,
    prepared_control:simulation.pin,manifest:manifestPin,workflow:P(workflow),recipes:assembled.recipes.length}};
}

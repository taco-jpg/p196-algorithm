function reviewExistingCacheCopy(I,H){
 const rows=[];function stable(x){if(Array.isArray(x))return x.map(stable);if(x&&typeof x==="object")return Object.fromEntries(Object.keys(x).sort().map(k=>[k,stable(x[k])]));return x;}
 function compact(x){const t=JSON.stringify(x);return t&&t.length>500?{serialized_utf8:H.pinText(t)}:x;}
 function eq(id,a,e){rows.push({id,pass:JSON.stringify(stable(a))===JSON.stringify(stable(e)),actual:compact(a),expected:compact(e)});}
 function yes(id,p){eq(id,!!p,true);}
 const p=I.plan,req=I.request,cur=I.current_request,root=I.Root_context,loc=I.locator,auth=I.authorization,s=I.script,w=I.workflow,a=I.prior,actualSource=I.target_source_pin;
 const job=I.jobs.jobs.find(x=>x.id===161539039046),run=I.runs.workflow_runs.find(x=>x.id===52237480084);
 const checks=I.author_checks,fields={
  status:"INERT_COPY_ONLY_SOURCE_PREPARATION_NO_EXECUTION",target_module:p.target.module,target_source_bytes:actualSource.bytes,target_source_git:actualSource.git_blob,target_source_sha256:actualSource.sha256,
  historical_accepted_module_key:a.phases.kernel_replay.accepted_module_keys[p.target.module],actual_object_bytes:null,actual_object_sha256:null,actual_object_git:null,
  existing_main_commit:p.source_parent,existing_verify_run:job.run_id,existing_verify_job:job.id,existing_verify_attempt:job.run_attempt,existing_verify_status:job.status,existing_verify_conclusion:job.conclusion,
  existing_cache_save_step:job.steps.find(x=>x.number===8).number,existing_cache_save_step_conclusion:job.steps.find(x=>x.number===8).conclusion,
  cache_key:p.cache_key,cache_key_is_derived:p.cache_key_origin.key_is_derived_from_frozen_expression_and_exact_single_file,current_cache_presence:loc.cache_metadata_query.cache_present_now,current_cache_id:loc.cache_metadata_query.cache_id,current_cache_container_bytes:loc.cache_metadata_query.cache_size_bytes,
  connector_cache_listing_supported:loc.cache_metadata_query.provider_cache_response_obtained,designated_main_owner:loc.designated_main_owner.name,custodian_possession_confirmed:false,coordination_request_sent:false,
  accepted_sparse_import_count:root.accepted_import_count,required_sparse_import_count:root.required_import_count,Root_partial_import_adoption:p.current_sparse_accepted_imports.commit,exact_context_source_count:p.context_sources.length,Actual_transitive_project_context_count:p.actual_transitive_context.length,
  separate_BooleanAssignment_already_adopted:root.accepted_imports.some(x=>x.module===p.separate_sparse_import_already_adopted),
  export_program_bytes:I.script_pin.bytes,export_program_git:I.script_pin.git_blob,export_program_sha256:I.script_pin.sha256,copy_plan_sha256:I.plan_pin.sha256,workflow_sha256:I.workflow_pin.sha256,
  workflow_installed:false,Root_reservation_unbound:auth.authorized===false&&auth.Root_reservation_commit===null,activation_authorized:auth.authorized,proposed_branch:p.proposed_branch,
  exact_cache_hit_required:p.cache_key_origin.restore_exact_only,prefix_fallback_permitted:p.scope.prefix_cache_fallback,cache_restore_limit:auth.cache_restore_limit,collector_limit:auth.collector_limit,
  target_object_cap:p.bounds.target_olean_bytes,export_cap:p.bounds.expected_export_upper_bound_bytes,aggregate_input_cap:p.bounds.input_bytes_total,outer_job_minutes:p.bounds.job_minutes,
  runtime_or_Std_admission_claimed:false,proof_or_object_acceptance_claimed:false,independent_source_review_complete:false,
  program_parser_invocations:I.handoff.subject_calls.program_parser,program_execution_invocations:I.handoff.subject_calls.program_execution,compiler_invocations:I.handoff.subject_calls.compiler,kernel_invocations:I.handoff.subject_calls.kernel,
  original_requests:I.handoff.subject_calls.original,archive_requests:I.handoff.subject_calls.archive,cache_restores:I.handoff.subject_calls.cache_restore,ref_mutations:I.handoff.subject_calls.ref_mutation,
  prior_scopes_reentered:auth.prior_scope_reentry_permitted?1:0,exact_metadata_and_static_author_checks:checks.count,P196:"UNRESOLVED",
  reviewed_commit:I.config.commit,reviewed_tree:I.config.tree,reviewed_owned_tree:I.config.owned_tree,reviewed_parent:I.config.parent,reviewed_prefix:I.config.prefix
 };
 eq("typed_field_count",Object.keys(fields).length,68);eq("required_field_count",cur.required_field_count,68);
 for(const[k,v]of Object.entries(fields))eq("current_field/"+k,cur.required_reviewed_fields[k],v);
 for(const[k,v]of Object.entries(req.required_fields))eq("main_companion_field/"+k,cur.required_reviewed_fields[k],v);
 eq("main_author_field_count",Object.keys(req.required_fields).length,63);eq("required_verdict",cur.required_review_status,"PASS_ACTUAL196_CERTIFICATE_EXISTING_CACHE_COPY_SOURCE_ONLY");
 eq("review_container",cur.required_field_container,"reviewed_fields");
 eq("publication_subject",cur.subject,I.config_subject);
 eq("root_context_status",root.status,"PASS_EIGHT_EXACT_EXISTING_IMPORT_CONTEXT_JOINS_ACTUAL_OBJECT_UNRESOLVED");
 eq("root_context_missing",root.missing_import,p.target.module);eq("root_target_source",root.missing_import_source,actualSource);eq("root_missing_object",root.missing_object,null);eq("root_closure_ready",root.complete_closure_ready,false);
 eq("plan_target_source",p.target.source,actualSource);eq("historical_target_source",a.source_modules_sha256[p.target.module],actualSource.sha256);
 eq("historical_acceptance_status",a.status,"passed");eq("historical_kernel_status",a.phases.kernel_replay.status,"passed");
 eq("historical_verifier_identity",a.verification_script_sha256,I.verifier_pin.sha256);
 eq("historical_verifier_alias",p.target.historical_verifier_equals_current.pin,I.verifier_pin);
 yes("historical_toolchain_text",I.toolchain_raw.trim()===a.toolchain);
 eq("historical_source_identity",p.target.historical_receipt.sha256,I.prior_pin.sha256);
 eq("toolchain_pin",p.toolchain_source,I.toolchain_pin);
 eq("existing_root_pin",p.current_sparse_accepted_imports.record,I.Root_context_pin);
 eq("source_count",p.context_sources.length,22);eq("source_module_unique",new Set(p.context_sources.map(x=>x.module)).size,22);
 eq("transitive_count",p.actual_transitive_context.length,20);eq("transitive_unique",new Set(p.actual_transitive_context.map(x=>x.module)).size,20);
 const rootMap=Object.fromEntries(root.accepted_imports.map(x=>[x.module,x])),sourceMap=Object.fromEntries(p.context_sources.map(x=>[x.module,x]));
 for(const row of p.context_sources){
  eq("source_path/"+row.module,row.source_path,"lean/"+row.module.replaceAll(".","/")+".lean");
  eq("main_saved_source/"+row.module,I.checkImages.source_modules_sha256[row.module],row.source.sha256);
  eq("context_source/"+row.module,row.source,row.module===p.target.module?actualSource:rootMap[row.module].source);
 }
 eq("context_set",[...new Set(p.context_sources.map(x=>x.module))].sort(),[...root.accepted_imports.map(x=>x.module),p.target.module].sort());
 eq("transitive_set",p.actual_transitive_context.map(x=>x.module).sort(),root.accepted_imports.filter(x=>x.module!==p.separate_sparse_import_already_adopted).map(x=>x.module).sort());
 for(const row of p.actual_transitive_context){
  eq("transitive_source/"+row.module,row.source,rootMap[row.module].source);
  eq("transitive_object/"+row.module,{bytes:row.object.bytes,sha256:row.object.sha256},rootMap[row.module].object);
  eq("transitive_object_path/"+row.module,row.object.path,"lean/.lake/build/lib/lean/"+row.module.replaceAll(".","/")+".olean");
  eq("transitive_source_path/"+row.module,row.source_path,sourceMap[row.module].source_path);
  yes("transitive_object_bound/"+row.module,row.object.bytes<=16*1024*1024);
  for(const x of row.context_sidecars)yes("sidecar_path/"+x.cache_path,x.cache_path.startsWith("lean/.lake/build/lib/lean/"+row.module.replaceAll(".","/")+".")&&!x.cache_path.split("/").includes("..")&&x.bytes<=1024*1024);
 }
 eq("saved_main_receipt_status",I.checkImages.status,"passed");
 eq("saved_main_receipt_is_historical",I.checkImages.source_commit,loc.existing_saved_receipt.source_commit);
 eq("run_id",run.id,52237480084);eq("run_head",run.head_sha,p.source_parent);eq("run_event",run.event,"push");eq("run_branch",run.head_branch,"main");eq("run_status",run.status,"completed");eq("run_conclusion",run.conclusion,"success");
 eq("job_head",job.head_sha,p.source_parent);eq("job_run",job.run_id,run.id);eq("job_attempt",job.run_attempt,1);
 eq("cache_step_action",job.steps.find(x=>x.number===8).name,"Save built modules (also after a failure or timeout, so progress is kept)");
 eq("cache_no_fallback",p.cache_key_origin.fallback_keys,[]);
 eq("cache_current_status",p.cache_key_origin.current_cache_availability,"UNCONFIRMED_CONNECTOR_CACHE_LIST_ENDPOINT_UNSUPPORTED");
 eq("toolchain_current_key_digest",loc.cache_key.inner_sha256,I.toolchain_pin.sha256);
 eq("exact_derived_key",p.cache_key,"lake-"+loc.cache_key.hashFiles_single_file_digest+"-"+p.source_parent+"-"+job.run_id+"-"+job.run_attempt);
 yes("source_workflow_key_expression",I.main_workflow.includes("key: lake-"+"\u0024{{ hashFiles('lean/lean-toolchain') }}-"+"\u0024{{ github.sha }}-"+"\u0024{{ github.run_id }}-"+"\u0024{{ github.run_attempt }}"));
 eq("plan_exporter",p.export_program,I.script_pin);
 eq("workflow_bound_plan",(w.match(/P196_COPY_PLAN_SHA256: ([a-f0-9]{64})/)||[])[1],I.plan_pin.sha256);
 yes("workflow_exact_branch",w.includes("      - "+p.proposed_branch));
 yes("workflow_exact_key",w.includes("          key: "+p.cache_key+"\n"));
 eq("restore_action_count",(w.match(/uses: actions\/cache\/restore@v4/g)||[]).length,1);
 eq("cache_save_action_count",(w.match(/uses: actions\/cache\/save/g)||[]).length,0);
 eq("fallback_restore_keys_count",(w.match(/restore-keys:/g)||[]).length,0);
 eq("python_phase_count",(w.match(/python3 /g)||[]).length,2);
 yes("workflow_fail_on_miss",w.includes("fail-on-cache-miss: true"));
 yes("workflow_always_artifact",w.includes("if: always()")&&w.includes("actions/upload-artifact@v4"));
 yes("workflow_read_permissions",w.includes("permissions:\n  contents: read"));
 yes("workflow_concurrency_not_cancel",w.includes("cancel-in-progress: false"));
 yes("workflow_outer_bound",w.includes("timeout-minutes: 20"));
 yes("workflow_root_gate_precedes_restore",w.indexOf("Require separately published Root copy-only reservation")<w.indexOf("uses: actions/cache/restore@v4"));
 yes("workflow_collector_after_restore",w.indexOf("uses: actions/cache/restore@v4")<w.indexOf("Copy bounded existing bytes"));
 for(const[id,literal]of I.program_controls)yes("source_control/"+id,s.includes(literal));
 const forbidden=["subprocess","os.system(","os.popen(","exec(","eval(","compile(","urllib","requests.","socket","GITHUB_TOKEN"];
 for(const token of forbidden)eq("absent_subject_or_network_call/"+token,s.includes(token),false);
 eq("script_imports",s.split("\n").filter(x=>/^(import |from )/.test(x)),["import hashlib","import json","import os","from pathlib import Path, PurePosixPath","import stat","import sys"]);
 yes("plan_hash_before_parse",s.indexOf("if hashlib.sha256(plan_raw).hexdigest()")<s.indexOf("plan = json.loads(plan_raw)"));
 yes("whole_ledger_custody_before_parse",s.indexOf('write_new(output, "context/kernel-replay-ok.json", ledger_raw)')<s.indexOf("ledger = json.loads(ledger_raw)"));
 yes("object_custody_before_key",s.indexOf('write_new(output, "object/Actual196Certificate.olean", obj)')<s.indexOf("computed_key = h.hexdigest()"));
 yes("invocation_before_target_read",s.indexOf('write_new(output, "collector_invocation.json"')<s.indexOf('obj = read_regular(workspace, target_base + ".olean"'));
 yes("source_only_no_acceptance",s.includes('"proof_acceptance": False')&&s.includes('"whole_import_closure_accepted": False'));
 eq("author_check_count",checks.count,93);eq("author_check_failures",checks.failed,0);eq("author_no_parse",checks.program_parse_calls,0);eq("author_no_execute",checks.program_execution_calls,0);
 eq("preparation_auth_false",auth.authorized,false);eq("preparation_auth_status",auth.status,"UNBOUND_NOT_AUTHORIZED");eq("preparation_reservation_null",auth.Root_reservation_commit,null);
 eq("source_only_plan",p.authoring_execution_authorized,false);eq("no_runtime_acceptance",p.scope.local_status_is_not_Root_FULL,true);
 eq("readback_status",I.publication_readback.status,"PASS_CURRENT_SOURCE_PUBLICATION");eq("readback_main_paths",I.publication_readback.main_paths.length,24);eq("readback_companion_raws",I.publication_readback.companion_raw_count,3);
 const failures=rows.filter(x=>!x.pass);
 return {schema:"p196.independent.actual196_existing_cache_copy.static_bindings.v1",status:failures.length?"HELD":"PASS",checks:rows,successes:rows.length-failures.length,failures,reviewed_fields:fields,source_only:true,program_parser_calls:0,program_execution_calls:0,prior_checks_replayed:0};
}
return reviewExistingCacheCopy;
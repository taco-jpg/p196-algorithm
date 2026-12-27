function checkStructural32PreflightRepair1Core(I,H){
  "use strict";
  const rows=[],eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
  const check=(name,pass,evidence)=>rows.push({name,pass:!!pass,evidence});
  const raw=p=>I.new_texts[p]===undefined?I.old_raws[p]:I.new_texts[p];
  const get=p=>JSON.parse(raw(p)),pin=p=>H.pinText(raw(p));
  for(const d of I.deltas){
    check(d.path+" old identity",eq(H.pinText(I.old_raws[d.path]),d.before),{expected:d.before});
    check(d.path+" current identity",eq(pin(d.path),d.after),{expected:d.after});
    const patch=d.exact_text_patch,old=I.old_raws[d.path],next=raw(d.path);
    check(d.path+" exact forward text delta",old.slice(0,patch.offset)+patch.insert+old.slice(patch.offset+patch.remove.length)===next&&old.slice(patch.offset,patch.offset+patch.remove.length)===patch.remove,{offset:patch.offset,removed_utf8_bytes:H.utf8Bytes(patch.remove).length,inserted_utf8_bytes:H.utf8Bytes(patch.insert).length});
    check(d.path+" exact inverse text delta",next.slice(0,patch.offset)+patch.remove+next.slice(patch.offset+patch.insert.length)===old&&next.slice(patch.offset,patch.offset+patch.insert.length)===patch.insert,{inverse:"same offset; swap remove and insert"});
    if(d.kind==="EXACT_TEXT_OPERATIONS"){
      let f=old;for(const op of d.operations){const n=f.split(op.from).length-1;check(d.path+" operation occurrence "+op.from.slice(0,70),n===op.count,{expected:op.count,actual:n});f=f.split(op.from).join(op.to);}
      check(d.path+" ordered literal forward",f===next,{operations:d.operations.length});
      let b=next;for(const op of d.inverse_operations)b=b.split(op.from).join(op.to);
      check(d.path+" ordered literal inverse",b===old,{operations:d.inverse_operations.length});
    }
  }
  const inv=get("history/parent_source_inventory.json"),oldinv=JSON.parse(I.old_raws["history/parent_source_inventory.json"]),plan=get("plan.json"),co=raw("run_first_compile.py"),oldPlan=JSON.parse(I.old_raws["plan.json"]);
  check("canonical inventory commit supplied",inv.commit===plan.compile_preparation_commit&&inv.commit===oldinv.source_commit,{commit:inv.commit});
  check("existing source commit and prefix retained",inv.source_commit===oldinv.source_commit&&inv.prefix===oldinv.prefix&&inv.prefix===plan.parent_source_prefix,{prefix:inv.prefix});
  check("exact seven file rows retained",eq(inv.files,oldinv.files)&&inv.files.length===7&&inv.source_file_count===7&&plan.parent_source_files===7,{files:inv.files.length});
  check("corrected inventory bound by current plan",plan.parent_source_inventory_sha256===pin("history/parent_source_inventory.json").sha256,{sha256:plan.parent_source_inventory_sha256});
  check("coordinator remains fail-closed on canonical provenance",co.includes("parent_inventory['commit'] == plan['compile_preparation_commit'] and")&&co.includes("parent_inventory['prefix'] == plan['parent_source_prefix'] and len(parent_inventory['files']) == 7"),{predicate_unchanged:true});
  check("diagnostic count is exactly seven",co.includes("Seven exact published current mathematical-source custody inputs")&&!co.includes("Eleven exact published current mathematical-source custody inputs"),{files:7});
  check("coordinator current plan pin",co.includes("PLAN_SHA = '"+pin("plan.json").sha256+"'"),{plan:pin("plan.json")});
  check("workflow current branch exact",plan.branch===I.scope.new_branch&&raw("workflow.yml.draft").includes("branches: ["+I.scope.new_branch+"]"),{branch:plan.branch});
  check("workflow current path and digest",plan.workflow_path===I.scope.new_workflow&&plan.workflow_sha256===pin("workflow.yml.draft").sha256,{workflow_path:plan.workflow_path});
  check("distinct current workflow excludes old branch",plan.branch!==oldPlan.branch&&!raw("workflow.yml.draft").includes(oldPlan.branch)&&!raw("workflow.yml.draft").includes(oldPlan.workflow_path),{old:oldPlan.branch,current:plan.branch});
  check("sparse parent-source custody remains included",raw("workflow.yml.draft").includes(plan.parent_source_prefix)&&raw("workflow.yml.draft").includes(plan.package),{parent_source_prefix:plan.parent_source_prefix});
  const retainedKeys=["module","module_count","endpoints","endpoint_count","source_sha256","source_git_blob","source_bytes","compile_preparation_commit","accepted_dependencies","required_dependencies","pending_full_dependencies","target_closure","physical_import_paths","protected_paths","distinct_payloads","prospective_compile_protection_entries","prospective_official_protection_entries","checkout_payload_count","checkout_payload_bytes","checkout_maximum_payload_bytes","checkout_payload_tree","source_api_review_commit","source_api_review_sha256","source_Root_API_adoption_sha256","first_timeout_seconds","official_timeout_per_step","address_space_limit_bytes","lean_threads","stack_kib","warning_as_error","restorer_sha256","installer_sha256","requirements_sha256","harness_sha256","execution_inputs_sha256","dependency_guard_sha256","compile_contract_sha256","endpoint_plan_sha256","inventory_sha256","accepted_import_receipt_sha256","checkout_payload_index_sha256","checkout_transport_contract_sha256","official_wrapper_sha256","official_helper_sha256","stdout_producer_sha256","owned_decoder_source_sha256","accepted_native_cnf_verification_sha256","accepted_import_source_inventory_sha256","dependency_binding_sha256","acceptance_contracts_sha256","stdout_export_contract_sha256","first_attempt_budget_sha256"];
  for(const k of retainedKeys)check("unchanged current plan field "+k,eq(plan[k],oldPlan[k]),{value:plan[k]});
  for(const p of ["activation_dispatch_contract.json","metadata/named_dispatch_fields.json"]){
    const x=get(p);
    check(p+" exact 27 bindings",x.bindings.length===27,{count:x.bindings.length});
    for(const b of x.bindings){
      if(b.path==="source_manifest.json")check(p+" manifest self-hash remains deferred",b.identity===null&&b.binding==="RUNTIME_HASH_OF_CURRENT_MANIFEST_SELF_HASH_EXCLUDED",{path:b.path});
      else{const expected=I.new_texts[b.path]!==undefined?H.pinText(I.new_texts[b.path]):I.donor_pins[b.path];check(p+" current binding "+b.field,expected&&b.identity.bytes===expected.bytes&&b.identity.sha256===expected.sha256&&b.identity.git_blob===expected.git_blob,{path:b.path,expected});}
    }
    check(p+" no current activation",x.execution_authorized===false&&x.actual_source_commit===null,{execution_authorized:x.execution_authorized});
  }
  const dispatch=get("activation_dispatch_contract.json");
  check("dispatch current scope",dispatch.branch===plan.branch&&dispatch.workflow_path===plan.workflow_path&&dispatch.expected_parent===null&&dispatch.independent_review_sha256===null,{branch:dispatch.branch});
  check("dispatch review field counts",dispatch.required_review_fields_count===I.required_ops_count&&dispatch.required_decoder_review_fields_count===I.required_decoder_count,{operations:I.required_ops_count,decoder:I.required_decoder_count});
  for(const p of ["owned_decoder/binding_contract.json","original_intake_contract.json"]){
    const x=get(p);check(p+" current branch and workflow",x.branch===plan.branch&&x.workflow_path===plan.workflow_path,{branch:x.branch});
    check(p+" actual scope pending",x.actual_source_commit===null&&x.actual_run_id===null&&x.actual_job_id===null&&x.execution_authorized===false,{current_scope:x.current_scope});
    check(p+" old scope permanently closed",x.prior_actual_scope.permanently_closed===true&&x.prior_actual_scope.original_requests===1&&x.prior_actual_scope.decoder_invocations===1&&x.prior_actual_scope.archive_requests===0,{actual:x.prior_actual_scope.actual});
  }
  check("new decoder contract digest current",plan.owned_decoder_contract_sha256===pin("owned_decoder/binding_contract.json").sha256,{contract:pin("owned_decoder/binding_contract.json")});
  const closed=I.closed_scope;
  check("saved actual failure helper counters",closed.compile_helper_invocations===0&&closed.official_helper_invocations===0&&closed.restoration_calls===0,{compile:closed.compile_helper_invocations,official:closed.official_helper_invocations,restoration:closed.restoration_calls});
  check("saved prior actual tuple exact",eq(closed.actual,I.actual),{actual:I.actual});
  check("saved failure has no fabricated message",get("metadata/preflight_repair1_diagnosis.json").observed_error_text===null&&closed.exception_message_captured===false,{exception_message_captured:false});
  check("prior review coverage gap explicit",get("metadata/current_validation_adoption.json").missed_consumed_field==="parent_inventory.commit"&&I.prior_review.accepted_checks===1787,{retained_checks:1787,replayed:0});
  check("no prior target execution claim corrected",get("scope_and_acceptance_contract.json").no_prior_current_target_execution===false&&get("scope_and_acceptance_contract.json").prior_target_compile_calls===0,{prior_preflight_attempts:1});
  check("plan current actual remains pending",["actual_source_commit","actual_run_id","actual_job_id","actual_compile_receipt","actual_object","actual_kernel_receipt","actual_axiom_receipt"].every(k=>plan[k]===null)&&plan.execution_authorized===false&&plan.target_compiled===false&&plan.full_kernel_acceptance===false,{subject_calls:0});
  const failures=rows.filter(x=>!x.pass);
  return{schema:"p196.structural32.preflight_repair1.current_core_comparisons.v1",status:failures.length?"FAIL":"PASS",checks:rows,pass:rows.length-failures.length,fail:failures.length,prior_accepted_checks:1787,prior_accepted_checks_replayed:0,subject_calls:0,old_validator_calls:0,compiler_calls:0,kernel_calls:0,producer_calls:0,decoder_calls:0,original_calls:0,ref_calls:0};
}

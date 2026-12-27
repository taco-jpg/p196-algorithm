function inspectFocused385C01Delta(base, current, deltas, finding) {
  const checks=[];const check=(id,pass,evidence)=>checks.push({id,pass:!!pass,evidence});
  const read=p=>JSON.parse(current[p].raw);
  const helper="compile_source/harness/compile_new_module.py", installer="install_new_source.py", coord="run_first_compile.py";
  const receipt=read("accepted_imports.json"),rows=receipt.protected_files;
  check("C01_receipt_expected_pin",current["accepted_imports.json"].pin.sha256===finding.expected_current_receipt.pin.sha256,current["accepted_imports.json"].pin);
  check("C02_actual_receipt_rows",rows.length===28&&new Set(rows.map(r=>r.path)).size===28,{rows:rows.length,unique:new Set(rows.map(r=>r.path)).size});
  const required=read("requirements.json").destinations;
  const restored=required.find(r=>r.path.endsWith("/accepted_imports.json"));
  check("C03_restoration_binds_same_receipt",restored?.sha256===current["accepted_imports.json"].pin.sha256&&restored?.bytes===current["accepted_imports.json"].pin.bytes,restored);
  check("C04_helper_current_receipt_literal",current[helper].raw.includes('if sha(rp)!="'+current["accepted_imports.json"].pin.sha256+'"'),"Exact current receipt SHA");
  check("C05_helper_current_two_count_literals",current[helper].raw.includes('if len(rows)!=28 or len({row["path"] for row in rows})!=28:'),"Two receipt count checks are28");
  check("C06_helper_old_guards_absent",!current[helper].raw.includes(finding.observed_source_guards.receipt_sha256)&&!current[helper].raw.includes("len(rows)!=26")&&!current[helper].raw.includes('len({row["path"] for row in rows})!=26'),"Old receipt guards removed from current helper only");
  for(const path of [helper,installer,coord]) {
    let forward=base[path].raw;
    for(const op of deltas[path])forward=forward.split(op.before).join(op.after);
    let inverse=current[path].raw;
    for(const op of [...deltas[path]].reverse())inverse=inverse.split(op.after).join(op.before);
    check("C07_forward:"+path,forward===current[path].raw,{operations:deltas[path].length});
    check("C08_inverse:"+path,inverse===base[path].raw,"Only new literal deltas replayed as source text");
    check("C09_byte_length:"+path,base[path].pin.bytes===current[path].pin.bytes,current[path].pin.bytes);
  }
  const contract=read("compile_source/first_compile_contract.json"),plan=read("plan.json");
  check("C10_contract_helper_pin",contract.harness_sha256===current[helper].pin.sha256,contract.harness_sha256);
  check("C11_installer_contract_literal",current[installer].raw.includes(current["compile_source/first_compile_contract.json"].pin.sha256)&&!current[installer].raw.includes(base["compile_source/first_compile_contract.json"].pin.sha256),"Current installer hardcoded contract SHA");
  const planMap={harness_sha256:helper,installer_sha256:installer,compile_contract_sha256:"compile_source/first_compile_contract.json"};
  for(const[field,path]of Object.entries(planMap))check("C12_plan:"+field,plan[field]===current[path].pin.sha256,plan[field]);
  check("C13_coordinator_plan_literal",current[coord].raw.includes(current["plan.json"].pin.sha256)&&!current[coord].raw.includes(base["plan.json"].pin.sha256),"Current PLAN_SHA only");
  for(const name of ["metadata/named_dispatch_fields.json","activation_dispatch_contract.json"]) {
    const descriptor=read(name);
    if(name.startsWith("metadata/"))check("C14_named_source",descriptor.source.sha256===current[coord].pin.sha256,descriptor.source);
    for(const row of descriptor.bindings.filter(r=>[helper,installer,coord,"plan.json","compile_source/first_compile_contract.json"].includes(r.path)))
      check("C15_binding:"+name+":"+row.field,row.identity.sha256===current[row.path].pin.sha256&&row.identity.git_blob===current[row.path].pin.git_blob&&row.identity.bytes===current[row.path].pin.bytes,row.identity);
  }
  const oldSummary=JSON.parse(base["metadata/program_source_derivations.json"].raw), summary=read("metadata/program_source_derivations.json");
  check("C16_cumulative_counts",summary.operations===oldSummary.operations+5&&summary.substitutions===oldSummary.substitutions+5&&summary.program_count===oldSummary.program_count,{operations:summary.operations,substitutions:summary.substitutions,programs:summary.program_count});
  for(const path of [helper,installer,coord]) {
    const a=oldSummary.programs[path],b=summary.programs[path];
    check("C17_prior_operations_retained:"+path,JSON.stringify(b.operations.slice(0,a.operations.length))===JSON.stringify(a.operations),"Prior derivatives adopted, not invoked");
    check("C18_current_derivative_endpoint:"+path,b.current_pin.sha256===current[path].pin.sha256,b.current_pin);
  }
  const stable=["compile_source/AdaptiveThirdPrefixRegister0001.lean.txt","accepted_imports.json","requirements.json","compile_source/harness/execution_inputs.json","compile_source/harness/import_inventory.json","compile_source/harness/endpoint_plan.json","expected_official_protection_shape.json","checkout_payload_index.json","owned_decoder/decode_owned_original.js","owned_decoder/binding_contract.json","print_retained_diagnostics.py","official/run_same_object.py","official/replay_owned_module.py","restore_inputs.py","require_actual_dependencies.py","workflow.yml.draft"];
  for(const path of stable)check("C19_unchanged:"+path,current[path].pin.git_blob===base[path].pin.git_blob,"Unchanged accepted data/program identity");
  check("C20_actual_fields_unbound",plan.actual_source_commit===null&&plan.actual_run_id===null&&plan.actual_job_id===null&&plan.actual_object===null&&plan.workflow_activations===0,"No actual execution");
  return {schema:"p196.focused385.C01.delta_comparisons.v1",status:checks.every(x=>x.pass)?"PASS_NEW_C01_SOURCE_DATA_BINDINGS":"NEW_C01_FINDINGS",passed:checks.filter(x=>x.pass).length,failed:checks.filter(x=>!x.pass).length,checks,old_checks_replayed:0,subject_invocations:0,compiler_invocations:0,decoder_invocations:0,original_requests:0};
}

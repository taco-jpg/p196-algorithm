function makeFixedDataAdapter(base, plan, H) {
  const groups=[];
  let worker=base["DATA_EXPORTER.py"];
  function change(id,before,after,expected=1){
    const count=worker.split(before).length-1;
    if(count!==expected || before===after)throw Error(id+": "+count);
    worker=worker.split(before).join(after);
    groups.push({id,before,after,occurrences:count});
  }
  const spec={
    run_id:plan.run_id,head:plan.head,job_id:plan.job_id,
    artifact_id:plan.artifact_id,artifact_bytes:plan.artifact_bytes,
    artifact_sha256:plan.artifact_sha256,workflow_path:plan.workflow_path,
    runner_sha256:plan.runner_pin.sha256,targets:[plan.module],conclusion:"failure",
    extra_public_log:{
      path:"logs/01_"+plan.module+"_compile.log",
      expected_bytes:plan.log_bytes,
      source_log_bytes_read:plan.log_bytes===0?0:16384,
      rendered_prefix_characters:plan.rendered_characters,
      known_rendered_hook_prefix:plan.excerpt
    }
  };
  const start=worker.indexOf("SPECS = "),stop=worker.indexOf("\nHELPER_SHA256",start);
  change("fixed_original_artifact_and_exact_rendered_hook",worker.slice(start,stop),
    "SPECS = "+JSON.stringify({[plan.scope]:spec},null,2));
  change("module_description",
    '"""Read the one fixed failed236 artifact; no Lean, provider execution, or Git writes."""',
    `"""Read the one fixed failed${plan.scope} artifact; no Lean, provider execution, or Git writes."""`);
  change("data_scope_protocol_tags","DATA236","DATA"+plan.tag,worker.split("DATA236").length-1);
  change("one_fixed_activation_scope",'ACTIVATION["scopes"] == ["236"]',
    `ACTIVATION["scopes"] == ["${plan.scope}"]`);
  change("isolated_data_output_path",'("p196-data236-" + SCOPE)',
    `("p196-data${plan.suffix}-" + SCOPE)`);
  if(plan.returncode!==1)change("actual_failed_compile_returncode",
    'matching[0]["returncode"] == 1, "ORIGINAL_FAILED_LOG_STAGE")',
    `matching[0]["returncode"] == ${plan.returncode}, "ORIGINAL_FAILED_LOG_STAGE")`);
  const oldGuard=`        require(row["source_log_bytes_read"] == 16 * 1024 and
                row["rendered_prefix_characters"] == len(row["known_rendered_hook_prefix"]) and
                row["rendered_prefix_characters"] == 15929 and
                row["expected_bytes"] > row["source_log_bytes_read"],
                "ACTUAL_TRUNCATED_HOOK_BOUNDARY")`;
  const newGuard=plan.log_bytes===0?`        require(row["source_log_bytes_read"] == 0 and
                row["rendered_prefix_characters"] == 0 and
                row["known_rendered_hook_prefix"] == "" and
                row["expected_bytes"] == 0 and extra == b"",
                "ACTUAL_EMPTY_LOG_BOUNDARY")`:oldGuard.replace("== 15929 and","== "+plan.rendered_characters+" and");
  change("actual_raw_log_and_rendered_hook_boundary",oldGuard,newGuard);
  let inverse=worker;
  for(const g of [...groups].reverse()){
    if(inverse.split(g.after).length-1!==g.occurrences)throw Error("inverse "+g.id);
    inverse=inverse.split(g.after).join(g.before);
  }
  if(inverse!==base["DATA_EXPORTER.py"])throw Error("whole worker inverse");
  const wp=H.fingerprint(worker),oldWp=H.fingerprint(base["DATA_EXPORTER.py"]);
  let workflow=base["WORKFLOW.yml.txt"],wg=[];
  function wchange(id,before,after,expected){
    const count=workflow.split(before).length-1;
    if(count!==expected||before===after)throw Error(id+": "+count);
    workflow=workflow.split(before).join(after);wg.push({id,before,after,occurrences:count});
  }
  wchange("workflow_display_scope","P196 failed native236 artifact DATA only",
    "P196 failed native"+plan.scope+" artifact DATA only",1);
  wchange("data_workflow_packet_concurrency_paths","data236","data"+plan.suffix,4);
  wchange("single_fixed_matrix_scope",'scope: ["236"]',`scope: ["${plan.scope}"]`,1);
  wchange("current_worker_sha256",oldWp.sha256,wp.sha256,2);
  let wi=workflow;for(const g of [...wg].reverse())wi=wi.split(g.after).join(g.before);
  if(wi!==base["WORKFLOW.yml.txt"])throw Error("whole workflow inverse");
  const oldTemplate=JSON.parse(base["ACTIVATION.TEMPLATE.json"]);
  const template=JSON.parse(base["ACTIVATION.TEMPLATE.json"]);
  template.schema="p196-failed-native"+plan.scope+"-data-activation-v1";
  template.scopes=[plan.scope];
  template.approved_controller_sha256=wp.sha256;
  template.approved_workflow_sha256=H.fingerprint(workflow).sha256;
  template.exact_original_specs={[plan.scope]:spec};
  const ops=Object.keys(template).filter(k=>H.canon(template[k])!==H.canon(oldTemplate[k]))
    .map(k=>({key:k,before:oldTemplate[k],after:template[k]}));
  const ti=JSON.parse(JSON.stringify(template));for(const o of ops)ti[o.key]=o.before;
  if(H.canon(ti)!==H.canon(oldTemplate))throw Error("template inverse");
  const templateText=JSON.stringify(template,null,2)+"\n";
  return {worker,workflow,templateText,spec,
    delta:{schema:"p196-executed-DATA236-to-"+plan.scope+"-exact-delta-v1",
      worker:{before:H.fingerprint(base["DATA_EXPORTER.py"]),after:wp,groups,whole_inverse:true},
      workflow:{before:H.fingerprint(base["WORKFLOW.yml.txt"]),after:H.fingerprint(workflow),groups:wg,whole_inverse:true},
      template:{before:H.fingerprint(base["ACTIVATION.TEMPLATE.json"]),after:H.fingerprint(templateText),operations:ops,whole_value_inverse:true,original_raw_preimage:"reference/DATA236_ACTIVATION.TEMPLATE.json"},
      helper:{changes:0,pin:H.fingerprint(base["PUBLIC_EVIDENCE_EXPORT.py"])},
      scope:plan.scope}};
}

function reproduceCurrentFixedAdapter(files,H){
  const p=JSON.parse(files["SCOPE_BINDINGS.json"]);
  p.excerpt=files["failure/ACTUAL_RENDERED_FAILURE_HOOK.json"] ?
    JSON.parse(files["failure/ACTUAL_RENDERED_FAILURE_HOOK.json"]).log_excerpt : "";
  return makeFixedDataAdapter({
    "DATA_EXPORTER.py":files["reference/DATA236_EXPORTER.py"],
    "WORKFLOW.yml.txt":files["reference/DATA236_WORKFLOW.yml.txt"],
    "ACTIVATION.TEMPLATE.json":files["reference/DATA236_ACTIVATION.TEMPLATE.json"],
    "PUBLIC_EVIDENCE_EXPORT.py":files["PUBLIC_EVIDENCE_EXPORT.py"]
  },p,H);
}

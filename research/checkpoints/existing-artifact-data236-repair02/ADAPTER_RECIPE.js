function makeCurrentRecoveryAdapter(base,plan,H){
  let worker=base["DATA_EXPORTER.py"];const groups=[];
  function change(id,before,after,expected=1){
    const count=worker.split(before).length-1;
    if(count!==expected||before===after)throw Error(id+": "+count);
    worker=worker.split(before).join(after);
    groups.push({id,before,after,occurrences:count});
  }
  const spec={
    run_id:plan.run_id,head:plan.head,job_id:plan.job_id,
    artifact_id:plan.artifact_id,artifact_bytes:plan.artifact_bytes,
    artifact_sha256:plan.artifact_sha256,workflow_path:plan.workflow_path,
    runner_sha256:plan.runner_pin.sha256,targets:[plan.module],conclusion:"failure",
    extra_public_log:{
      path:"logs/01_"+plan.module+"_compile.log",expected_bytes:plan.log_bytes,
      source_log_bytes_read:plan.log_read_bytes,
      rendered_prefix_characters:plan.rendered_characters,
      known_rendered_hook_prefix:plan.excerpt
    }
  };
  change("fixed_scope_description",
    '"""Read the one fixed failed236r1 artifact; no Lean, provider execution, or Git writes."""',
    '"""Read the one fixed failed'+plan.scope+' artifact; no Lean, provider execution, or Git writes."""');
  const start=worker.indexOf("SPECS = "),stop=worker.indexOf("\nHELPER_SHA256",start);
  if(start<0||stop<start)throw Error("SPECS anchors");
  change("one_original_archive_and_exact_actual_hook",worker.slice(start,stop),
    "SPECS = "+JSON.stringify({[plan.scope]:spec},null,2));
  change("distinct_data_status_and_stream_tags","DATA236R1","DATA"+plan.tag,8);
  change("sole_activation_scope",'ACTIVATION["scopes"] == ["236r1"]',
    'ACTIVATION["scopes"] == ["'+plan.scope+'"]');
  change("isolated_data_output_directory",'("p196-data236-repair01-" + SCOPE)',
    '("p196-data'+plan.suffix+'-" + SCOPE)');
  const beforeGuard=[
    '        require(row["source_log_bytes_read"] == 16 * 1024 and',
    '                row["rendered_prefix_characters"] == len(row["known_rendered_hook_prefix"]) and',
    '                row["rendered_prefix_characters"] == 12037 and',
    '                row["expected_bytes"] > row["source_log_bytes_read"],',
    '                "ACTUAL_TRUNCATED_HOOK_BOUNDARY")'
  ].join("\n");
  let afterGuard;
  if(plan.hook_truncated===true){
    if(plan.log_read_bytes!==16384||plan.log_bytes<=16384)throw Error("truncated facts");
    afterGuard=beforeGuard.replace("== 12037 and","== "+plan.rendered_characters+" and");
  }else{
    if(plan.log_read_bytes!==plan.log_bytes||plan.log_bytes>16384||plan.log_bytes<=0)throw Error("complete facts");
    afterGuard=[
      '        require(row["source_log_bytes_read"] == '+plan.log_read_bytes+' and',
      '                row["expected_bytes"] == row["source_log_bytes_read"] and',
      '                0 < row["source_log_bytes_read"] <= 16 * 1024 and',
      '                row["rendered_prefix_characters"] == len(row["known_rendered_hook_prefix"]) and',
      '                row["rendered_prefix_characters"] == '+plan.rendered_characters+',',
      '                "ACTUAL_COMPLETE_RENDERED_HOOK_BOUNDARY")'
    ].join("\n");
  }
  change("actual_raw_log_and_rendered_hook_boundary",beforeGuard,afterGuard);
  if(plan.hook_truncated===false){
    change("complete_rendered_hook_exact_equality",
      '        require(safe_text[:row["rendered_prefix_characters"]] ==\n                row["known_rendered_hook_prefix"], "KNOWN_RENDERED_FAILED_LOG_PREFIX")',
      '        require(safe_text == row["known_rendered_hook_prefix"],\n                "KNOWN_COMPLETE_RENDERED_FAILED_LOG")');
  }
  let inverse=worker;
  for(const g of [...groups].reverse()){
    if(inverse.split(g.after).length-1!==g.occurrences)throw Error("inverse "+g.id);
    inverse=inverse.split(g.after).join(g.before);
  }
  if(inverse!==base["DATA_EXPORTER.py"])throw Error("whole worker inverse");
  const wp=H.fingerprint(worker),oldWp=H.fingerprint(base["DATA_EXPORTER.py"]);
  let workflow=base["WORKFLOW.yml.txt"];const workflowGroups=[];
  function wchange(id,before,after,expected){
    const count=workflow.split(before).length-1;
    if(count!==expected||before===after)throw Error(id+": "+count);
    workflow=workflow.split(before).join(after);
    workflowGroups.push({id,before,after,occurrences:count});
  }
  wchange("workflow_display_scope","P196 failed native236r1 artifact DATA only",
    "P196 failed native"+plan.scope+" artifact DATA only",1);
  wchange("dedicated_packet_workflow_and_concurrency","data236-repair01","data"+plan.suffix,4);
  wchange("sole_matrix_scope",'scope: ["236r1"]','scope: ["'+plan.scope+'"]',1);
  wchange("exact_current_worker_sha256",oldWp.sha256,wp.sha256,2);
  let wi=workflow;
  for(const g of [...workflowGroups].reverse()){
    if(wi.split(g.after).length-1!==g.occurrences)throw Error("workflow inverse "+g.id);
    wi=wi.split(g.after).join(g.before);
  }
  if(wi!==base["WORKFLOW.yml.txt"])throw Error("whole workflow inverse");
  const oldTemplate=JSON.parse(base["ACTIVATION.TEMPLATE.json"]);
  const template=JSON.parse(base["ACTIVATION.TEMPLATE.json"]);
  template.schema="p196-failed-native"+plan.scope+"-data-activation-v1";
  template.scopes=[plan.scope];
  template.approved_controller_sha256=wp.sha256;
  template.approved_workflow_sha256=H.fingerprint(workflow).sha256;
  template.exact_original_specs={[plan.scope]:spec};
  const operations=Object.keys(template).filter(k=>H.canon(template[k])!==H.canon(oldTemplate[k]))
    .map(k=>({key:k,before:oldTemplate[k],after:template[k]}));
  const ti=JSON.parse(JSON.stringify(template));
  for(const op of operations)ti[op.key]=op.before;
  if(H.canon(ti)!==H.canon(oldTemplate))throw Error("template inverse");
  const templateText=JSON.stringify(template,null,2)+"\n";
  return {worker,workflow,templateText,spec,
    delta:{schema:"p196-executed-DATA236r1-to-"+plan.scope+"-exact-delta-v1",
      executed_baseline:{preparation:"ecac72059a0f45466449e94bb4ab8ae37358e5e0",
        activation:"d7dc93b97866570a108596c8857be241fca5ea11",run_id:52582418309,job_id:162702494374},
      worker:{before:oldWp,after:wp,groups,whole_inverse:true},
      workflow:{before:H.fingerprint(base["WORKFLOW.yml.txt"]),after:H.fingerprint(workflow),groups:workflowGroups,whole_inverse:true},
      template:{before:H.fingerprint(base["ACTIVATION.TEMPLATE.json"]),after:H.fingerprint(templateText),
        operations,whole_value_inverse:true,
        original_raw_preimage:"reference/EXECUTED_DATA236R1_ACTIVATION.TEMPLATE.json",
        reserialized_inverse_is_byte_exact:JSON.stringify(ti,null,2)+"\n"===base["ACTIVATION.TEMPLATE.json"]},
      helper:{changes:0,pin:H.fingerprint(base["PUBLIC_EVIDENCE_EXPORT.py"])},
      native_execution:0,provider_execution:0,artifact_fetches_during_preparation:0}};
}

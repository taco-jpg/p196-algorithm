function makeData240Adapter(base,plan,H){
 const workerGroups=[],workflowGroups=[];
 function replaceExact(text,groups,id,before,after,expected=1){
  const n=text.split(before).length-1;
  if(n!==expected||before===after)throw Error(id+": "+n);
  groups.push({id,before,after,occurrences:n});
  return text.split(before).join(after);
 }
 let worker=base["DATA_EXPORTER.py"];
 const spec={run_id:plan.run_id,head:plan.head,job_id:plan.job_id,artifact_id:plan.artifact_id,artifact_bytes:plan.artifact_bytes,artifact_sha256:plan.artifact_sha256,workflow_path:plan.workflow_path,runner_sha256:plan.runner_pin.sha256,targets:[plan.module],conclusion:"failure",extra_public_log:{path:"logs/01_"+plan.module+"_compile.log",expected_bytes:0,source_log_bytes_read:0,rendered_prefix_characters:0,known_rendered_hook_prefix:""}};
 worker=replaceExact(worker,workerGroups,"fixed_scope_description",'"""Read the one fixed failed236r2 artifact; no Lean, provider execution, or Git writes."""','"""Read the one fixed failed240 artifact; no Lean, provider execution, or Git writes."""');
 const start=worker.indexOf("SPECS = "),stop=worker.indexOf("\nHELPER_SHA256",start);
 if(start<0||stop<start)throw Error("SPECS anchors");
 worker=replaceExact(worker,workerGroups,"fixed_actual240_original_archive",worker.slice(start,stop),"SPECS = "+JSON.stringify({"240":spec},null,2));
 worker=replaceExact(worker,workerGroups,"distinct_DATA240_streams","DATA236R2","DATA240",8);
 worker=replaceExact(worker,workerGroups,"sole_scope",'ACTIVATION["scopes"] == ["236r2"]','ACTIVATION["scopes"] == ["240"]');
 worker=replaceExact(worker,workerGroups,"isolated_output_directory",'("p196-data236-repair02-" + SCOPE)','("p196-data240-" + SCOPE)');
 worker=replaceExact(worker,workerGroups,"actual_failed_stage_code",'matching[0]["returncode"] == 1','matching[0]["returncode"] == -15');
 const oldGuard=[
 '        require(row["source_log_bytes_read"] == 16 * 1024 and',
 '                row["rendered_prefix_characters"] == len(row["known_rendered_hook_prefix"]) and',
 '                row["rendered_prefix_characters"] == 15859 and',
 '                row["expected_bytes"] > row["source_log_bytes_read"],',
 '                "ACTUAL_TRUNCATED_HOOK_BOUNDARY")'].join("\n");
 const newGuard=[
 '        require(row["source_log_bytes_read"] == 0 and',
 '                row["expected_bytes"] == 0 and',
 '                row["rendered_prefix_characters"] == 0 and',
 '                row["known_rendered_hook_prefix"] == "",',
 '                "ACTUAL_EMPTY_TIMEOUT_LOG_BOUNDARY")'].join("\n");
 worker=replaceExact(worker,workerGroups,"exact_observed_empty_timeout_log",oldGuard,newGuard);
 worker=replaceExact(worker,workerGroups,"exact_empty_rendered_hook_equality",
 '        require(safe_text[:row["rendered_prefix_characters"]] ==\n                row["known_rendered_hook_prefix"], "KNOWN_RENDERED_FAILED_LOG_PREFIX")',
 '        require(safe_text == row["known_rendered_hook_prefix"],\n                "KNOWN_COMPLETE_RENDERED_FAILED_LOG")');
 function inverse(text,groups,original){for(const g of [...groups].reverse()){if(text.split(g.after).length-1!==g.occurrences)throw Error("Inverse "+g.id);text=text.split(g.after).join(g.before);}if(text!==original)throw Error("Whole inverse");return true;}
 inverse(worker,workerGroups,base["DATA_EXPORTER.py"]);
 const workerPin=H.fingerprint(worker),oldWorkerPin=H.fingerprint(base["DATA_EXPORTER.py"]);
 let workflow=base["WORKFLOW.yml.txt"];
 workflow=replaceExact(workflow,workflowGroups,"workflow_name","P196 failed native236r2 artifact DATA only","P196 failed native240 artifact DATA only");
 workflow=replaceExact(workflow,workflowGroups,"isolated_workflow_and_packet","data236-repair02","data240",4);
 workflow=replaceExact(workflow,workflowGroups,"sole_matrix_scope",'scope: ["236r2"]','scope: ["240"]');
 workflow=replaceExact(workflow,workflowGroups,"exact_current_worker_digest",oldWorkerPin.sha256,workerPin.sha256,2);
 inverse(workflow,workflowGroups,base["WORKFLOW.yml.txt"]);
 const before=JSON.parse(base["ACTIVATION.TEMPLATE.json"]),after=JSON.parse(base["ACTIVATION.TEMPLATE.json"]);
 after.schema="p196-failed-native240-data-activation-v1";after.scopes=["240"];
 after.approved_controller_sha256=workerPin.sha256;after.approved_workflow_sha256=H.fingerprint(workflow).sha256;
 after.exact_original_specs={"240":spec};
 after.current_root_ledger_observation=null;
 const operations=Object.keys(after).filter(k=>H.canon(after[k])!==H.canon(before[k])).map(k=>({key:k,before_present:Object.hasOwn(before,k),after_present:true,...(Object.hasOwn(before,k)?{before:before[k]}:{}),after:after[k]}));
 const inv=JSON.parse(JSON.stringify(after));for(const g of operations){if(g.before_present)inv[g.key]=g.before;else delete inv[g.key];}
 if(JSON.stringify(inv,null,2)+"\n"!==base["ACTIVATION.TEMPLATE.json"])throw Error("Whole template inverse");
 const template=JSON.stringify(after,null,2)+"\n";
 return{worker,workflow,template,spec,delta:{schema:"p196-actual-DATA236r2-to-DATA240-exact-delta-v1",worker:{before:oldWorkerPin,after:workerPin,groups:workerGroups,whole_inverse:true},workflow:{before:H.fingerprint(base["WORKFLOW.yml.txt"]),after:H.fingerprint(workflow),groups:workflowGroups,whole_inverse:true},template:{before:H.fingerprint(base["ACTIVATION.TEMPLATE.json"]),after:H.fingerprint(template),operations,whole_inverse:true},helper:{changes:0,pin:H.fingerprint(base["PUBLIC_EVIDENCE_EXPORT.py"])}}};
}

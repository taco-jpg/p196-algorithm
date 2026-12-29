function buildData231(B, specs, H) {
  const count=(s,x)=>s.split(x).length-1;
  const ops=[],wops=[];
  let source=B["DATA_EXPORTER.py"],workflow=B["WORKFLOW.yml.txt"];
  const oldSpec=source.slice(source.indexOf("SPECS = "),source.indexOf("\nHELPER_SHA256 = "));
  function change(which,label,before,after,n) {
    const value=which==="source"?source:workflow;
    if(count(value,before)!==n)throw Error(label+" expected "+n+" occurrences");
    const out=value.split(before).join(after);
    (which==="source"?ops:wops).push({label,before,after,count:n});
    if(which==="source")source=out;else workflow=out;
  }
  change("source","exact_original231_artifact",""+oldSpec,"SPECS = "+JSON.stringify(specs,null,2),1);
  change("source","fixed_source_description","failed229 artifact","failed231 artifact",1);
  change("source","scope_status_useragent_and_public_tags","DATA229","DATA231",8);
  change("source","sole_activation_scope",'["229"]','["231"]',1);
  change("source","fresh_data_temporary_directory","p196-data229-","p196-data231-",1);
  change("source","actual_failed231_returncode",'matching[0]["returncode"] == 1','matching[0]["returncode"] == -15',1);
  change("workflow","workflow_title","native229 artifact","native231 artifact",1);
  change("workflow","packet_trigger_concurrency_and_workflow_paths","data229","data231",4);
  change("workflow","sole_scope_matrix",'scope: ["229"]','scope: ["231"]',1);
  change("workflow","current_exporter_hash",H.fingerprint(B["DATA_EXPORTER.py"]).sha256,H.fingerprint(source).sha256,2);
  const template=JSON.parse(B["ACTIVATION.TEMPLATE.json"]);
  template.schema="p196-failed-native231-data-activation-v1";
  template.scopes=["231"];
  template.approved_controller_sha256=H.fingerprint(source).sha256;
  template.approved_workflow_sha256=H.fingerprint(workflow).sha256;
  template.exact_original_specs=specs;
  return {source,workflow,helper:B["PUBLIC_EVIDENCE_EXPORT.py"],template:JSON.stringify(template,null,2)+"\n",worker_operations:ops,workflow_operations:wops};
}
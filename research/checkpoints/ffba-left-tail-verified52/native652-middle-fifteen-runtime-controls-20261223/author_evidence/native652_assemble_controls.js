function assembleNative652(plan,baseTexts,templates,oldRows,oldManifest,H,buildRows,status) {
 const texts={...baseTexts},planText=JSON.stringify(plan,null,2)+"\n",planId=H.id(planText),primary={...templates};
 for(const p of ["run_new_targets.py","restore_runtime36.py"]){
  const token="__NATIVE652_PLAN_SHA_PENDING_FINAL_BINDINGS__";
  if(primary[p].split(token).length!==2)throw Error("Exactly one current PLAN_SHA token required: "+p);
  primary[p]=primary[p].replace(token,planId.sha256);
 }
 texts["target_plan.json"]=planText;
 for(const p of ["run_new_targets.py","restore_runtime36.py","validate_static.py"])texts[p]=primary[p];
 const meta={schema:"p196-native652-saved-runtime-provider-binding/v1",status,
  runtime_script:H.id(primary["restore_runtime36.py"]),plan_identity:planId,
  provider_id:"original651",provider_script:plan.providers[0].source_identity,
  runtime_transport:plan.runtime.transport,runtime_archive:plan.providers[0].runtime_archive,
  provider_receipt_expected:plan.providers[0].receipt_expected,
  provider_peer_report:plan.providers[0].peer.report,
  transport_artifact_id_derivation:'provider["receipt_expected"]["artifact_id"] after exact validated provider receipt',
  runtime_provider_join:["transport_artifact_id == receipt_expected.artifact_id","transport_artifact_sha256 == receipt_expected.actual_zip_sha256","provider_receipt_sha256 equals the current provider receipt","runtime_archive_path equals the current provider runtime ZIP path"],
  inherited_root32_transport_review:"b6282689c2da60967e13c87a66f167f8f1af3d9f",
  additional_downloads:0,tool_executions:0};
 texts["runtime_provider_metadata.json"]=JSON.stringify(meta,null,2)+"\n";
 let built=buildRows(oldRows,texts,H.id),by=new Map(built.rows.map(r=>[r.path,r]));
 const wanted=new Set(oldManifest.files.map(r=>r.path));
 for(const p of Object.keys(texts))if(!p.startsWith("author_evidence/")&&!["workflow.template.yml.txt","controls_manifest.json","MANIFEST.json","BINDING.json"].includes(p))wanted.add(p);
 const files=[...wanted].sort().map(path=>{const r=by.get(path);if(!r)throw Error("Missing runtime input "+path);return{path,bytes:r.bytes,sha256:r.sha256,git_blob:r.git_blob};});
 const manifest={schema:"p196-native652-complete-runtime-input-manifest/v1",status,files,python_asts:oldManifest.python_asts,provider_input_manifests:["provider_inputs/original651.json"],upload_only_exclusions:["p196_native652_original651_copy362/P196_Original651_52164235060.zip"],compiler_calls:0,checker_calls:0,provider_calls:0,ref_actions:0};
 primary["controls_manifest.json"]=JSON.stringify(manifest,null,2)+"\n";
 const token="__NATIVE652_RUNTIME_MANIFEST_SHA_PENDING_FINAL_BINDINGS__";
 if(primary["workflow.template.yml.txt"].split(token).length!==2)throw Error("Exactly one manifest token required");
 primary["workflow.template.yml.txt"]=primary["workflow.template.yml.txt"].replace(token,H.id(primary["controls_manifest.json"]).sha256);
 texts["controls_manifest.json"]=primary["controls_manifest.json"];texts["workflow.template.yml.txt"]=primary["workflow.template.yml.txt"];
 built=buildRows(oldRows,texts,H.id);
 return{texts,primary,plan,planText,planId,metadata:meta,manifest,built};
}
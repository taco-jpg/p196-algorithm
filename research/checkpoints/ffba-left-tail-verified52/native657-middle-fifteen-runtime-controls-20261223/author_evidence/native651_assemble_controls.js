function assembleNative651(plan,baseTexts,templates,old,providerRows,hash,buildRows,status) {
 const texts={...baseTexts},planText=JSON.stringify(plan,null,2)+"\n",planId=hash(planText),primary={...templates};
 for(const p of ["run_new_targets.py","restore_runtime36.py"])primary[p]=primary[p].replaceAll("__NATIVE651_PLAN_SHA_PENDING_FINAL_BINDINGS__",planId.sha256);
 texts["target_plan.json"]=planText;
 for(const p of ["run_new_targets.py","restore_runtime36.py","validate_static.py"])texts[p]=primary[p];
 const meta=JSON.parse(texts["runtime_provider_metadata.json"]);meta.runtime_script=hash(primary["restore_runtime36.py"]);meta.plan_identity=planId;meta.status=status;
 meta.provider_peer_report=plan.providers[0].peer.report||"ROOT_COMPLETE_INDEPENDENT_PROVIDER_BINDING_PENDING";
 meta.transport_artifact_id_derivation='provider["receipt_expected"]["artifact_id"] after exact validated provider receipt';
 meta.runtime_provider_join=["transport_artifact_id == receipt_expected.artifact_id","transport_artifact_sha256 == receipt_expected.actual_zip_sha256","provider_receipt_sha256 equals actual current provider receipt","runtime_archive_path equals actual current provider ZIP path"];
 texts["runtime_provider_metadata.json"]=JSON.stringify(meta,null,2)+"\n";
 let built=buildRows(old.control_files,texts,hash);const by=new Map(built.rows.map(r=>[r.path,r]));
 const oldManifest=JSON.parse(old.full_changed_and_added_texts["controls_manifest.json"]),wanted=new Set(oldManifest.files.map(r=>r.path));
 for(const p of Object.keys(texts))if(!p.startsWith("author_evidence/")&&!["workflow.template.yml.txt","controls_manifest.json","MANIFEST.json","BINDING.json"].includes(p))wanted.add(p);
 const files=[...wanted].sort().map(path=>{const r=by.get(path);if(!r)throw Error("Missing runtime input "+path);return{path,bytes:r.bytes,sha256:r.sha256,git_blob:r.git_blob};});
 const manifest={schema:"p196-native651-complete-runtime-input-manifest/v1",status,files,python_asts:oldManifest.python_asts,provider_input_manifests:["provider_inputs/original650.json"],upload_only_exclusions:["p196_native651_original650_copy360/P196_Original650_52155105629.zip"],compiler_calls:0,checker_calls:0,provider_calls:0,ref_actions:0};
 primary["controls_manifest.json"]=JSON.stringify(manifest,null,2)+"\n";
 primary["workflow.template.yml.txt"]=primary["workflow.template.yml.txt"].replaceAll("__NATIVE651_RUNTIME_MANIFEST_SHA_PENDING_FINAL_BINDINGS__",hash(primary["controls_manifest.json"]).sha256);
 texts["controls_manifest.json"]=primary["controls_manifest.json"];texts["workflow.template.yml.txt"]=primary["workflow.template.yml.txt"];
 built=buildRows(old.control_files,texts,hash);return{texts,primary,plan,planText,planId,metadata:meta,manifest,built};
}
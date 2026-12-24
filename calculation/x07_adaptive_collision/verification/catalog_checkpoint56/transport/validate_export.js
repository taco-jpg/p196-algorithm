function validateCatalogExport(result,policy,originalReceipt){
 const fail=m=>{throw new Error(m);};
 const stable=x=>Array.isArray(x)?x.map(stable):x&&typeof x==="object"?Object.fromEntries(Object.keys(x).sort().map(k=>[k,stable(x[k])])):x;
 const same=(a,b)=>JSON.stringify(stable(a))===JSON.stringify(stable(b));
 const m=result.manifest.value,r=result.receipt.value;
 if(!same(m.policy,policy)||m.schema!=="p196-catalog-original-artifact-export-v1"||m.status!=="PASS_EXACT_ORIGINAL_ARTIFACT_AND_GENERATED_OUTPUTS")fail("Export policy/status changed");
 if(!same(r,originalReceipt))fail("Original receipt differs from successful job log");
 if(r.status!=="PASS"||[r.source_commit,r.checked_out_commit,r.base_source_commit,r.protected_input_basis].some(x=>x!==policy.source_commit)||r.workflow_commit!==policy.workflow_commit||String(r.workflow_run_id)!==String(policy.run_id)||String(r.workflow_run_attempt)!==String(policy.run_attempt))fail("Receipt identity mismatch");
 if(!same(r.invocations.map(x=>x.command),[["python3","tools/research_catalog.py","--write"],["python3","tools/research_catalog.py","--check"]])||r.invocations.some(x=>x.returncode!==0))fail("Canonical invocation mismatch");
 if(r.protected_input_changes.length||r.unexpected_changed_paths.length)fail("Protected or unexpected change");
 for(const k of ["catalog_invocations_in_this_export","Lean_invocations","test_invocations","Git_writes"])if(m[k]!==0)fail("Artifact exporter action mismatch");
 const a=result.files["original_catalog_artifact.zip"].header;
 if(a.bytes!==policy.artifact_bytes||a.sha256!==policy.artifact_sha256)fail("Original artifact changed");
 if(m.original_receipt_sha256!==result.files["receipt.json"].header.sha256)fail("Raw receipt digest mismatch");
 const art=result.artifact_metadata.value,run=result.workflow_run.value;
 if(art.id!==policy.artifact_id||art.name!==policy.artifact_name||art.size_in_bytes!==policy.artifact_bytes||art.expired||art.digest!=="sha256:"+policy.artifact_sha256||art.workflow_run.id!==policy.run_id)fail("Artifact identity mismatch");
 if(run.id!==policy.run_id||run.head_sha!==policy.workflow_commit||run.status!=="completed"||run.conclusion!=="success"||run.path!==policy.workflow_path||run.run_attempt!==policy.run_attempt)fail("Original workflow identity mismatch");
 if(!same(m.generated_blob_pins.map(x=>x.path),r.declared_outputs))fail("Generated set/order changed");
 for(const p of m.generated_blob_pins){const f=result.files[p.export_name],o=r.generated_files.find(x=>x.path===p.path);
 if(!f||!o||p.export_name!=="generated-files/"+p.path||!/^[a-f0-9]{40}$/.test(p.git_blob)||f.header.bytes!==p.bytes||f.header.sha256!==p.sha256||o.bytes!==p.bytes||o.sha256!==p.sha256||r.after[p.path]!==p.sha256)fail("Generated pin mismatch: "+p.path);}
 const deleted=r.changed_files.filter(x=>!x.exists).map(x=>x.path);
 if(!same(deleted,m.deleted_obsolete_paths))fail("Deletion set changed");
 if(r.changed_files.some(x=>!r.declared_outputs.includes(x.path)&&!r.obsolete_outputs.includes(x.path)))fail("Unexpected diff path");
 return {status:"PASS_EXACT_ORIGINAL_EXPORT_BYTES",source_commit:policy.source_commit,original_catalog_run:policy.run_id,original_catalog_job:policy.job_id,exported_file_count:result.order.length,generated_file_count:m.generated_blob_pins.length,changed_path_count:r.changed_files.length,original_receipt_sha256:result.files["receipt.json"].header.sha256,original_artifact_sha256:a.sha256,generated_blob_pins:m.generated_blob_pins,obsolete_deleted_paths:deleted,protected_input_changes:[],unexpected_changed_paths:[],rerun_catalog:false,rerun_Lean:false,rerun_tests:false};
}

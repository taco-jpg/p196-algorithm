function validateCarrierDelta(old,files,commit,directory,history,prior,api){
const checks=[];const check=(name,ok)=>checks.push({name,ok:!!ok});
const manifest=JSON.parse(files["manifest.json"].content),map=new Map(directory.filter(r=>r.type==="file").map(r=>[r.name,r]));
for(const r of history.tree)map.set("history/"+r.path,r);
check("successor_commit",commit.sha==="e602c30b698d01f7ee5559d300c2c0a1baf9b360");check("sole_parent",commit.parents.length===1&&commit.parents[0].sha==="f542f319d745e20c3421752bc720189150182747");check("actual_tree",commit.commit.tree.sha==="02bae8218e4780795b29422a0f69be452637be24");
check("prior_only_alias_objection",prior.checks.length===124&&prior.passed===123&&prior.failed.length===1&&prior.failed[0].name==="restore_outputs_distinct");
check("27_current_files",Object.keys(files).length===27&&map.size===27&&manifest.file_count_including_manifest===27&&!history.truncated);
check("manifest_body_bytes",manifest.files.reduce((n,r)=>n+r.bytes,0)===manifest.body_bytes);
for(const r of manifest.files){const f=files[r.path];check("current_hash:"+r.path,!!f&&api.sha256(f.content)===r.sha256&&api.utf8(f.content).length===r.bytes);check("current_blob:"+r.path,!!f&&f.git_blob===r.git_blob_sha);}
for(const[p,f]of Object.entries(files)){const r=map.get(p);check("current_path:"+p,!!r&&r.sha===f.git_blob&&r.size===f.utf8_bytes);}
const guard="    require(len({destination.resolve(), partial.resolve(), receipt.resolve()}) == 3, 'Restoration destinations must be distinct')\n";
const restore=files["restore_runtime_zip.py"].content;
check("one_guard",restore.split(guard).length===2);
check("inverse_restore_exact",restore.replace(guard,"")===old["restore_runtime_zip.py"].content);
check("guard_before_freshness_and_writes",restore.indexOf(guard)<restore.indexOf("require(not destination.exists()")&&restore.indexOf(guard)<restore.indexOf("with partial.open('xb')"));
const oldPin="('bb89408c86d6ab18bb8e833ff64919c49bc1b516d782790530d0a061eb9fd371',4120)",newPin="('e7738ae7cb2e7f9e322aedf9544fe7224081253cf6043afaab38b67cca361671',4250)";
check("one_workflow_pin",files["workflow.yml.txt"].content.split(newPin).length===2);
check("inverse_workflow_exact",files["workflow.yml.txt"].content.replace(newPin,oldPin)===old["workflow.yml.txt"].content);
for(const name of ["byte_parts.py","inputs.json","pinned_downloader.py","activation_contract.json","baseline_delta.json","README.md"])check("unchanged:"+name,files[name].content===old[name].content);
const historyPairs={"restore_path_alias_preimage.py":"restore_runtime_zip.py","restore_path_alias_workflow_preimage.yml.txt":"workflow.yml.txt","restore_path_alias_manifest_preimage.json":"manifest.json","restore_path_alias_validator_preimage.js":"validate_source.js","restore_path_alias_validation_preimage.json":"source_validation.json","restore_path_alias_author_preimage.json":"author_execution.json"};
for(const[a,b]of Object.entries(historyPairs))check("history_exact:"+a,files["history/"+a].content===old[b].content);
check("active_workflow_current",commit.files.find(x=>x.filename===manifest.workflow_path)?.sha===files["workflow.yml.txt"].git_blob);
check("only14_declared_deltas",commit.files.length===14&&commit.files.every(x=>x.filename===manifest.workflow_path||x.filename.startsWith(manifest.prefix+"/")));
const correction=JSON.parse(files["history/restore_path_alias_correction.json"].content);
check("honest_source_correction",correction.original_runtime_failure_claimed===false&&correction.proof_or_intake_calls===0&&correction.native_calls===0&&correction.workflow_activations===0);
return{schema:"p196-runtime36-carrier-tail-successor-validation/v1",execution_context:"CLOUD_V8_TEXT_DATA_ONLY",status:checks.every(x=>x.ok)?"PASS":"FAIL",checks,passed:checks.filter(x=>x.ok).length,failed:checks.filter(x=>!x.ok),adopted_original_checks:123,resolved_original_objections:1,python_ast_executed:false,carrier_executed:false,restore_executed:false,artifact_calls:0,proof_or_intake_calls:0};
}

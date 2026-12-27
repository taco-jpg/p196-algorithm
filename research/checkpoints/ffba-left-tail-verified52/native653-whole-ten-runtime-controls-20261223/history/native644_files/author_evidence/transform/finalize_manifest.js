(() => {
 const H=eval(load("H_code")),f=load("native644_files"),old=load("native644_predecessor_files"),oldPins=load("native644_old_file_pins"),p=load("native644_plan"),j=x=>JSON.stringify(x,null,2)+"\n",cache={};
 function pin(path){
  if(cache[path])return cache[path];
  const s=f[path];if(typeof s!=="string")throw Error("Not full text "+path);
  if(old[path]===s&&oldPins[path])return cache[path]=oldPins[path];
  const prefix="history/native643_files/";if(path.startsWith(prefix)){const k=path.slice(prefix.length);if(old[k]===s&&oldPins[k])return cache[path]=oldPins[k];}
  return cache[path]=H.id(s);
 }
 const excluded=new Set(["MANIFEST.json","BINDING.json","controls_manifest.json","workflow.template.yml.txt"]);
 const paths=Object.keys(f).filter(x=>!x.startsWith("author_evidence/")&&!excluded.has(x)).sort();
 const manifest={schema:"p196-native644-runtime-controls-manifest/v1",status:"INACTIVE_FIXED37_COMPLETE_CONTROL_PEER_AND_ROOT_ACTIVATION_REQUIRED",files:paths.map(path=>({path,...pin(path)})),python_asts:["run_new_targets.py","restore_runtime36.py","validate_static.py","trusted_build.py","install_runtime36.py","historical_inventory_downloader.py"],provider_input_manifests:p.providers.map(x=>x.input_manifest_file),upload_only_exclusions:p.upload_only_exclusions,compiler_calls:0,checker_calls:0,provider_calls:0,ref_actions:0};
 f["controls_manifest.json"]=j(manifest);const mp=H.id(f["controls_manifest.json"]);cache["controls_manifest.json"]=mp;
 f["workflow.template.yml.txt"]=eval(load("native644_build_workflow_code"))(mp.sha256);cache["workflow.template.yml.txt"]=H.id(f["workflow.template.yml.txt"]);
 const wd=eval(load("native644_line_delta_code"))(old["workflow.template.yml.txt"],f["workflow.template.yml.txt"]);
 f["author_evidence/workflow_positional_delta.json"]=j({schema:"p196-native644-exact-workflow-inverse/v1",...wd,exact_upload_only_exclusions:p.upload_only_exclusions,old_native_job_and_resource_timeouts_unchanged:true,only_new_step:"isolated accepted161 byte copy",created_or_activated:false});
 f["author_evidence/transform/finalize_manifest.js"]=load("native644_finalize_manifest_code")+"\n";
 store("native644_files",f);store("native644_runtime_manifest",manifest);store("native644_runtime_manifest_pin",mp);store("native644_workflow_delta",wd);store("native644_file_pin_cache",cache);
 return {runtime_inputs:paths.length,manifest:mp,workflow:cache["workflow.template.yml.txt"],workflow_hunks:wd.edits.length,files:Object.keys(f).length};
})

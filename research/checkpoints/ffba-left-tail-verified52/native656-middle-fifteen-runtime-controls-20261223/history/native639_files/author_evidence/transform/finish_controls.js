(function finishNative639(H,oldMap,composedFiles,draft,executableEdits){
 const J=x=>JSON.stringify(x,null,2)+"\n",files=JSON.parse(JSON.stringify(composedFiles)),edits=JSON.parse(JSON.stringify(executableEdits));
 const oldMeta=JSON.parse(JSON.stringify(oldMap));oldMeta.files={};
 const historyRows=[];
 for(const path of Object.keys(oldMap.files)){
  if(files[path]!==oldMap.files[path]||path==="controls_manifest.json"||path==="workflow.template.yml.txt"){
   const saved="history/native638_files/"+path;files[saved]=oldMap.files[path];
   historyRows.push({path,old_text_file:saved,old:H.id(oldMap.files[path])});
  }
 }
 files["history/PREDECESSOR_MAP_RECONSTRUCTION.json"]=J({
  schema:"p196-native639-exact-native638-map-reconstruction/v1",
  original_map:{actual_git_blob:"87a6707c0448ce320f1ed0b8c499ec12b75cdd6b",bytes:3562406,sha256:"e520fa83e4573fd77fbcc861fc0402007a161361fba2e60df7dfc740c9fba3c3"},
  original_map_structure:oldMeta,original_file_order:Object.keys(oldMap.files),changed_or_removed:historyRows,
  method:"For each original path in original_file_order, use the saved old_text_file when listed; otherwise use the same literal current path. Insert into original_map_structure.files, JSON.stringify with two-space indentation and one final LF. This reconstructs the entire exact114C map."
 });
 const manifest=JSON.parse(oldMap.files["controls_manifest.json"]);
 manifest.schema="p196-native639-runtime-controls-manifest/v1";
 manifest.status="INACTIVE_FIXED39_COMPLETE_CONTROL_PEER_AND_ROOT_ACTIVATION_REQUIRED";
 manifest.upload_only_exclusions=["p196_native639_original637_copy320/P196_Original637_52046888282.zip"];
 const keys=Object.keys(files).filter(p=>p!=="controls_manifest.json"&&p!=="workflow.template.yml.txt").sort();
 manifest.files=keys.map(path=>({path,sha256:H.sha256(files[path]),bytes:H.utf8(files[path]).length}));
 files["controls_manifest.json"]=J(manifest);
 let workflow=oldMap.files["workflow.template.yml.txt"];
 const beforeManifest=H.sha256(oldMap.files["controls_manifest.json"]),afterManifest=H.sha256(files["controls_manifest.json"]);
 function wf(before,after,expected,reason){
  const n=workflow.split(before).length-1;if(n!==expected)throw Error("Workflow occurrence mismatch "+before+" "+n);
  workflow=workflow.split(before).join(after);edits.push({path:"workflow.template.yml.txt",before,after,occurrences:n,reason});
 }
 const nativeCount=workflow.split("native638").length-1,branchCount=workflow.split("repair638").length-1;
 if(nativeCount+branchCount!==25)throw Error("Unexpected current638 workflow token scope");
 wf("native638","native639",nativeCount,"Only current workflow name/concurrency/control-directory/work-root/artifact labels; original637 provider and historical runtime remain literal");
 wf("repair638","repair639",branchCount,"Dedicated new push/ref branch selector only");
 wf(beforeManifest,afterManifest,1,"Bind exact new controls manifest");
 files["workflow.template.yml.txt"]=workflow;
 return{files,edits,historyRows,manifest_payload_count:keys.length,manifest_payload_paths:keys};
})

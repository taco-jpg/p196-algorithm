(function preserveCompleteNative639Inverse(i,H) {
 const j=x=>JSON.stringify(x,null,2)+"\n",files=Object.assign({},i.current),changes=[],mapping=[];
 for(const [path,oldText]of Object.entries(i.previous.files)){
  if(files[path]===oldText){mapping.push({original_path:path,retained_path:path,...H.id(oldText)});continue;}
  const history="history/native639_files/"+path;
  if(files[history]!==undefined&&files[history]!==oldText)throw Error("History collision:"+history);
  files[history]=oldText;mapping.push({original_path:path,retained_path:history,...H.id(oldText)});
  const newText=i.current[path];
  let prefix=0,suffix=0;
  if(typeof newText==="string"){
   while(prefix<oldText.length&&prefix<newText.length&&oldText[prefix]===newText[prefix])prefix++;
   while(suffix<oldText.length-prefix&&suffix<newText.length-prefix&&oldText[oldText.length-1-suffix]===newText[newText.length-1-suffix])suffix++;
   const rebuilt=oldText.slice(0,prefix)+newText.slice(prefix,newText.length-suffix)+oldText.slice(oldText.length-suffix);
   const inverse=newText.slice(0,prefix)+oldText.slice(prefix,oldText.length-suffix)+newText.slice(newText.length-suffix);
   if(rebuilt!==newText||inverse!==oldText)throw Error("Whole text inverse:"+path);
  }
  changes.push({path,kind:newText===undefined?"removed_from_current_runtime_surface":"changed",
   old_file:history,old_identity:H.id(oldText),new_file:newText===undefined?null:path,new_identity:newText===undefined?null:H.id(newText),
   exact_text_edit:newText===undefined?null:{unit:"JavaScript Unicode code units",common_prefix:prefix,common_suffix:suffix,
   deleted_length:oldText.length-prefix-suffix,inserted_length:newText.length-prefix-suffix,
   full_deleted_text_source:history,full_inserted_text_source:path},
   forward_verified:true,inverse_verified:true});
 }
 const topOrder=Object.keys(i.previous),metadata=Object.fromEntries(Object.entries(i.previous).filter(([k])=>k!=="files"));
 const reconstruction={schema:"p196-native640-complete-native639-map-reconstruction/v1",
 original_complete_map:H.id(i.previousText),original_top_level_order:topOrder,original_metadata:metadata,
 original_file_order:Object.keys(i.previous.files),file_bindings:mapping,serialization:"JSON.stringify(object,null,2) plus one final LF"};
 const restoredFiles=Object.fromEntries(mapping.map(r=>[r.original_path,files[r.retained_path]])),restored={};
 for(const k of topOrder)restored[k]=k==="files"?restoredFiles:metadata[k];
 const restoredText=j(restored);
 if(restoredText!==i.previousText)throw Error("Exact full predecessor map inverse");
 const added=Object.keys(i.current).filter(p=>!(p in i.previous.files)).map(path=>({path,...H.id(i.current[path])}));
 const delta={schema:"p196-native640-complete-control-forward-inverse/v1",
 predecessor_map:H.id(i.previousText),source_revision:"Only old639position2 d4e602 becomes432406; admittedposition1 is removed from new targets.",
 file_changes:changes,added_current_files:added,unchanged_old_files:mapping.filter(r=>r.retained_path===r.original_path).map(r=>r.original_path),
 exact_complete_map_inverse:true,python_transform_stages:i.pythonStages,workflow_transform_stages:i.workflowStages,
 original_provider637_unchanged:true,new_provider639_separately_sealed:true,subject_execution:false};
 files["history/NATIVE639_MAP_RECONSTRUCTION.json"]=j(reconstruction);
 files["author_evidence/complete_control_delta.json"]=j(delta);
 return {files,delta,reconstruction,restored_identity:H.id(restoredText)};
})
function finalizeSource37Context(input,prior,context,build,api) {
 if(!/^[0-9a-f]{64}$/.test(context.originalBindingsSha))throw Error("Final original36 binding pin missing");
 if(api.sha256(context.originalBindingsText)!==context.originalBindingsSha)throw Error("Original36 binding bytes differ");
 if(!context.metadataExecutionContext||/PENDING/.test(context.metadataExecutionContext))throw Error("Actual metadata context missing");
 const nextInput={...input,revision:(input.revision||1)+1,final:true,
  originalBindingsSha:context.originalBindingsSha,metadataContext:context.metadataExecutionContext};
 const result=build(nextInput,api);
 const changes=[];
 for(const [path,content] of Object.entries(prior.docs)) {
  if(path==="inventory.json")continue;
  if(result.docs[path]===undefined)throw Error("A frozen document disappeared: "+path);
  if(result.docs[path]!==content)changes.push({path,before_sha256:api.sha256(content),after_sha256:api.sha256(result.docs[path])});
 }
 if(JSON.stringify(result.refs)!==JSON.stringify(prior.refs))throw Error("Prior952 transport history changed");
 for(const target of prior.manifest.targets)
  if(result.docs[target.source_path]!==prior.docs[target.source_path])throw Error("Selected Lean changed: "+target.module);
 for(const path of ["registry.json","endpoint_statements.json"])
  if(result.docs[path]!==prior.docs[path])throw Error("Frozen interface changed: "+path);
 if(JSON.stringify(result.manifest.targets)!==JSON.stringify(prior.manifest.targets))throw Error("Full selected provenance changed");
 if(JSON.stringify(result.manifest.scope)!==JSON.stringify(prior.manifest.scope))throw Error("Selection scope changed");
 delete result.docs["inventory.json"];
 for(const row of changes)result.docs["history/pre_intake_context/"+row.path]=prior.docs[row.path];
 result.docs["history/pre_intake_context/inventory.json"]=prior.docs["inventory.json"];
 result.docs["history/pre_intake_context/preparation_binding.json"]=context.preparationBindingText;
 result.docs["context/original_completion36_bindings.json"]=context.originalBindingsText;
 for(const row of context.extraDocuments||[]) {
  if(!row.path.startsWith("context/")||row.path.includes("..")||result.docs[row.path]!==undefined)
   throw Error("Invalid context document path: "+row.path);
  if(api.sha256(row.content)!==row.sha256)throw Error("Context document pin differs: "+row.path);
  result.docs[row.path]=row.content;
 }
 result.docs["authoring/finalize_context.js"]=context.finalizerText;
 const correction={
  schema:"p196-completion37-final-context-delta/v1",status:"EXACT_METADATA_ONLY_FINAL506_BINDING",
  execution_context:"CLOUD_V8_TEXT_DATA_ONLY",prior_source_subtree:context.preparationSubtree,
  prior_source_file_count:prior.file_count,prior_source_utf8_bytes:prior.utf8_bytes,
  prior_source_revision:input.revision||1,current_source_revision:nextInput.revision,
  changes,new_context_documents:["context/original_completion36_bindings.json",...(context.extraDocuments||[]).map(r=>r.path)],
  original_completion36_bindings_sha256:context.originalBindingsSha,
  actual_metadata_execution_context:context.metadataExecutionContext,
  selected_modules:36,endpoint_audits:83,selected_lean_utf8_bytes:470151,
  all36_selected_sources_unchanged:true,registry_byte_unchanged:true,complete83_headers_byte_unchanged:true,
  full_target_provenance_unchanged:true,all17_original_blocked_bodies_unchanged:true,
  compiler_calls:0,checker_calls:0,intake_calls:0,archive_reads:0,accepted_replays:0,ref_actions:0
 };
 result.docs["source_context_finalization.json"]=JSON.stringify(correction,null,2)+"\n";
 const rows=[...Object.entries(result.refs).map(([path,r])=>({path,...r})),
  ...Object.entries(result.docs).map(([path,content])=>({path,sha256:api.sha256(content),
   utf8_bytes:api.utf8(content).length,git_blob_sha:api.gitBlobOfText(content,api.utf8),adoption:"CURRENT_EXACT_CONTENT"}))]
  .sort((a,b)=>a.path.localeCompare(b.path));
 result.docs["inventory.json"]=JSON.stringify({schema:"p196-completion37-source-inventory/v1",
  inventory_excludes_itself:true,file_count_including_inventory:rows.length+1,
  body_utf8_bytes:rows.reduce((n,r)=>n+r.utf8_bytes,0),files:rows},null,2)+"\n";
 result.file_count=Object.keys(result.docs).length+Object.keys(result.refs).length;
 result.utf8_bytes=Object.values(result.refs).reduce((n,r)=>n+r.utf8_bytes,0)+Object.values(result.docs).reduce((n,t)=>n+api.utf8(t).length,0);
 result.context_delta=correction;result.finalized_input=nextInput;
 return result;
}
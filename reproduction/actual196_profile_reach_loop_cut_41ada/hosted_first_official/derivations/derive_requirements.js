/* Source-only exact locator assembly; no source reconstruction, restore, or proof call. */
function(original,layout,remoteRows,manifest,raw,reviewRows){
 const root="/workspace/scratch/41adaf5a294f",d=root+"/profile_reach_loop_cut/first_compile";
 const req=JSON.parse(JSON.stringify(original)),destinations=new Map(req.destinations.map(r=>[r.path,r])),bySource=new Map(remoteRows.map(r=>[r.path,r]));
 const added=[],duplicates=[];
 const commit="9a892c3a55115a8d34a022dcdad1148cbeb05463",prefix="reproduction/actual196_profile_reach_loop_cut_41ada/first_official_preparation";
 function add(path,row,origin){
  if(!path.startsWith(root+"/")||path.includes("\\")||path.split("/").includes(".."))throw Error("Destination "+path);
  const source=bySource.get(row.source_package_path),blob=row.git_blob||source?.git_blob;
  if(!/^[a-f0-9]{40}$/.test(blob)||!/^[a-f0-9]{64}$/.test(row.sha256)||!Number.isSafeInteger(row.bytes)||row.bytes<0)throw Error("Descriptor "+path);
  const old=destinations.get(path);if(old){if(old.sha256!==row.sha256||old.bytes!==row.bytes)throw Error("Original destination conflict "+path);duplicates.push({path,origin});return;}
  if(req.contents[row.sha256]){if(req.contents[row.sha256].bytes!==row.bytes)throw Error("Content conflict");}
  else req.contents[row.sha256]={kind:"git_blob",repository:"taco-jpg/p196-algorithm",blob,sha256:row.sha256,bytes:row.bytes,commit,path:prefix+"/"+row.source_package_path};
  destinations.set(path,{path,sha256:row.sha256,bytes:row.bytes,content_key:row.sha256});
  added.push({path,sha256:row.sha256,bytes:row.bytes,git_blob:blob,source_package_path:row.source_package_path,origin});
 }
 for(const[path,row]of Object.entries(layout.aliases))add(path,row,"EXACT_REVIEWED_LOOP_CUT_ALIAS");
 for(const row of layout.same_packet_integrity_inputs){const p=row.source_package_path,desc=p==="manifest.json"?raw.manifest:manifest.files.find(row=>row.path===p);add(row.destination,{...desc,source_package_path:p},"EXACT_FREEZER_SOURCE_INTEGRITY_INPUT");}
 req.schema="p196-profile-reach-loop-cut-hosted-first-official-restoration-requirements-v1";
 req.status="SOURCE_ONLY_EXACT_ACCEPTED_AND_ORIGINAL_COMPILED_BYTES_NO_EXECUTION";
 req.destinations=[...destinations.values()].sort((a,b)=>a.path<b.path?-1:a.path>b.path?1:0);
 req.contents=Object.fromEntries(Object.entries(req.contents).sort(([a],[b])=>a<b?-1:a>b?1:0));
 req.required_paths=req.destinations.length;req.distinct_payloads=Object.keys(req.contents).length;
 req.required_bytes=req.destinations.reduce((s,x)=>s+x.bytes,0);req.unique_bytes=Object.values(req.contents).reduce((s,x)=>s+x.bytes,0);
 req.compile_preparation_commit="d308d1e8c7bdcdc50354444531f1c904cf64d94f";
 req.execution_inputs_sha256="03491d3cff74d04d8e8f75fc1fc9836138dcaa9b8024e20cd3725beda38fb4b1";
 req.new_target_object_in_inputs=true;req.compiled_target_restored_without_recompile=true;
 req.original_protected_paths=1040;req.original_compile_protected_paths=1041;
 req.original_compiled_result="efbea1fff78df79778657881dd43ae1d9057a5ca";
 req.root_compiled_only_review_sha256="8fe78bd9464c5fb0a864dd32ad74b4d7084972e054a498be022a509f43c1a513";
 req.new_runtime_destination=d+"/hosted_official_runtime";
 req.original_runtime_ready={path:d+"/hosted_runtime/NATIVE_RUNTIME_READY.json",sha256:"848cd133ad08c6d16084798a208a687261a665f102573422acf31e26d21efafe",bytes:3923};
 req.original_loop_cut_artifact_reopened=false;req.original_loop_cut_member_reads=0;req.official_wrapper_calls=0;
 req.original_zero_compiler_failure_retained=true;req.original_failed_workflow_run=51802359926;
 req.original_failed_workflow_compiler_calls=0;req.original_custody_mode="SELECTED_ORIGINAL_STDOUT_BYTES";
 delete req.local_installation_state;delete req.local_target_compiler_dispatched;
 for(const x of original.destinations)if(JSON.stringify(x)!==JSON.stringify(destinations.get(x.path)))throw Error("Original path altered "+x.path);
 for(const[h,row]of Object.entries(original.contents))if(JSON.stringify(row)!==JSON.stringify(req.contents[h]))throw Error("Original payload descriptor altered "+h);
 if(req.destinations.some(r=>r.path===req.new_runtime_destination||r.path.startsWith(req.new_runtime_destination+"/")))throw Error("Fresh runtime collision");
 return{requirements:req,derivation:{schema:"p196-loop-cut-first-official-requirements-source-derivation-v1",status:"SOURCE_ONLY_NO_RESTORATION",original_paths:1040,original_payloads:695,all_original_rows_and_locators_unchanged:true,new_destinations:added,new_destination_count:added.length,exact_duplicates:duplicates,required_paths:req.required_paths,distinct_payloads:req.distinct_payloads,original_freezer_layout_commit:commit,proof_calls:0,restoration_calls:0,original_archive_reads:0}};
}

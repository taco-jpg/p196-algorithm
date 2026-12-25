/* Source-only exact locator assembly; no source reconstruction, restore, or proof call. */
function(original,layout,remoteRows,manifest,raw,reviewRows){
 const root="/workspace/scratch/41adaf5a294f",d=root+"/profile_rank_exactness/first_compile";
 const req=JSON.parse(JSON.stringify(original)),destinations=new Map(req.destinations.map(r=>[r.path,r])),bySource=new Map(remoteRows.map(r=>[r.path,r]));
 const added=[],duplicates=[];
 const commit="5187aaa540260bf7eb51c3cf67e8eccedb507267",prefix="reproduction/actual196_profile_rank_exactness_41ada/first_official_preparation";
 function add(path,row,origin){
  if(!path.startsWith(root+"/")||path.includes("\\")||path.split("/").includes(".."))throw Error("Destination "+path);
  const source=bySource.get(row.source_package_path),blob=row.git_blob||source?.git_blob;
  if(!/^[a-f0-9]{40}$/.test(blob)||!/^[a-f0-9]{64}$/.test(row.sha256)||!Number.isSafeInteger(row.bytes)||row.bytes<0)throw Error("Descriptor "+path);
  const old=destinations.get(path);if(old){if(old.sha256!==row.sha256||old.bytes!==row.bytes)throw Error("Original destination conflict "+path);duplicates.push({path,origin});return;}
  if(req.contents[row.sha256]){if(req.contents[row.sha256].bytes!==row.bytes)throw Error("Content conflict");}
  else req.contents[row.sha256]={kind:"git_blob",repository:"taco-jpg/p196-algorithm",blob,sha256:row.sha256,bytes:row.bytes,...(row.source_commit?{commit:row.source_commit}:{}),...(row.source_repository_path?{path:row.source_repository_path}:{})};
  destinations.set(path,{path,sha256:row.sha256,bytes:row.bytes,content_key:row.sha256});
  added.push({path,sha256:row.sha256,bytes:row.bytes,git_blob:blob,source_package_path:row.source_package_path,origin});
 }
 for(const[path,row]of Object.entries(layout.aliases))add(path,row,"EXACT_REVIEWED_RANK_EXACTNESS_ALIAS");
 req.schema="p196-profile-rank-exactness-hosted-first-official-restoration-requirements-v1";
 req.status="SOURCE_ONLY_EXACT_ACCEPTED_AND_ORIGINAL_COMPILED_BYTES_NO_EXECUTION";
 req.destinations=[...destinations.values()].sort((a,b)=>a.path<b.path?-1:a.path>b.path?1:0);
 req.contents=Object.fromEntries(Object.entries(req.contents).sort(([a],[b])=>a<b?-1:a>b?1:0));
 req.required_paths=req.destinations.length;req.distinct_payloads=Object.keys(req.contents).length;
 req.required_bytes=req.destinations.reduce((s,x)=>s+x.bytes,0);req.unique_bytes=Object.values(req.contents).reduce((s,x)=>s+x.bytes,0);
 req.compile_preparation_commit="8a490135fbdc3807ba3431e6abddfbc93e701ec0";
 req.execution_inputs_sha256="b8f5d3d1e3b012af2e853ca89d7004c7f7ad163c6198e35fb9c788fbff4f7fe8";
 req.new_target_object_in_inputs=true;req.compiled_target_restored_without_recompile=true;
 req.original_protected_paths=1180;req.original_compile_protected_paths=1181;
 req.original_compiled_result="8f0676298da7bd7553f97c5e3b63ee5f53df6d81";
 req.root_compiled_only_review_sha256="2c78d4dedcf8df4c5f39a230d5f0419ef4273e7350996f8eefa3011ad0bbf78f";
 req.new_runtime_destination=d+"/hosted_official_runtime";
 req.original_runtime_ready={path:d+"/hosted_runtime/NATIVE_RUNTIME_READY.json",sha256:"fecd5a336b19b8cec46fc7c6779184c9cd54edce06f0c8ea17ca8961ca984b88",bytes:3923};
 req.original_rank_exactness_artifact_reopened=false;req.original_rank_exactness_member_reads=0;req.official_wrapper_calls=0;
 req.original_source_history_retained=true;req.original_custody_mode="SELECTED_ORIGINAL_STDOUT_BYTES";
 delete req.local_installation_state;delete req.local_target_compiler_dispatched;
 for(const x of original.destinations)if(JSON.stringify(x)!==JSON.stringify(destinations.get(x.path)))throw Error("Original path altered "+x.path);
 for(const[h,row]of Object.entries(original.contents))if(JSON.stringify(row)!==JSON.stringify(req.contents[h]))throw Error("Original payload descriptor altered "+h);
 if(req.destinations.some(r=>r.path===req.new_runtime_destination||r.path.startsWith(req.new_runtime_destination+"/")))throw Error("Fresh runtime collision");
 return{requirements:req,derivation:{schema:"p196-rank-exactness-first-official-requirements-source-derivation-v1",status:"SOURCE_ONLY_NO_RESTORATION",original_paths:1180,original_payloads:774,all_original_rows_and_locators_unchanged:true,new_destinations:added,new_destination_count:added.length,exact_duplicates:duplicates,required_paths:req.required_paths,distinct_payloads:req.distinct_payloads,original_freezer_layout_commit:commit,proof_calls:0,restoration_calls:0,original_archive_reads:0}};
}

/* Source-only exact locator assembly; no source reconstruction, restore, or proof call. */
function(original,layout,remoteRows,manifest,raw,reviewRows){
 const root="/workspace/scratch/41adaf5a294f",d=root+"/profile_transition_image/first_compile";
 const req=JSON.parse(JSON.stringify(original)),destinations=new Map(req.destinations.map(r=>[r.path,r])),bySource=new Map(remoteRows.map(r=>[r.path,r]));
 const added=[],duplicates=[];
 const commit="e6552e441ae790dd6e397f3e76e5dc7883c23383",prefix="reproduction/actual196_profile_transition_image_41ada/first_official_preparation";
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
 for(const[path,row]of Object.entries(layout.aliases))add(path,row,"EXACT_REVIEWED_TRANSITION_IMAGE_ALIAS");
 for(const row of layout.same_packet_integrity_inputs){const p=row.source_package_path,desc=p==="manifest.json"?raw.manifest:manifest.files.find(row=>row.path===p);add(row.destination,{...desc,source_package_path:p},"EXACT_FREEZER_SOURCE_INTEGRITY_INPUT");}
 req.schema="p196-profile-transition-image-hosted-first-official-restoration-requirements-v1";
 req.status="SOURCE_ONLY_EXACT_ACCEPTED_AND_ORIGINAL_COMPILED_BYTES_NO_EXECUTION";
 req.destinations=[...destinations.values()].sort((a,b)=>a.path<b.path?-1:a.path>b.path?1:0);
 req.contents=Object.fromEntries(Object.entries(req.contents).sort(([a],[b])=>a<b?-1:a>b?1:0));
 req.required_paths=req.destinations.length;req.distinct_payloads=Object.keys(req.contents).length;
 req.required_bytes=req.destinations.reduce((s,x)=>s+x.bytes,0);req.unique_bytes=Object.values(req.contents).reduce((s,x)=>s+x.bytes,0);
 req.compile_preparation_commit="fc3b2591de8f52683fbe79e992d3fe903ef5ab0e";
 req.execution_inputs_sha256="36336ab30a6683770c7e1f3b25c090e9ff577c7a7c9ab80c037842f976853109";
 req.new_target_object_in_inputs=true;req.compiled_target_restored_without_recompile=true;
 req.original_protected_paths=1566;req.original_compile_protected_paths=1567;
 req.original_compiled_result="f44d422430f7872cca87710d3b05c1f4420fbe87";
 req.root_compiled_only_review_sha256="f15a83daf3f5459b5d9c5c863309d88effae9c5ad8c429a4058f2aaf258d3afa";
 req.new_runtime_destination=d+"/hosted_official_runtime";
 req.original_runtime_ready={path:d+"/hosted_runtime/NATIVE_RUNTIME_READY.json",sha256:"d797eee0f93d2876068777c0bf9b17033a6596e07553de0e76eb75b5a730b3ca",bytes:3943};
 req.original_transition_image_artifact_reopened=false;req.original_transition_image_member_reads=0;req.official_wrapper_calls=0;
 req.original_custody_mode="SELECTED_ORIGINAL_STDOUT_BYTES";
 delete req.local_installation_state;delete req.local_target_compiler_dispatched;
 for(const x of original.destinations)if(JSON.stringify(x)!==JSON.stringify(destinations.get(x.path)))throw Error("Original path altered "+x.path);
 for(const[h,row]of Object.entries(original.contents))if(JSON.stringify(row)!==JSON.stringify(req.contents[h]))throw Error("Original payload descriptor altered "+h);
 if(req.destinations.some(r=>r.path===req.new_runtime_destination||r.path.startsWith(req.new_runtime_destination+"/")))throw Error("Fresh runtime collision");
 return{requirements:req,derivation:{schema:"p196-transition-image-first-official-requirements-source-derivation-v1",status:"SOURCE_ONLY_NO_RESTORATION",original_paths:1566,original_payloads:855,all_original_rows_and_locators_unchanged:true,new_destinations:added,new_destination_count:added.length,exact_duplicates:duplicates,required_paths:req.required_paths,distinct_payloads:req.distinct_payloads,original_freezer_layout_commit:commit,proof_calls:0,restoration_calls:0,original_archive_reads:0}};
}

/* Source-only exact locator assembly; no source reconstruction, restore, or proof call. */
function(original,layout,remoteRows,manifest,raw,reviewRows){
 const root="/workspace/scratch/41adaf5a294f",d=root+"/profile_reach_depth/compile_repair_0001";
 const req=JSON.parse(JSON.stringify(original)),destinations=new Map(req.destinations.map(r=>[r.path,r])),bySource=new Map(remoteRows.map(r=>[r.path,r]));
 const added=[],duplicates=[];
 const commit="7dbca39d98eaf89e0c98279e0e79b2865f848786",prefix="reproduction/actual196_profile_reach_depth_41ada/first_official_preparation";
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
 for(const[path,row]of Object.entries(layout.aliases))add(path,row,"EXACT_REVIEWED_DEPTH_ALIAS");
 for(const row of layout.same_packet_integrity_inputs){const p=row.source_package_path,desc=p==="manifest.json"?raw.manifest:manifest.files[p];add(row.destination,{...desc,source_package_path:p},"EXACT_FREEZER_SOURCE_INTEGRITY_INPUT");}
 req.schema="p196-profile-reach-depth-hosted-first-official-restoration-requirements-v1";
 req.status="SOURCE_ONLY_EXACT_ACCEPTED_AND_ORIGINAL_COMPILED_BYTES_NO_EXECUTION";
 req.destinations=[...destinations.values()].sort((a,b)=>a.path<b.path?-1:a.path>b.path?1:0);
 req.contents=Object.fromEntries(Object.entries(req.contents).sort(([a],[b])=>a<b?-1:a>b?1:0));
 req.required_paths=req.destinations.length;req.distinct_payloads=Object.keys(req.contents).length;
 req.required_bytes=req.destinations.reduce((s,x)=>s+x.bytes,0);req.unique_bytes=Object.values(req.contents).reduce((s,x)=>s+x.bytes,0);
 req.compile_preparation_commit="0a3078842a446cbc25d657dfae9c5b4d9c08c1c2";
 req.execution_inputs_sha256="4019b73395ae6252dd5b6cc074c223d01c0992c7c1592378f3a53a3e287890c6";
 req.new_target_object_in_inputs=true;req.compiled_target_restored_without_recompile=true;
 req.original_protected_paths=819;req.original_compile_protected_paths=820;
 req.original_compiled_result="b69e915905a33639b52cc744f30d6b34d3408990";
 req.root_compiled_only_review_sha256="2b1b565d2783606e32046c76f026fd7065801f30511688ea267fd9ef8f66dcaa";
 req.new_runtime_destination=d+"/hosted_official_runtime";
 req.original_runtime_ready={path:d+"/hosted_runtime/NATIVE_RUNTIME_READY.json",sha256:"f7dade2d0662ac6b3b7f7aefeb21dd85779fbb48e6050d834801431e5200213a",bytes:3953};
 req.original_depth_artifact_reopened=false;req.original_depth_member_reads=0;req.official_wrapper_calls=0;
 req.first_compile_failure_retained=true;req.original_custody_mode="SELECTED_ORIGINAL_STDOUT_BYTES";
 delete req.local_installation_state;delete req.local_target_compiler_dispatched;
 for(const x of original.destinations)if(JSON.stringify(x)!==JSON.stringify(destinations.get(x.path)))throw Error("Original path altered "+x.path);
 for(const[h,row]of Object.entries(original.contents))if(JSON.stringify(row)!==JSON.stringify(req.contents[h]))throw Error("Original payload descriptor altered "+h);
 if(req.destinations.some(r=>r.path===req.new_runtime_destination||r.path.startsWith(req.new_runtime_destination+"/")))throw Error("Fresh runtime collision");
 return{requirements:req,derivation:{schema:"p196-depth-first-official-requirements-source-derivation-v1",status:"SOURCE_ONLY_NO_RESTORATION",original_paths:819,original_payloads:542,all_original_rows_and_locators_unchanged:true,new_destinations:added,new_destination_count:added.length,exact_duplicates:duplicates,required_paths:req.required_paths,distinct_payloads:req.distinct_payloads,original_freezer_layout_commit:commit,proof_calls:0,restoration_calls:0,original_archive_reads:0}};
}

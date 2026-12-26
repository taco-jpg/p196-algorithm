/* Metadata only: exact retained descriptors; never imports or calls a subject program. */
function(input) {
 const clone=x=>JSON.parse(JSON.stringify(x));
 const ROOT='/workspace/scratch/41adaf5a294f',D=ROOT+'/profile_compact_native_witness/compile_repair_0001',G=D+'/official_gate',INTAKE=D+'/original_compile_evidence';
 const req=clone(input.original_requirements), byPath=new Map(req.destinations.map(r=>[r.path,r]));
 const additions=[],existing=clone(req.contents);
 function add(path,row,provenance){
  if(!path.startsWith(ROOT+'/')||path.includes('/../'))throw Error('Owned canonical destination '+path);
  if(!/^[0-9a-f]{64}$/.test(row.sha256)||!Number.isSafeInteger(row.bytes)||row.bytes<0)throw Error('Typed descriptor '+path);
  if(byPath.has(path)){const old=byPath.get(path);if(old.sha256!==row.sha256||old.bytes!==row.bytes)throw Error('Conflicting destination '+path);return;}
  const newRow={path,sha256:row.sha256,bytes:row.bytes,content_key:row.sha256};
  if(!req.contents[row.sha256]){
   if(!/^[0-9a-f]{40}$/.test(row.git_blob))throw Error('Missing exact Git payload '+path);
   req.contents[row.sha256]={kind:'git_blob',repository:'taco-jpg/p196-algorithm',blob:row.git_blob,sha256:row.sha256,bytes:row.bytes,...provenance};
  }else if(req.contents[row.sha256].bytes!==row.bytes)throw Error('Content size conflict');
  byPath.set(path,newRow);additions.push({path,sha256:row.sha256,bytes:row.bytes,...provenance});
 }
 const prep={commit:input.phase_commit,path:input.phase_prefix};
 for(const row of input.phase_files)add(D+'/original_hosted_compile_source/'+row.path,row,{commit:prep.commit,path:prep.path+'/'+row.path});
 const phaseMap=new Map(input.phase_files.map(r=>[r.path,r]));
 for(const row of input.compile_plan.compile_source_files){
  const original=phaseMap.get('compile_source/'+row.path);if(!original||original.sha256!==row.sha256||original.bytes!==row.bytes)throw Error('Actual original compile source descriptor');
  add(D+'/compile_preparation/'+row.path,original,{commit:prep.commit,path:prep.path+'/compile_source/'+row.path});
  if(row.path.startsWith('harness/'))add(D+'/'+row.path,original,{commit:prep.commit,path:prep.path+'/compile_source/'+row.path});
  if(row.path==='first_compile_contract.json')add(D+'/first_compile_contract.json',original,{commit:prep.commit,path:prep.path+'/compile_source/'+row.path});
 }
 for(const row of input.source_inventory.files)add(D+'/prepared_source/'+row.path,row,{commit:input.source_inventory.commit,path:input.source_inventory.prefix+'/'+row.path});
 for(const row of input.freezer_files)add(G+'/'+row.path,row,{commit:input.freezer_commit,path:input.freezer_prefix+'/'+row.path});
 const freezerMap=new Map(input.freezer_files.map(r=>[r.path,r]));
 for(const row of input.freezer_files)if(row.path.startsWith('reference/original_compile_evidence/'))add(INTAKE+'/'+row.path.slice('reference/original_compile_evidence/'.length),row,{commit:input.freezer_commit,path:input.freezer_prefix+'/'+row.path});
 const compiledReview=freezerMap.get('reference/original_compile_evidence/primary.json');
 if(!compiledReview)throw Error('Actual Root primary descriptor missing');
 add(INTAKE+'/primary.json',compiledReview,{commit:input.freezer_commit,path:input.freezer_prefix+'/reference/original_compile_evidence/primary.json'});
 const custodyRoles=new Map(input.custody.raw_bodies.map(r=>[r.role,r]));
 if(custodyRoles.size!==20||input.custody.diagnostic_records.length!==23)throw Error('Genuine closed twenty-body custody');
 for(const record of input.custody.diagnostic_records){
  if(record.status!=='EXACT_RAW_BYTES')continue;
  const row=custodyRoles.get(record.role);if(!row||row.sha256!==record.sha256||row.bytes!==record.bytes||row.original_path!==record.path)throw Error('Genuine original role '+record.role);
  let path=record.path;
  if(path.startsWith('/tmp/p196_profile_compact_native_witness_compile_repair_0001_staging/')){
   path=D+'/compile_history/'+path.slice('/tmp/p196_profile_compact_native_witness_compile_repair_0001_staging/'.length);
  }
  if(!path.startsWith(ROOT+'/'))throw Error('Unexpected original file root '+path);
  add(path,row,{commit:input.original_result_commit,path:row.repository_path});
 }
 const target=ROOT+'/anchored_successor_normalization/native/lean/P196/FoldedDFAMonitor/AnchoredReachableOrder/ProfileCompactNativeWitness';
 for(const [suffix,role]of [['.lean','compiler_stage_source_snapshot'],['.olean','compiler_stage_object']]){
  const row=custodyRoles.get(role);if(!row)throw Error('Genuine target body '+role);
  add(target+suffix,row,{commit:input.original_result_commit,path:row.repository_path});
 }
 const rootCompile=freezerMap.get('reference/first_compile_operations_review.json');
 if(!rootCompile)throw Error('Original corrected compile operations review missing');
 add(D+'/first_compile_operations_review.json',rootCompile,{commit:input.freezer_commit,path:input.freezer_prefix+'/reference/first_compile_operations_review.json'});
 const sourceReview=phaseMap.get('compile_source/independent_source_API_review.json');
 if(!sourceReview)throw Error('Exact repaired source API review missing');
 add(D+'/source_api_review.json',sourceReview,{commit:prep.commit,path:prep.path+'/compile_source/independent_source_API_review.json'});
 for(const path of [ROOT+'/profile_rc_least_witness/official_gate/run_first_replay.py',ROOT+'/profile_rc_least_witness/official_gate/independent_replay_review.json']){
  if(byPath.has(path))continue;
  const row=input.parent_official_requirements.destinations.find(r=>r.path===path);if(!row)throw Error('Canonical accepted Rc alias');
  const payload=input.parent_official_requirements.contents[row.content_key];
  if(!req.contents[row.content_key])req.contents[row.content_key]=clone(payload);
  add(path,{...row,git_blob:payload.blob},{source:'Accepted RankExactness restoration descriptor'});
 }
 const rows=[...byPath.values()].sort((a,b)=>a.path<b.path?-1:a.path>b.path?1:0);
 for(const[k,v]of Object.entries(existing))if(JSON.stringify(req.contents[k])!==JSON.stringify(v))throw Error('Inherited payload locator changed');
 for(const r of input.original_requirements.destinations)if(JSON.stringify(byPath.get(r.path))!==JSON.stringify(r))throw Error('Inherited destination changed');
 for(const[p,digest]of Object.entries(input.actual_receipt.protected_inputs_before))if(!byPath.has(p)||byPath.get(p).sha256!==digest)throw Error('Original complete compile protection missing '+p);
 const runtime=D+'/hosted_official_runtime';
 if(rows.some(r=>r.path===runtime||r.path.startsWith(runtime+'/')))throw Error('Fresh runtime overlaps original protections');
 const out={
 schema:'p196-profile-compact-native-witness-hosted-first-official-restoration-requirements-v1',
 status:'SOURCE_ONLY_EXACT_ACCEPTED_AND_ORIGINAL_COMPILED_BYTES_NO_EXECUTION',
 workspace_root:ROOT,compile_preparation_commit:input.prepared_commit,original_compiled_source_commit:input.original_compile_source_commit,execution_inputs_sha256:input.execution_inputs_sha256,
 accepted_dependencies:90,target_closure:91,required_paths:rows.length,distinct_payloads:Object.keys(req.contents).length,
 required_bytes:rows.reduce((s,r)=>s+r.bytes,0),unique_bytes:Object.values(req.contents).reduce((s,r)=>s+r.bytes,0),
 destinations:rows,contents:req.contents,artifacts:clone(req.artifacts),runtime:clone(req.runtime),
 new_target_object_in_inputs:true,downloads_performed:0,restorations_performed:0,compiler_calls:0,checker_calls:0,old_proof_replays:0,
 compiled_target_restored_without_recompile:true,original_protected_paths:2849,original_compile_protected_paths:2850,
 original_compiled_result:input.original_result_commit,root_compiled_only_review_sha256:compiledReview.sha256,
 new_runtime_destination:runtime,original_runtime_ready:{path:D+'/hosted_runtime/NATIVE_RUNTIME_READY.json',sha256:input.original_ready.sha256,bytes:input.original_ready.bytes},
 original_native_witness_artifact_reopened:false,original_native_witness_member_reads:0,official_wrapper_calls:0,original_source_history_retained:true,
 original_custody_mode:'SELECTED_ORIGINAL_STDOUT_BYTES',
 original_requirements_sha256:input.original_requirements_sha256,original_destinations_and_payload_locators_unchanged:true
 };
 return {requirements:out,additions,original_paths_retained:input.original_requirements.destinations.length,original_payloads_retained:Object.keys(existing).length,subject_calls:0};
}
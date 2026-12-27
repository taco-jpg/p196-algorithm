function finalizeFocused385C01Packet(stage, baseFiles, companionFiles, peerHandoff, findingPin, sources, deltaChecks, pinText) {
  const files={...stage.files}, history=stage.historical;
  const descriptor=path=>({path,...files[path].pin});
  function put(path,raw,existing=false) {
    if(baseFiles[path]&&baseFiles[path].raw!==raw&&!files[history+"/before/"+path])
      files[history+"/before/"+path]={...baseFiles[path],existing:true};
    files[path]={raw,pin:pinText(raw),existing};
  }
  const json=(path,obj)=>put(path,JSON.stringify(obj,null,2)+"\n");
  for(const path of ["source_manifest.json","review_request.json","owned_decoder/review_request.json"])
    files[history+"/before/"+path]={...baseFiles[path],existing:true};
  for(const[path,f]of Object.entries(companionFiles))
    files[history+"/baseline_publication_readback/"+path]={...f,existing:true};
  put(history+"/peer_original_HANDOFF.json",peerHandoff.raw,true);
  for(const [name,row] of [["operations",peerHandoff.data.operations_review],["decoder",peerHandoff.data.decoder_review]])
    files[history+"/peer_original_"+name+"_review.json"]={pin:{bytes:row.bytes,sha256:row.sha256,git_blob:row.git_blob},existing:true};
  put("construction/repair_import_guard_C01.js",sources.build);
  put("construction/finalize_import_guard_C01.js",sources.finalize);
  put("validation/verify_import_guard_C01_delta.js",sources.checker);
  json("validation/import_guard_C01_delta_checks.json",deltaChecks);
  const delta={
    schema:"p196.focused385.import_receipt_guard_correction_C01.v1",
    status:"SOURCE_ONLY_CORRECTION_PENDING_INDEPENDENT_DELTA_REVIEW",
    baseline_commit:"53d096c982d4b857811aabbb4d9a42afcddb52f7",
    baseline_tree:"71d6e6c96bb042aa1baad8db1ec35602fbbf95ae",
    peer_finding:{id:"F385-PEER-C01",path:history+"/peer_finding.json",...findingPin},
    retained_peer_review:{commit:peerHandoff.data.publication.commit,tree:peerHandoff.data.publication.tree,prefix:peerHandoff.data.publication.prefix,total_passes:1961,replayed:0,operations_status:"BLOCKED_BY_C01",decoder_source_status:"PASS"},
    retained_author_checks:{current_data:557,outer_request_bindings:227,replayed:0},
    exact_new_source_deltas:stage.sourceDeltas,
    core_dependencies:stage.core_paths.map(path=>({path,before:baseFiles[path].pin,after:files[path].pin})),
    current_delta_checks:descriptor("validation/import_guard_C01_delta_checks.json"),
    new_delta_passes:deltaChecks.passed,new_delta_failures:deltaChecks.failed,
    source11988_unchanged:true,all14_import_pairs_unchanged:true,
    restoration_paths:38,distinct_payloads:37,compile_protections:39,official_protections:61,
    decoder_source_unchanged:true,producer_source_unchanged:true,
    decoder_binding_change_scope:"Current plan and manifest identities in the review request only.",
    source_program_calls:0,compiler_calls:0,kernel_calls:0,decoder_calls:0,original_calls:0,artifact_calls:0,ref_calls:0,
    actual_source_commit:null,actual_run_id:null,actual_job_id:null,actual_object:null,
    source_only:true,execution_authorized:false,full_kernel_acceptance:false
  };
  json("metadata/import_guard_C01_correction.json",delta);
  put("README.md",baseFiles["README.md"].raw+"\n## Current C01 source correction\n\nThe original 53d096c9 packet and its independent review remain in history. C01 replaces the compile helper's stale accepted-import receipt digest and both 26-path guards with the exact current receipt digest and 28 paths. The helper, compile contract, installer, plan, coordinator and current binding metadata are propagated in order. The target source, accepted imports, restoration maps, official programs, producer and decoder are unchanged. The prior 1,961 independent comparisons and 784 author comparisons are retained without replay; only the new literal and dependent-binding delta is checked. No execution or activation has occurred.\n");
  const manifest=JSON.parse(baseFiles["source_manifest.json"].raw);
  manifest.retained_custody.baseline_source_commit=delta.baseline_commit;
  manifest.retained_custody.current_metadata_checks_status="PRESERVED_BASELINE_53d096c9_EVIDENCE_NOT_REEXECUTED";
  manifest.retained_custody.baseline_outer_checks=227;
  manifest.retained_custody.independent_original_review=delta.retained_peer_review;
  manifest.current_C01_correction=descriptor("metadata/import_guard_C01_correction.json");
  manifest.current_C01_delta_checks=descriptor("validation/import_guard_C01_delta_checks.json");
  manifest.program_derivation_summary={programs:10,operations:137,substitutions:196,incremental_source_operations:5};
  const excluded=new Set(["source_manifest.json","review_request.json","owned_decoder/review_request.json"]);
  manifest.files=Object.entries(files).filter(([path])=>!excluded.has(path)).map(([path,f])=>({path,mode:"100644",...f.pin})).sort((a,b)=>a.path.localeCompare(b.path));
  manifest.file_count=manifest.files.length;
  json("source_manifest.json",manifest);
  const oldToNew=new Map();
  for(const path of [...stage.core_paths,"metadata/program_source_derivations.json","source_manifest.json"])
    oldToNew.set(baseFiles[path].pin.sha256,files[path].pin.sha256);
  function replaceCurrentStrings(x) {
    if(typeof x==="string")return oldToNew.get(x)||x;
    if(Array.isArray(x))return x.map(replaceCurrentStrings);
    if(!x||typeof x!=="object")return x;
    const out={};for(const[k,v]of Object.entries(x))out[k]=replaceCurrentStrings(v);
    if(typeof x.path==="string"&&files[x.path]&&baseFiles[x.path]&&x.git_blob===baseFiles[x.path].pin.git_blob)
      return {...out,...files[x.path].pin};
    return out;
  }
  const request=replaceCurrentStrings(JSON.parse(baseFiles["review_request.json"].raw));
  request.source_manifest=descriptor("source_manifest.json");
  request.exact_derivation=descriptor("metadata/program_source_derivations.json");
  request.current_metadata_comparisons=descriptor("validation/import_guard_C01_delta_checks.json");
  request.current_metadata_checker=descriptor("validation/verify_import_guard_C01_delta.js");
  request.current_author_comparisons={passed:deltaChecks.passed,failed:deltaChecks.failed,checker_invocations:1,source_program_evaluations:0,old_checks_replayed:0,scope:"Only C01 changed literals and dependent identities"};
  request.retained_comparisons.baseline_author_metadata=557;
  request.retained_comparisons.baseline_author_outer=227;
  request.retained_comparisons.independent_original_53d096c9=1961;
  request.correction_history.findings.push("F385-PEER-C01");
  request.correction_history.current_delta=descriptor("metadata/import_guard_C01_correction.json");
  request.correction_history.independent_delta_acceptance_pending=true;
  request.review_scope=[
    "Adopt the retained original review ac87f5eae0d4015ecd242a5d1323b4f0723948c1 and its 1,961 passing comparisons without replay.",
    "Review only the three C01 helper literals, exact forward/inverse new source substitutions, and dependent contract/installer/plan/coordinator identities.",
    "Bind every current operations and decoder field to this corrected immutable packet; the source11988, 14 accepted pairs, all counts, resource limits and both helper aliases remain unchanged.",
    "The decoder algorithm, producer, official programs and all original intake scopes remain unchanged and uninvoked."
  ];
  json("review_request.json",request);
  const decoder=replaceCurrentStrings(JSON.parse(baseFiles["owned_decoder/review_request.json"].raw));
  decoder.source_manifest=descriptor("source_manifest.json");
  decoder.current_data_checks=descriptor("validation/import_guard_C01_delta_checks.json");
  decoder.current_C01_correction=descriptor("metadata/import_guard_C01_correction.json");
  decoder.retained_current_decoder_source_review={commit:peerHandoff.data.publication.commit,prefix:peerHandoff.data.publication.prefix,...peerHandoff.data.decoder_review,packet_alias:history+"/peer_original_decoder_review.json",replayed:false};
  decoder.review_scope=[
    "Retain the existing exact decoder/producer source verdict and all 49 original fields without rerunning its source validation.",
    "Review only the new current plan and manifest identities introduced by the C01 helper correction, with all actual fields still null.",
    "No decoder, producer, fixture, original or proof invocation is authorized."
  ];
  json("owned_decoder/review_request.json",decoder);
  return {...stage,files,manifest,request,decoder_request:decoder,correction:delta};
}

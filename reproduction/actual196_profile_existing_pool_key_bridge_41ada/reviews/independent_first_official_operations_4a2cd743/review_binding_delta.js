function reviewExistingPoolDecoderBindingChild(base,child,H) {
  const checks=[],check=(id,ok)=>checks.push({id,pass:ok===true}),J=x=>JSON.parse(x.raw),eq=(a,b)=>H.json(a)===H.json(b);
  const before=base.files,after=child.files,p=J(before["plan.json"]),q=J(after["plan.json"]),m=J(after.manifest),oldM=J(base.manifest),tree=J(after.tree),commit=J(after.commit);
  check("exact-child",commit.sha===child.config.commit&&commit.sha==="4a2cd74319cdda8b22c48e5c96195821880976ee");
  check("single-reviewed-parent",eq(commit.parents.map(x=>x.sha),["bf1d37153538859f28c7a7dc237014d5611d59a1"]));
  check("exact-root-tree",commit.tree.sha===child.config.root_tree);
  check("exact-owned-tree",tree.sha===child.config.owned_tree&&tree.truncated===false);
  check("manifest-count",m.files.length===3256&&new Set(m.files.map(x=>x.path)).size===3256&&tree.tree.filter(x=>x.type==="blob").length===3257);
  const treeMap=new Map(tree.tree.map(x=>[x.path,x])),oldRows=new Map(oldM.files.map(x=>[x.path,x])),currentRows=new Map(m.files.map(x=>[x.path,x]));
  for(const row of m.files){const t=treeMap.get(row.path);check("current-identity:"+row.path,t?.sha===row.git_blob&&t?.size===row.bytes&&t?.type==="blob"&&t?.mode==="100644");}
  check("manifest-self",treeMap.get("source_manifest.json")?.sha===after.manifest.id.git_blob);
  const allowedChanged=["plan.json","run_first_official.py","review_request.json","derivations/run_first_official.py.json","metadata/source_checks.json","metadata/source_fixture_contract.json"];
  const custody=J(before["original_compile_evidence/decoded_custody.json"]);
  for(const row of oldM.files)if(!allowedChanged.includes(row.path)){
    const current=currentRows.get(row.path);
    check("unchanged-base:"+row.path,!!current&&["path","sha256","bytes","git_blob"].every(key=>current[key]===row[key]));
    const differences=Object.keys({...row,...current}).filter(key=>!eq(row[key],current[key]));
    if(differences.length){
      check("annotation-only:"+row.path,eq(differences.sort(),["original_path","role"])&&row.path.startsWith("original_compile_evidence/")&&!("role" in current)&&!("original_path" in current));
      const original=custody.files.find(x=>x.role===row.role);
      check("annotation-retained-in-custody:"+row.path,original?.original_path===row.original_path&&original?.sha256===row.sha256&&original?.bytes===row.bytes&&original?.git_blob===row.git_blob);
    }
  }
  const expectedAdded=["derivations/decoder_peer_binding.json","independent_decoder_source_review.json","history/decoder_peer_binding_0001/derivations/run_first_official.py.json","history/decoder_peer_binding_0001/metadata/source_checks.json","history/decoder_peer_binding_0001/metadata/source_fixture_contract.json","history/decoder_peer_binding_0001/plan.json","history/decoder_peer_binding_0001/review_request.json","history/decoder_peer_binding_0001/run_first_official.py","history/decoder_peer_binding_0001/source_manifest.json"];
  check("nine-added-rows",eq(m.files.filter(x=>!oldRows.has(x.path)).map(x=>x.path).sort(),expectedAdded.slice().sort()));
  for(const path of [...allowedChanged,"source_manifest.json"]){const original=path==="source_manifest.json"?base.manifest.id:oldRows.get(path),history=currentRows.get("history/decoder_peer_binding_0001/"+path);check("retained-original:"+path,history?.sha256===original.sha256&&history?.bytes===original.bytes&&history?.git_blob===original.git_blob);}
  const planInverse={...q,diagnostic_decoder_peer_commit:null,diagnostic_decoder_peer_sha256:null};
  check("only-two-plan-fields",eq(planInverse,p));
  check("exact-peer-commit",q.diagnostic_decoder_peer_commit==="04a82eee7a4d29b1d4df80e16a889fabb91b827a");
  check("exact-peer-sha",q.diagnostic_decoder_peer_sha256==="1d6db632812ff879158fe45d0893f28cf7b154c4fb55300477cf9d5aa058dc0d");
  const peerLiteral1='"diagnostic_decoder_peer_commit": "'+q.diagnostic_decoder_peer_commit+'"',peerLiteral2='"diagnostic_decoder_peer_sha256": "'+q.diagnostic_decoder_peer_sha256+'"';
  check("exact-plan-text-inverse",after["plan.json"].raw.replace(peerLiteral1,'"diagnostic_decoder_peer_commit": null').replace(peerLiteral2,'"diagnostic_decoder_peer_sha256": null')===before["plan.json"].raw);
  const oldCoordinator=before["run_first_official.py"].raw,newCoordinator=after["run_first_official.py"].raw,from=before["plan.json"].id.sha256,to=after["plan.json"].id.sha256;
  check("coordinator-one-literal",oldCoordinator.split(from).length===2&&oldCoordinator.replace(from,to)===newCoordinator&&newCoordinator.replace(to,from)===oldCoordinator);
  const delta=J(after["derivations/decoder_peer_binding.json"]);
  check("one-operation",delta.coordinator_derivation.operation_count===1&&delta.coordinator_derivation.replacement_count===1&&delta.parent_commit===commit.parents[0].sha);
  check("delta-pins",delta.coordinator_derivation.parent_sha256===before["run_first_official.py"].id.sha256&&delta.coordinator_derivation.output_sha256===after["run_first_official.py"].id.sha256);
  const priorD=J(before["derivations/run_first_official.py.json"]),newD=J(after["derivations/run_first_official.py.json"]);
  check("cumulative-derivation",eq(newD.operations.slice(0,-1),priorD.operations)&&eq(newD.operations.at(-1),delta.coordinator_derivation.operations[0])&&newD.operation_count===priorD.operation_count+1&&newD.replacement_count===priorD.replacement_count+1);
  const request=J(after.request),oldRequest=J(base.request);
  check("review-consumers-unchanged",eq(request.required_fields,oldRequest.required_fields)&&request.required_fields.length===26&&request.required_status===oldRequest.required_status&&request.required_hosted_status===oldRequest.required_hosted_status);
  const expected={...oldRequest.expected_current_review_bindings,hosted_plan_sha256:after["plan.json"].id.sha256,coordinator_sha256:after["run_first_official.py"].id.sha256};
  check("dependent-review-pins",eq(request.expected_current_review_bindings,expected));
  const peer=J(after["independent_decoder_source_review.json"]);
  check("raw-genuine-decoder-peer",after["independent_decoder_source_review.json"].id.git_blob==="e7ed114668b20a8775738ad39cbd5b969f3534ca"&&peer.status==="PASS_PROFILE_EXISTING_POOL_KEY_BRIDGE_OWNED_FIRST_OFFICIAL_STDOUT_DECODER_SOURCE"&&peer.decoder_sha256===q.diagnostic_decoder_source_sha256&&peer.producer_sha256===q.diagnostic_printer_sha256);
  check("peer-request-bound",request.matching_decoder.source_peer_pending===false&&request.matching_decoder.peer_commit===q.diagnostic_decoder_peer_commit&&request.matching_decoder.peer_sha256===q.diagnostic_decoder_peer_sha256);
  for(const row of J(after["metadata/source_fixture_contract.json"]).entries){const actual=currentRows.get(row.path);check("current-fixture:"+row.path,actual?.sha256===row.sha256&&actual?.bytes===row.bytes&&actual?.git_blob===row.git_blob);}
  for(const item of child.readbacks)check("raw-readback:"+item.path,item.exact===true);
  check("all16-changed-readbacks",child.readbacks.length===16);
  for(const key of ["official_plan_sha256","wrapper_sha256","requirements_sha256","restorer_sha256","freezer_sha256","helper_sha256","workflow_sha256","diagnostic_printer_sha256","source_sha256","object_sha256","compile_receipt_sha256"])check("unchanged-boundary:"+key,q[key]===p[key]);
  check("no-subject",delta.subject_calls===0&&delta.decoder_calls===0&&delta.original_log_calls===0&&delta.original_archive_calls===0);
  return {schema:"p196-existing-pool-independent-decoder-binding-delta-review-v1",status:checks.every(x=>x.pass)?"PASS_SOURCE_METADATA_ONLY":"FAIL_SOURCE_METADATA_ONLY",check_count:checks.length,failed:checks.filter(x=>!x.pass),checks,adopted_base_source_checks:6097,adopted_base_data_checks:25456,source_only:true,subject_calls:0,decoder_calls:0,freezer_calls:0,proof_calls:0,original_intake_calls:0};
}
return reviewExistingPoolDecoderBindingChild;
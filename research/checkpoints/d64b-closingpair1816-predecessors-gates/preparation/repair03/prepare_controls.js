function prepareHead1816ProofRepair03(input, identity) {
  const clone=x=>JSON.parse(JSON.stringify(x));
  const require=(ok,message)=>{if(!ok)throw new Error(message);};
  const json=x=>JSON.stringify(x,null,2)+"\n";
  const oldManifest=JSON.parse(input.oldManifestRaw),oldClosure=JSON.parse(input.oldClosureRaw),oldPacket=JSON.parse(input.oldPacketRaw);
  const newSource=identity(input.newSourceRaw),oldSource=identity(input.oldSourceRaw),peer=JSON.parse(input.sourcePeerRaw);
  const control=oldManifest.control_path,sourcePath="lean/P196/N228ClosingPair1816/Predecessors.lean",module="P196.N228ClosingPair1816.Predecessors";
  require(oldPacket.candidate.commit===input.failedCommit,"failed parent mismatch");
  require(oldManifest.base_commit===input.canonicalBase,"base changed");
  require(peer.status==="PASS_SOURCE_SEMANTICS_CANONICAL_REQUIRED","source peer not PASS");
  require(peer.source_sha256===newSource.sha256,"source peer not exact");
  require(oldManifest.modules[module].git_blob===oldSource.git_blob,"old source mismatch");
  require(Object.keys(oldManifest.modules).length===78&&oldManifest.baseline_modules.length===77,"closure count changed");
  require(oldManifest.new_modules.length===1&&oldManifest.new_modules[0]===module,"selected source changed");
  require(oldManifest.endpoint_audits===6&&oldManifest.selected_modules===1&&oldManifest.minimum_fresh_replays===1,"gate counts changed");
  const imports=s=>(s.match(/^import .+$/gm)||[]).map(x=>x.slice(7));
  require(JSON.stringify(imports(input.oldSourceRaw))===JSON.stringify(imports(input.newSourceRaw)),"imports changed");
  const closure=clone(oldClosure);
  closure.schema="p196-head1816-canonical-source-closure-repair03-v1";
  closure.status="PREPARED_REVIEWED_SOURCE_PROOF_REPAIR_CANONICAL_REQUIRED";
  closure.modules[module]={...closure.modules[module],...newSource,source_origin:"proof_script_repair03_reviewed_uncompiled"};
  closure.source_review=identity(input.sourcePeerRaw);
  closure.source_proof_repair={
    previous_source:oldSource,current_source:newSource,source_preparation:identity(input.sourcePreparationRaw),
    independent_source_review:identity(input.sourcePeerRaw),independent_source_comparison:identity(input.sourceComparisonRaw),
    actual_failed_commit:input.failedCommit,actual_failed_run_id:51797817484,actual_failed_job_id:160133812346,
    actual_failure:identity(input.failureRaw),
    public_statements_unchanged:true,old_private_statement_types_unchanged:true,
    source_delta:"Two isolated quotient/remainder helper proofs; two exact call replacements; one definitional change before the existing phase72 rewrite.",
    compiler_invocations:0,predicate_evaluations:0,original_queries:0
  };
  const closureRaw=json(closure),closurePin=identity(closureRaw);
  const additions={};
  for(const [name,raw] of Object.entries(input.failureHistory)){
    require(!name.endsWith(".lean"),"historical Lean extension forbidden");
    additions[control+"/history/canonical_attempt02/"+name]=raw;
  }
  additions[control+"/preparation/repair03/source_preparation.json"]=input.sourcePreparationRaw;
  additions[control+"/preparation/repair03/independent_source_review.json"]=input.sourcePeerRaw;
  additions[control+"/preparation/repair03/independent_source_comparison.json"]=input.sourceComparisonRaw;
  additions[control+"/preparation/repair03/prepare_controls.js"]=input.producerRaw;
  const patch={
    schema:"p196-head1816-proof-repair03-control-patch-v1",status:"PREPARED_METADATA_ONLY",
    parent:input.failedCommit,parent_tree:input.failedTree,canonical_base:input.canonicalBase,
    prior_controls:identity(input.oldPacketRaw),prior_manifest:identity(input.oldManifestRaw),
    current_source:newSource,current_source_closure:closurePin,source_peer:identity(input.sourcePeerRaw),
    current_source_peer_comparison:identity(input.sourceComparisonRaw),
    exact_source_preparation:identity(input.sourcePreparationRaw),
    active_modifications:[sourcePath,control+"/source_closure.json",control+"/manifest.json",control+"/preflight.py"],
    preflight_delta:"EXPECTED_MANIFEST literal only",
    unchanged_controls:{workflow:identity(input.workflowRaw),collector:identity(input.collectorRaw),registry:identity(input.registryRaw)},
    unchanged_other_source_count:77,source_closure_count:78,selected_count:1,required_fresh:1,accepted_unchanged:0,endpoint_audits:6,cache_keys:10,
    public_statements_unchanged:true,registry_endpoints_unchanged:true,verifier_and_resource_limits_unchanged:true,
    retained_failure:identity(input.failureRaw),preactivation_metadata_history:input.preMetadataCorrectionHistory,
    original_artifact_downloads:0,original_artifact_extractions:0,
    original_artifact_qualification:"Original failed archive remains untransferred. Exact actual emitted log/report/partial receipt and official delivery metadata are retained. No ZIP comparison is claimed.",
    canonical_build_replay_and_audits_required:true,
    compiler_invocations:0,predicate_evaluations:0,validator_invocations:0,original_queries:0,branch_or_ref_mutations:0
  };
  additions[control+"/preparation/repair03/control_patch.json"]=json(patch);
  for(const path of Object.keys(additions))require(!(path in oldPacket.actual_payload_paths),"history path already present: "+path);
  const manifest=clone(oldManifest);
  manifest.schema="p196-head1816-canonical-controls-proof-repair03-v1";
  manifest.status="PREPARED_REVIEWED_SOURCE_PROOF_REPAIR_NO_GATE_CLAIM";
  manifest.expected_branch_parent=input.failedCommit;
  manifest.modules[module]=clone(closure.modules[module]);
  manifest.source_closure_bundle_sha256=closurePin.sha256;
  require(manifest.retained_evidence[control+"/source_closure.json"].git_blob===identity(input.oldClosureRaw).git_blob,"old active closure evidence mismatch");
  manifest.retained_evidence[control+"/source_closure.json"]=closurePin;
  for(const [path,raw] of Object.entries(additions))manifest.retained_evidence[path]=identity(raw);
  manifest.repair_history.proof_repair03={
    source:clone(closure.source_proof_repair),control_patch:identity(additions[control+"/preparation/repair03/control_patch.json"]),
    previous_manifest:identity(input.oldManifestRaw),previous_source_closure:identity(input.oldClosureRaw),
    failure_preserved_under:control+"/history/canonical_attempt02",
    original_failure_phase:"Canonical source compilation; official replay and endpoint audits were not reached.",
    source_scope_unchanged:true
  };
  manifest.workflow_isolation.direct_parent_commit=input.failedCommit;
  manifest.workflow_isolation.owned_workflow_replaced=false;
  const manifestRaw=json(manifest),manifestPin=identity(manifestRaw);
  const oldManifestPin=identity(input.oldManifestRaw);
  const oldLiteral="EXPECTED_MANIFEST='"+oldManifestPin.sha256+"'";
  const newLiteral="EXPECTED_MANIFEST='"+manifestPin.sha256+"'";
  require(input.preflightRaw.split(oldLiteral).length===2,"preflight expected-manifest count");
  const preflightRaw=input.preflightRaw.replace(oldLiteral,newLiteral);
  require(preflightRaw.replace(newLiteral,oldLiteral)===input.preflightRaw,"preflight inverse failed");
  const rawByPath={
    ...additions,[sourcePath]:input.newSourceRaw,
    [control+"/source_closure.json"]:closureRaw,[control+"/manifest.json"]:manifestRaw,
    [control+"/preflight.py"]:preflightRaw
  };
  const delta=Object.entries(rawByPath).map(([path,raw])=>({
    path,type:path in oldPacket.actual_payload_paths?"M":"A",
    old_git_blob:oldPacket.actual_payload_paths[path]?.git_blob||null,...identity(raw)
  })).sort((a,b)=>a.path.localeCompare(b.path));
  require(delta.filter(x=>x.type==="M").length===4,"unexpected modification count");
  require(delta.filter(x=>x.type==="A").length===21,"unexpected addition count");
  const payload=clone(oldPacket.actual_payload_paths);
  for(const [path,raw] of Object.entries(rawByPath))payload[path]=identity(raw);
  require(Object.keys(payload).length===175,"payload count");
  for(const [name,row] of Object.entries(manifest.modules)){
    if(name!==module)require(JSON.stringify(row)===JSON.stringify(oldManifest.modules[name]),"baseline source changed: "+name);
    require(payload[row.path].git_blob===row.git_blob,"module payload mismatch: "+name);
  }
  require(JSON.stringify(manifest.topological_order)===JSON.stringify(oldManifest.topological_order),"topology changed");
  require(JSON.stringify(manifest.registry_fragments)===JSON.stringify(oldManifest.registry_fragments),"registry changed");
  require(JSON.stringify(manifest.unchanged_tools_git_blobs)===JSON.stringify(oldManifest.unchanged_tools_git_blobs),"tools changed");
  require(manifest.workflow_sha256===identity(input.workflowRaw).sha256,"workflow changed");
  require(manifest.collector_sha256===identity(input.collectorRaw).sha256,"collector changed");
  return {closure,closureRaw,manifest,manifestRaw,preflightRaw,rawByPath,delta,payload,
    controlPatch:patch,preflight_transform:{old:oldLiteral,new:newLiteral,occurrences:1},
    counts:{additions:21,modifications:4,deletions:0,actual_delta:25,payload_paths:175,closure:78,baseline:77,selected:1,required_fresh:1,accepted_unchanged:0,audits:6,cache_keys:10}};
}
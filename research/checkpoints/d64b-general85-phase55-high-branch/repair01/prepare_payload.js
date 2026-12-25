function preparePhase55Repair(input, identity) {
  "use strict";
  const clone = x => JSON.parse(JSON.stringify(x));
  const encode = x => JSON.stringify(x, null, 2) + "\n";
  const CP = "research/checkpoints/d64b-general85-phase55-high-branch";
  const MOD = "P196.N228ClosingPrefix85.Phase55HighBranchExclusions";
  const SRC = "lean/P196/N228ClosingPrefix85/Phase55HighBranchExclusions.lean";
  const FAILED = "64a397db91a87cbcae374209b63e89916f6a3b2b";
  const FTREE = "e5ca9eb1f9be8c914c7c653868b5d1471297e45a";
  const BASE = "3eee301b33595e894c9ebb76736f4eae4fd0ded2";
  const checks = [];
  function need(name, pass) { checks.push({name, pass:!!pass}); if (!pass) throw Error(name); }
  const old = input.old_files;
  const originalManifest = JSON.parse(old[CP+"/manifest.json"]);
  const originalClosure = JSON.parse(old[CP+"/source_closure.json"]);
  const peer = JSON.parse(input.source_peer_text);
  need("exact_source", identity(input.source_text).git_blob === "53505f8ad76b72bbade5b036e71a21f6a10a270f");
  need("peer_binds_repaired_source", input.source_peer_approved === true && input.source_peer_text.includes("53505f8ad76b72bbade5b036e71a21f6a10a270f"));
  need("accepted_base_retained", originalManifest.base_commit === BASE && originalClosure.canonical_base === BASE);
  need("original_module_count", Object.keys(originalManifest.modules).length === 89);
  const files = {};
  function add(path, body) { need("text:"+path,typeof body === "string"); need("unique:"+path,!(path in files)); files[path]=body; }
  for (const [suffix, body] of Object.entries(input.history_files)) add(CP+"/history/attempt01/"+suffix,body);
  add(CP+"/repair01/source_preparation.json",input.source_packet_text);
  add(CP+"/repair01/independent_source_review.json",input.source_peer_text);
  add(CP+"/repair01/author_static_comparison.json",input.source_comparison_text);
  add(CP+"/repair01/metadata_preparation_schema_history.json",input.schema_history_text);
  add(CP+"/repair01/parent_inputs.json",input.parent_inputs_text);
  add(CP+"/repair01/workflow_isolation.json",input.workflow_isolation_text);
  add(CP+"/repair01/prepare_payload.js",input.producer_text);
  add(SRC,input.source_text);
  const closure=clone(originalClosure);
  closure.status="SOURCE_REPAIR_REVIEWED_CANONICAL_SUCCESSOR_PENDING";
  closure.canonical_parent=FAILED;
  closure.canonical_parent_tree=FTREE;
  closure.immediate_parent_status="FAILED_CANONICAL_BUILD_NOT_ACCEPTED";
  const row=clone(closure.modules[MOD]);
  Object.assign(row,identity(input.source_text));
  row.origin={
    kind:"independently_reviewed_two_tail_proof_repair",
    source_preparation:identity(input.source_packet_text),
    source_peer:identity(input.source_peer_text),
    previous_failed_source:identity(old[SRC]),
    failure_record:identity(input.history_files["failure_record.json"]),
    canonical_acceptance:"PENDING"
  };
  closure.modules[MOD]=row;
  add(CP+"/source_closure.json",encode(closure));
  const manifest=clone(originalManifest);
  manifest.status="SOURCE_REPAIR_REVIEWED_CANONICAL_SUCCESSOR_PENDING";
  manifest.expected_branch_parent=FAILED;
  manifest.immediate_parent_tree=FTREE;
  manifest.immediate_parent_status="FAILED_CANONICAL_BUILD_NOT_ACCEPTED";
  manifest.modules[MOD]=clone(row);
  manifest.source_closure_bundle_sha256=identity(files[CP+"/source_closure.json"]).sha256;
  manifest.accepted_components.new_source_peer=identity(input.source_peer_text);
  manifest.existing_parent_workflow_count=35;
  manifest.existing_parent_workflows_trigger_new_branch=1;
  manifest.other_parent_workflows_trigger_branch=0;
  manifest.owned_canonical_workflow_reused=true;
  manifest.current_workflow_isolation=identity(input.workflow_isolation_text);
  manifest.current_parent_inputs=identity(input.parent_inputs_text);
  manifest.repair={
    previous_failed_commit:FAILED,previous_failed_tree:FTREE,
    accepted_changed_source_base:BASE,
    failure_record:identity(input.history_files["failure_record.json"]),
    source_preparation:identity(input.source_packet_text),
    source_peer:identity(input.source_peer_text),
    exact_source_edit_groups:2,
    historical_failed_sorryAx_accepted:false,
    prior_canonical_run_id:51828868699,
    prior_canonical_job_id:160232768248,
    prior_original_log_fetches:1,
    prior_artifact_transfers:0
  };
  for (const [path, body] of Object.entries(files)) {
    if (path.startsWith(CP+"/")) manifest.retained_evidence[path]=identity(body);
  }
  add(CP+"/manifest.json",encode(manifest));
  const oldDigest=identity(old[CP+"/manifest.json"]).sha256;
  const newDigest=identity(files[CP+"/manifest.json"]).sha256;
  const preflight=old[CP+"/preflight.py"];
  need("one_manifest_pin",preflight.split(oldDigest).length-1 === 1);
  add(CP+"/preflight.py",preflight.replace(oldDigest,newDigest));
  need("preflight_exact_inverse",files[CP+"/preflight.py"].replace(newDigest,oldDigest) === preflight);
  need("unchanged_workflow",manifest.workflow_sha256 === identity(old[".github/workflows/research-d64b-general85-phase55-high-branch.yml"]).sha256);
  need("unchanged_collector",manifest.collector_sha256 === identity(old[CP+"/collect.py"]).sha256);
  need("counts",manifest.selected_modules===1 && manifest.minimum_fresh_replays===1 && manifest.accepted_unchanged_replays_maximum===0 && manifest.endpoint_audits===8);
  need("same_topology",JSON.stringify(manifest.topological_order)===JSON.stringify(originalManifest.topological_order));
  for (const [name, item] of Object.entries(originalManifest.modules)) {
    if (name !== MOD) need("unchanged_baseline:"+name,JSON.stringify(manifest.modules[name])===JSON.stringify(item));
  }
  for (const [path, pin] of Object.entries(manifest.retained_evidence)) {
    const body=files[path]===undefined?old[path]:files[path];
    need("retained_identity:"+path,typeof body==="string" && identity(body).sha256===pin.sha256 && identity(body).git_blob===pin.git_blob);
  }
  const additions=Object.keys(files).filter(path=>old[path]===undefined);
  const modifications=Object.keys(files).filter(path=>old[path]!==undefined);
  need("exact_additions",additions.length===21);
  need("exact_modifications",JSON.stringify(modifications.slice().sort())===JSON.stringify([SRC,CP+"/source_closure.json",CP+"/manifest.json",CP+"/preflight.py"].sort()));
  const pins=Object.fromEntries(Object.entries(files).map(([path,body])=>[path,{...identity(body),mode:"100644"}]));
  return {
    status:"INERT_SOURCE_REPAIR_METADATA_ONLY",files,pins,manifest,closure,
    counts:{closure:89,baseline:88,selected:1,fresh:1,reuse:0,audits:8,finals:2,cache_keys:10,additions:additions.length,modifications:modifications.length},
    source_pin:identity(input.source_text),source_peer_pin:identity(input.source_peer_text),
    expected_immediate_parent:FAILED,accepted_changed_source_base:BASE,
    exact_control_edits:{preflight:[{before:oldDigest,after:newDigest,count:1}],workflow:[],collector:[],registry:[]},
    checks,check_count:checks.length,
    operations:{compiler:0,validator:0,predicate:0,model:0,query:0,artifact:0,Actions_log_fetch:0,ref_mutation:0}
  };
}

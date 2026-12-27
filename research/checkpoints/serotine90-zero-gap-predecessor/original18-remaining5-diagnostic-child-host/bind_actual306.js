function bindRemainingFiveFromOriginal306(input) {
  "use strict";
  function need(ok, message) { if (!ok) throw new Error(message); }
  need(input && input.observed && input.source_decision && input.corpus && typeof input.byte_utility === "string",
       "Actual original306 observations, reviewed source selection, and frozen corpus are required");
  const U = new Function(input.byte_utility + ";return P196RawDataBytes;")();
  const identity = s => U.rawIdentity(U.utf8Encode(s, U.LIMITS.logical_record_bytes));
  const json = value => JSON.stringify(value, null, 2) + "\n";
  const hex40 = v => typeof v === "string" && /^[0-9a-f]{40}$/.test(v);
  const hex64 = v => typeof v === "string" && /^[0-9a-f]{64}$/.test(v);
  function same(a, b) {
    if (a === b) return true;
    if (!a || !b || typeof a !== "object" || typeof b !== "object") return false;
    const x = Object.keys(a).sort(), y = Object.keys(b).sort();
    return x.length === y.length && x.every((k, i) => k === y[i] && same(a[k], b[k]));
  }
  function pin(p) {
    need(p && Number.isSafeInteger(p.bytes) && p.bytes >= 0 && hex64(p.sha256) &&
         hex40(p.computed_git_blob || p.git_blob), "A complete observed byte identity is required");
    return {bytes:p.bytes, sha256:p.sha256, computed_git_blob:p.computed_git_blob || p.git_blob};
  }
  function exact(body, expected, label) {
    need(typeof body === "string" && identity(body).computed_git_blob === expected,
         "Frozen source differs: " + label);
    return body;
  }
  function replaceOnce(body, before, after, label) {
    const at = body.indexOf(before);
    need(at >= 0 && body.indexOf(before, at + before.length) < 0, "Nonunique exact binding span: " + label);
    return body.slice(0, at) + after + body.slice(at + before.length);
  }
  function safeJSON(raw, label) {
    const value = JSON.parse(raw);
    function walk(v) {
      if (typeof v === "number") need(Number.isSafeInteger(v), "Unsafe numeric token in " + label);
      else if (v && typeof v === "object") Object.values(v).forEach(walk);
    }
    walk(value);
    return value;
  }
  const expectedCorpus = {
    host:"183caf4d5f500df5a7ebbebc5f249050b7bb1d57",
    spec:"06b5c2c591b164bb0bd3c816308f04f0007eb4e3",
    control:"cf267aa9eeedf6fc4de3f271e646c4324a266130",
    continuation_spec:"38e28ad03aec5b47642ab1ced6e25f57e46457bf",
    exporter:"690777b2d99c3ea6284581dbe5f4f1c423d58e91",
    workflow:"e2865639b3a9135ba576b80b445f664e1b016ff4",
    activation:"7da47a6a5e5ad264ddd161550b467f93a40bfa59",
    frozen_scope:"821468971a2d208f998f649fda832922410da6ca"
  };
  const C = {};
  for (const [name, sha] of Object.entries(expectedCorpus))
    C[name] = exact(input.corpus[name], sha, name);
  const spec = safeJSON(C.spec, "host spec"), continuation = safeJSON(C.continuation_spec, "continuation spec");
  const scope = safeJSON(C.frozen_scope, "frozen scope"), binding = safeJSON(C.activation, "inactive activation");
  need(json(scope) === C.frozen_scope, "The full frozen scope must round-trip exactly before its two-record overlay");
  need(spec.state === "INACTIVE_AWAITING_ACTUAL_DIAGNOSTIC_CARRIER_AND_REVIEWED_STAGE12_SOURCE",
       "Input host has already been bound or has another scope");
  const o = input.observed;
  need(o.source_commit === "8445c9ee93a6a9a60a0f672fe8fac4637aade881" &&
       o.run_id === 52030181685 && o.job_id === 160874489354 && o.attempt === 1,
       "Observed execution is not Root's selected original306");
  need(hex40(o.base_commit) && hex40(o.root_diagnostic_review) && hex40(o.provider_observation_record),
       "Actual base and immutable Root diagnostic/provider observation records are required");
  need(o.terminal === true && ["success","failure"].includes(o.conclusion),
       "A running diagnostic attempt cannot be bound as a completed carrier");
  const art = o.artifact;
  need(art && Number.isSafeInteger(art.id) && art.id > 0 &&
       !spec.forbidden_new_artifact_ids.includes(art.id) &&
       Number.isSafeInteger(art.bytes) && art.bytes > 0 &&
       art.bytes <= spec.limits.parent_max_archive_bytes && hex64(art.sha256),
       "Missing actual new artifact descriptor or attempted old-original reuse");
  need(typeof o.collector_summary_raw === "string", "Exact observed collector JSON is required");
  const summary = safeJSON(o.collector_summary_raw, "actual original306 collector summary");
  need(summary.status === "COMPLETE_OUTPUT_INVENTORY" && summary.whole_original302_verified === true &&
       summary.unverified === 0 && summary.custody_errors === 0 &&
       summary.native_acceptance === false && summary.prior_connector_requests === 1 &&
       same(summary.current_request_counts, {current_job_metadata_requests:1,
            original302_archive_endpoint_requests:1, original302_storage_transfers:1}),
       "Observed diagnostic custody does not satisfy the exact single-intake boundary");
  need(Number.isSafeInteger(summary.files) && summary.files > 0 &&
       summary.files + 1 <= spec.limits.parent_zip_entries, "Invalid measured parent member count");
  const bindingPin = pin(summary.binding_record);
  if (o.binding_record !== undefined && o.binding_record !== null)
    need(same(bindingPin, pin(o.binding_record)), "Two supplied parent binding identities disagree");
  const choice = input.source_decision;
  need(choice.diagnostic_review === o.root_diagnostic_review && hex40(choice.source_review) &&
       hex40(choice.inverse_git_blob) && choice.full_public_statements_and_audits_unchanged === true,
       "The selected source needs its actual diagnostic review and exact source/inverse review");
  need(typeof choice.body === "string", "Complete selected Lean source bytes are required");
  const selectedPin = pin(choice.expected_source_record), actualPin = identity(choice.body);
  need(same(actualPin, selectedPin), "Selected Lean source does not match the reviewed exact source identity");
  const original = scope.targets[1];
  need(original.git_blob === "85e756170d855889076d8d7137ebfc0e48f68d35" &&
       original.module === "P196Research82.Source35RetainedDonorFifth",
       "Wrong original failed target");
  const imports = [...choice.body.matchAll(/^import ([A-Za-z0-9_.]+)\s*$/gm)].map(m=>m[1]);
  need(same(imports, original.imports), "The selected source changes the fixed imports");
  for (const statement of original.full_statements)
    need(choice.body.split(statement.full_header).length === 2, "A complete public statement changed or was duplicated");
  need(choice.diagnostic_records && typeof choice.diagnostic_records === "object",
       "Actual stage12 receipt/process/stdout/stderr identities are required");
  for (const name of ["stage_receipt","process_result","stdout","stderr"]) pin(choice.diagnostic_records[name]);
  need(pin(choice.diagnostic_records.stage_receipt).computed_git_blob ===
       "7c1405bd2b37fa8a28c7feedcb76333ee7642206", "The source decision is not tied to actual stage12");

  const directory = spec.workflow.packet_directory;
  const sourcePath = directory + "/selected/Source35RetainedDonorFifth.lean";
  const scopePath = directory + "/selected/effective-scope.json";
  const nativeSourcePin = {bytes:selectedPin.bytes,sha256:selectedPin.sha256,git_blob:selectedPin.computed_git_blob};
  const selectedScope = JSON.parse(C.frozen_scope);
  for (const k of ["bytes","sha256","git_blob"]) selectedScope.targets[1][k] = nativeSourcePin[k];
  const nodes = selectedScope.source_nodes.filter(n=>n.module===original.module);
  need(nodes.length===1, "The selected module has no unique source node");
  for (const k of ["bytes","sha256","git_blob"]) nodes[0][k] = nativeSourcePin[k];
  const scopeBody = json(selectedScope), scopeRecord = identity(scopeBody);
  const historyText =
    "Historical original302 intake lineage only: operational82 accepted the sole intake in Serotine9983; " +
    "its one connector request failed UNKNOWN in9985 with no file_uri or local archive, exact failure " +
    "d538221fd99ae1824fb02287390c26132fa7e27a. Operational82 relinquished in9986 without retry. " +
    "Root accepted the separate direct diagnostic intake in9990; actual original306 source " +
    o.source_commit + ", run " + o.run_id + ", job " + o.job_id +
    ", attempt1 now supplies the completed diagnostic custody. The next host may request only " +
    "its distinct diagnostic output carrier once, under a separately bound Root clearance.";
  continuation.original302.sole_intake_owner = historyText;
  spec.original302.sole_intake_owner = historyText;
  const continuationBody = json(continuation), continuationRecord = identity(continuationBody);
  let control = replaceOnce(C.control,
    'SPEC_GIT = "' + identity(C.continuation_spec).computed_git_blob + '"',
    'SPEC_GIT = "' + continuationRecord.computed_git_blob + '"', "historical continuation ownership pin");
  const controlRecord = identity(control);
  const p = spec.parent;
  Object.assign(p, {source_commit:o.source_commit,base_commit:o.base_commit,run_id:o.run_id,
    job_id:o.job_id,attempt:1,artifact:{id:art.id,bytes:art.bytes,sha256:art.sha256},
    binding:{member:"artifact-bindings.json",...bindingPin},
    payload_files:summary.files,regular_files:summary.files+1,root_diagnostic_review:o.root_diagnostic_review});
  for (const [key,member] of [["transport_result","receipts/transport-result.json"],
                             ["raw_export_index","raw-export-index.json"]]) {
    const supplied = o.observed_leaf_records && o.observed_leaf_records[key];
    p[key] = supplied ? {member,identity_resolution:"OBSERVED_EXACT_PIN",record:pin(supplied)} :
                       {member,identity_resolution:"PINNED_PARENT_BINDING",record:null};
  }
  spec.source_decision = {
    module:original.module,path:sourcePath,selected_source:nativeSourcePin,
    diagnostic_review:choice.diagnostic_review,source_review:choice.source_review,
    inverse_git_blob:choice.inverse_git_blob,
    full_public_statements_and_audits_unchanged:true,
    diagnostic_records:Object.fromEntries(Object.entries(choice.diagnostic_records).map(([k,v])=>[k,pin(v)]))
  };
  spec.effective_scope = {path:scopePath,...scopeRecord};
  spec.frozen.continuation = {path:spec.frozen.continuation.path,...controlRecord};
  spec.frozen.continuation_spec = {path:spec.frozen.continuation_spec.path,...continuationRecord};
  spec.state = "ROOT_BOUND_FOR_DIAGNOSTIC_CHILD_REMAINING5";
  need(Object.values(spec.future).every(v=>v===null), "Future execution authority must stay unbound");
  const specBody = json(spec), specRecord = identity(specBody);
  const host = replaceOnce(C.host, 'SPEC_GIT = "' + identity(C.spec).computed_git_blob + '"',
                          'SPEC_GIT = "' + specRecord.computed_git_blob + '"', "bound host spec");
  const hostRecord = identity(host);
  let workflow = replaceOnce(C.workflow, identity(C.host).computed_git_blob,
                            hostRecord.computed_git_blob, "workflow host pin");
  workflow = replaceOnce(workflow, identity(C.spec).computed_git_blob,
                         specRecord.computed_git_blob, "workflow spec pin");
  const workflowRecord = identity(workflow);
  Object.assign(binding, {state:"INACTIVE_SOURCE_ONLY",workflow_git_blob:workflowRecord.computed_git_blob,
    spec_git_blob:specRecord.computed_git_blob,controller_git_blob:hostRecord.computed_git_blob,
    parent_artifact_id:art.id,base_commit:null,root_host_review:null,fresh_carrier_clearance:null});
  const activationBody = json(binding);
  const files = [
    {name:"remaining5_host.py",before:C.host,after:host},
    {name:"host-spec.json",before:C.spec,after:specBody},
    {name:"continuation_control.py",before:C.control,after:control},
    {name:"continuation-spec.json",before:C.continuation_spec,after:continuationBody},
    {name:"export_stage_bytes.py",before:C.exporter,after:C.exporter},
    {name:"workflow.inactive.yml",before:C.workflow,after:workflow},
    {name:"run-activation.json",before:C.activation,after:activationBody},
    {name:"selected/Source35RetainedDonorFifth.lean",before:null,after:choice.body},
    {name:"selected/effective-scope.json",before:null,after:scopeBody}
  ].map(r=>({...r,path:directory+"/"+r.name,before_identity:r.before===null?null:identity(r.before),
             after_identity:identity(r.after)}));
  need(files.length===9 && files.filter(r=>r.before===null).length===2, "Wrong bound-source output set");
  need(same(selectedScope.targets.slice(2),scope.targets.slice(2)) &&
       same(selectedScope.infrastructure,scope.infrastructure) &&
       same(selectedScope.accepted_dependencies,scope.accepted_dependencies),
       "The binding changed another target, supplier, or admitted dependency");
  need(selectedScope.targets.slice(1).reduce((n,r)=>n+r.full_statements.length,0)===6 &&
       selectedScope.targets.slice(1).reduce((n,r)=>n+r.full_statements.reduce((m,a)=>m+a.explicit_arguments,0),0)===86,
       "Bound source scope differs from the original five/six/eighty-six");
  return {
    schema:"p196-original18-remaining5-actual306-binding-result-v1",
    status:"ACTUAL_PARENT_AND_REVIEWED_SOURCE_BOUND_ACTIVATION_STILL_INACTIVE",
    files,publication_paths:files.map(r=>({path:r.path,...r.after_identity})),
    whole_before_after_inverse:true,
    parent_observation:{
      source_commit:o.source_commit,base_commit:o.base_commit,run_id:o.run_id,job_id:o.job_id,attempt:1,
      root_diagnostic_review:o.root_diagnostic_review,provider_observation_record:o.provider_observation_record,
      artifact:p.artifact,binding:p.binding,payload_files:p.payload_files,regular_files:p.regular_files,
      collector_summary_raw:o.collector_summary_raw,collector_summary_raw_identity:identity(o.collector_summary_raw),
      leaf_resolution:{transport_result:p.transport_result,raw_export_index:p.raw_export_index}
    },
    ownership:{prior_connector_failure:"d538221fd99ae1824fb02287390c26132fa7e27a",
               failed_event:9985,relinquished_event:9986,Root_direct_intake_accepted_event:9990,
               current_new_carrier_clearance:null},
    source_review:{selected_source:nativeSourcePin,source_review:choice.source_review,
                   diagnostic_review:choice.diagnostic_review,inverse_git_blob:choice.inverse_git_blob},
    fixed_scope:{modules:5,full_endpoints:6,explicit_arguments:86,native_stages:15,first:12,last:26,
                 retained_prefix_compiles:0,retained_prefix_replays:0,retained_prefix_audits:0},
    unchanged_native_engine:"c7b3fb7c2c39b77bf8826d68fd4e8aa46ac2e29a",
    next_activation:{base_commit:null,source_commit:null,run_id:null,job_id:null,root_host_review:null,
                     fresh_carrier_clearance:null,paths:[spec.workflow.active_path,spec.workflow.activation_path]},
    runtime_admission_claim:false,provider_requests_by_binding_helper:0,ref_mutations:0,
    obligation:"Root must publish/review these exact bound files in a clean checkpoint, then bind the actual clean base and exclusive carrier clearance in the separate two-path activation."
  };
}

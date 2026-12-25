function preparePhase55Intake(input, hashes) {
  const checks=[];
  const check=(name,ok,details={})=>{ checks.push({name,pass:!!ok,...details}); if(!ok) throw Error(name); };
  const clone=x=>JSON.parse(JSON.stringify(x));
  const encode=x=>JSON.stringify(x,null,2)+"\n";
  const same=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
  const old=clone(input.template_contract), m=input.manifest, o=input.outcome, p=input.source_packet, peer=input.source_peer;
  check("actual canonical source",o.source_commit==="b96b40d677b57073c6e50b74730516406b74d0c4");
  check("successful canonical source tree",o.source_tree==="de76fdd10ab62533d3ff80aec4f84dce810db4db");
  check("fixed actual counts",same(o.actual_counts,{closure:89,baseline:88,selected:1,fresh:1,reused:0,audits:8,finals:2,receipt_files:67}));
  check("independent source peer",peer.status==="PASS"&&peer.final_remote_context_approved===false);
  check("peer actual validator",peer.validator_sha256===input.validator_pin.sha256);
  check("peer actual launcher",peer.launcher_sha256===input.launcher_pin.sha256);
  check("source packet exact validator",same(p.validator,input.validator_pin));
  check("source packet exact launcher",same(p.launcher,input.launcher_pin));
  check("source payload count",Object.keys(input.payload).length===148);
  check("exact parent paths",input.parent_paths.length===192&&input.parent_paths.every(r=>r.actual.sha===r.expected&&r.actual.type==="blob"&&r.actual.mode==="100644"));
  check("new controls paths absent",input.new_paths_absent===true);
  const branch="research/d64b-general85-phase55-high-branch-artifact-validation";
  const cp="research/checkpoints/d64b-general85-phase55-high-branch-artifact-validation";
  const wf=".github/workflows/research-d64b-general85-phase55-high-branch-intake.yml";
  const names=p.expected_archive.names;
  check("derived archive names",names.length===83&&new Set(names).size===83);
  check("all67 receipt members",input.receipt.files.length===67&&input.receipt.files.every(r=>names.includes(r.path)));
  const ancillary=old.expected_ancillary_names;
  check("sixteen ancillary names",ancillary.length===16&&new Set(ancillary).size===16);
  check("exact receipt+ancillary bijection",same([...input.receipt.files.map(r=>r.path),...ancillary].sort(),names));
  const selected=[...m.new_modules].sort();
  check("one required new source",selected.length===1&&selected[0]==="P196.N228ClosingPrefix85.Phase55HighBranchExclusions");
  check("two exact final endpoints",m.required_final_endpoints.length===2);
  const rows=input.workflow_rows.map(row=>{
    const q=row.push_selector;
    check("literal branch selector "+row.path,Array.isArray(q.branches)&&q.branches.length>0&&q.branches.every(s=>typeof s==="string"&&!/[\*\?\[\]{}!]/.test(s)));
    const trigger=q.branches.includes(branch);
    check("prior workflow excludes intake "+row.path,!trigger);
    check("prior workflow raw identity "+row.path,same(hashes(row.content),row.pin));
    return {path:row.path,pin:row.pin,push_selector:q,content:row.content,triggers_intake_branch:trigger};
  });
  check("all35 prior workflows",rows.length===35);
  const isolation={schema:"p196-phase55-intake-workflow-isolation-v1",status:"PASS_SOURCE_BOUND_LITERAL_SELECTORS",
    canonical_source:o.source_commit,canonical_tree:o.source_tree,intake_branch:branch,new_workflow_path:wf,
    old_workflow_count:rows.length,old_workflows_trigger_intake_branch:0,rows};
  const staticBindings={schema:"p196-phase55-intake-parent-static-bindings-v1",status:"PASS_ACTUAL_IMMUTABLE_PARENT_TREE",
    source_commit:o.source_commit,source_tree:o.source_tree,actual_tree_readbacks:input.parent_paths,
    payload_file_count:148,closure_source_count:89,other_canonical_control_registry_workflow_files:59,
    unchanged_tool_count:5,unchanged_lean_input_count:4,runtime_copy_count:157,
    new_control_root_absent:true,new_workflow_path_absent:true,
    no_original_artifact_inventory_claimed:true,observed_archive_transfers:0,validator_invocations:0};
  const c=clone(old);
  Object.assign(c,{
    schema:"p196-phase55-high-branch-first-owner-input-contract-v1",
    canonical_source:o.source_commit,canonical_tree:o.source_tree,immediate_parent:o.immediate_parent_commit,canonical_base:o.base_commit,
    canonical_run:o.run_id,canonical_job:o.job_id,canonical_run_attempt:o.run_attempt,canonical_artifact:o.artifact_id,
    archive_bytes:o.artifact.size_in_bytes,archive_sha256:o.artifact.digest.slice(7),
    payload_files:input.payload,unchanged_tools_git_blobs:m.unchanged_tools_git_blobs,unchanged_lean_inputs_git_blobs:m.unchanged_lean_inputs_git_blobs,
    expected_closure_modules:89,expected_baseline_modules:88,expected_selected_modules:1,expected_fresh_replays:1,
    expected_unchanged_replays:0,expected_endpoint_audits:8,minimum_fresh_replays:1,
    required_final_endpoints:m.required_final_endpoints,required_fresh_modules:m.required_fresh_modules,
    expected_archive_member_count:83,expected_archive_members:names,expected_receipt_file_count:67,
    archive_member_count_basis:"Derived from67 exact logged receipt paths plus16 distinct workflow ancillary paths. No archive bytes or members have been observed by this preparation.",
    expected_selected_modules_sorted:selected,validator:input.validator_pin,launcher:input.launcher_pin,
    delivery:o.delivery,input_pins:p.six_input_pins,scope:m.scope,canonical_manifest:o.manifest,
    canonical_workflow:input.canonical_workflow_pin,canonical_controls_review:o.final_controls_peer,canonical_activation:o.activation_receipt,
    canonical_observation_qualification:"Carry collected the original canonical job log exactly once. Exact b96b canonical run passed with1 fresh/0 reused and8 audits. No first-owner archive or validator action has occurred.",
    owner_validator_preparation_only:true,final_remote_context_approved:false,
    ownership_reservation:{canonical_original_log_and_outcome_collection:"/root/carry_invariant",prospective_first_intake_preparation:"/root/carry_invariant",
      future_single_intake_owner:"/root/carry_invariant",final_intake_controls_review:"/root",future_actual_output_review:"/root",publication:"/root/carry_invariant",
      execution_hold:"Independent final remote controls review, fresh absent-ref/unencoded-branch/search/zero-run/commit guards, and immutable owner intent remain mandatory before one first transfer and validator."},
    prospective_source_packet:input.prospective_packet_pin,actual_source_binding_packet:input.source_packet_pin,
    prospective_source_review:input.prospective_peer_pin,actual_source_binding_review:input.source_peer_pin,
    actual_source_binding_comparison:peer.comparison,original_canonical_outcome:input.outcome_pin,original_canonical_log:o.original_job_log,
    archive_inventory_observed:false,actual_source_bindings_ready:true,original_archive_transports:0,owner_validator_invocations:0,
    acceptance_qualification:"Canonical Lean compilation, official replay and audit passed. Original artifact members are derived, not observed. Root independent final remote controls, fresh owner activation guards, one first archive transfer/validator and an independent actual-output review remain required."
  });
  delete c.source_qualified_as_mathematical_row_exclusion_only;
  c.source_qualified_as_two_phase56_exclusions_only=true;
  c.canonical_workflow_may_be_absent_from_thin_original_artifact=true;
  c.canonical_workflow_exact_checkout_binding_required=true;
  const contractBody=encode(c), contractPin=hashes(contractBody);
  const edits=[];
  function edit(name,from,to,count) {
    const n=transport.split(from).length-1;
    check("transport edit count "+name,n===count,{observed:n,expected:count});
    transport=transport.split(from).join(to); edits.push({name,from,to,count});
  }
  let transport=input.template_transport;
  edit("specific intake title","Transport one pinned FlatValuationExclusion artifact","Transport one pinned Phase55HighBranchExclusions artifact",1);
  edit("lane, branch, output and schema slug","flat-valuation-exclusion","general85-phase55-high-branch",7);
  edit("canonical control directory","CONTROL = 'research/checkpoints/d64b-general85-phase55-high-branch-gates'","CONTROL = 'research/checkpoints/d64b-general85-phase55-high-branch'",1);
  edit("actual fresh count","EXPECTED_FRESH_REPLAYS = 2","EXPECTED_FRESH_REPLAYS = 1",1);
  edit("selected partition limit","assert 1 <= EXPECTED_FRESH_REPLAYS <= 2 and EXPECTED_FRESH_REPLAYS + EXPECTED_UNCHANGED_REPLAYS == 2","assert EXPECTED_FRESH_REPLAYS == 1 and EXPECTED_FRESH_REPLAYS + EXPECTED_UNCHANGED_REPLAYS == 1",1);
  edit("derived member count","EXPECTED_ARCHIVE_MEMBER_COUNT = 56","EXPECTED_ARCHIVE_MEMBER_COUNT = 83",1);
  edit("derived receipt count","EXPECTED_RECEIPT_FILE_COUNT = 40","EXPECTED_RECEIPT_FILE_COUNT = 67",1);
  edit("canonical source",old.canonical_source,c.canonical_source,1);
  edit("canonical tree",old.canonical_tree,c.canonical_tree,1);
  edit("canonical run","RUN = "+old.canonical_run,"RUN = "+c.canonical_run,1);
  edit("canonical job","JOB = "+old.canonical_job,"JOB = "+c.canonical_job,1);
  edit("canonical artifact","ARTIFACT = "+old.canonical_artifact,"ARTIFACT = "+c.canonical_artifact,1);
  edit("archive compressed size","SIZE = "+old.archive_bytes,"SIZE = "+c.archive_bytes,1);
  edit("archive digest",old.archive_sha256,c.archive_sha256,1);
  edit("canonical report digest",input.template_report_sha,input.report_pin.sha256,1);
  edit("canonical receipt digest",input.template_receipt_sha,input.receipt_pin.sha256,1);
  edit("contract digest",hashes(input.template_contract_body).sha256,contractPin.sha256,1);
  edit("validator digest",old.validator.sha256,c.validator.sha256,1);
  edit("launcher digest",old.launcher.sha256,c.launcher.sha256,1);
  edit("delivery digest",old.delivery.sha256,c.delivery.sha256,1);
  edit("actual closure partition audit tuple","(333, 331, 2, EXPECTED_FRESH_REPLAYS, EXPECTED_UNCHANGED_REPLAYS, 1)","(89, 88, 1, EXPECTED_FRESH_REPLAYS, EXPECTED_UNCHANGED_REPLAYS, 8)",1);
  const oldRequired='    "source/lean/registry.d/N76LiteralFlatValuationExclusion.json",\n    "lake_traces/P196.N76LiteralBridge.FlatValuation.trace",\n    "source/lean/P196/N76LiteralBridge/FlatValuation.lean",\n    "lake_traces/P196.N76LiteralBridge.FlatValuationExclusion.trace",\n    "source/lean/P196/N76LiteralBridge/FlatValuationExclusion.lean",';
  const newRequired='    "source/lean/registry.d/N228ClosingPrefix85Phase55HighBranch.json",\n    "lake_traces/P196.N228ClosingPrefix85.Phase55HighBranchExclusions.trace",\n    "source/lean/P196/N228ClosingPrefix85/Phase55HighBranchExclusions.lean",';
  edit("single selected source, trace and registry emitted evidence",oldRequired,newRequired,1);
  edit("actual gate counts","assert gate['endpoints_audited'] == 1 and gate['closure_source_byte_bindings_checked'] == 333","assert gate['endpoints_audited'] == 8 and gate['closure_source_byte_bindings_checked'] == 89",1);
  let inverse=transport;
  for(const e of [...edits].reverse()){check("transport inverse count "+e.name,inverse.split(e.to).length-1===e.count); inverse=inverse.split(e.to).join(e.from);}
  check("transport complete inverse",inverse===input.template_transport);
  check("no unbound transport field",!transport.includes("__UNBOUND"));
  const transportPin=hashes(transport);
  let workflow=input.template_workflow;const workflowEdits=[];
  function editWorkflow(name,from,to,count){check("workflow edit count "+name,workflow.split(from).length-1===count);workflow=workflow.split(from).join(to);workflowEdits.push({name,from,to,count});}
  editWorkflow("intake lane","flat-valuation-exclusion","general85-phase55-high-branch",6);
  editWorkflow("transport SHA",hashes(input.template_transport).sha256,transportPin.sha256,1);
  inverse=workflow;
  for(const e of [...workflowEdits].reverse()){check("workflow inverse count "+e.name,inverse.split(e.to).length-1===e.count);inverse=inverse.split(e.to).join(e.from);}
  check("workflow complete inverse",inverse===input.template_workflow);
  const changes=[...new Set([...Object.keys(old),...Object.keys(c)])].filter(k=>!same(old[k],c[k])).map(k=>({field:k,before:old[k]===undefined?{absent:true}:old[k],after:c[k]===undefined?{absent:true}:c[k]}));
  return {contract:c,contractBody,contractPin,transport,transportPin,transportEdits:edits,workflow,workflowPin:hashes(workflow),workflowEdits,contractChanges:changes,workflowIsolation:isolation,parentStatic:staticBindings,checks,branch,control_path:cp,workflow_path:wf,scope:m.scope};
}
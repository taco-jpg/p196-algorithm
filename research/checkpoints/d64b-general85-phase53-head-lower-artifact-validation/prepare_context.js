function preparePhase53FirstIntake(input, identity) {
  const clone=x=>JSON.parse(JSON.stringify(x));
  const encode=x=>JSON.stringify(x,null,2)+"\n";
  const checks=[];
  const check=(ok,label)=>{if(!ok)throw Error(label);checks.push(label);};
  const a=input.actual, t=input.template;
  check(a.source_commit==="7adbac8898c9cfdf4c927b0a8388d69e51bd629f","exact canonical source");
  check(a.source_tree==="a8a6de164cb8a0e881e4f25f434c84ccab810f15","exact canonical tree");
  check(a.source_peer.status==="PASS" && a.source_peer.final_remote_context_approved===false,"source-only peer PASS");
  check(a.source_peer.validator_sha256===a.validator.sha256 && a.source_peer.launcher_sha256===a.launcher.sha256,"peer exact validator and launcher");
  check(Object.keys(input.payload_files).length===133,"133 exact payload paths");
  for(const [path,pin] of Object.entries(input.payload_files)){
    const row=input.actual_parent_bindings[path];
    check(row && row.type==="blob" && row.sha===pin.git_blob && row.size===pin.bytes,"parent path:"+path);
  }
  for(const [prefix,pins] of [["tools",t.contract.unchanged_tools_git_blobs],["lean",t.contract.unchanged_lean_inputs_git_blobs]])
    for(const [name,sha] of Object.entries(pins))
      check(input.actual_parent_bindings[prefix+"/"+name]?.sha===sha,"unchanged input:"+prefix+"/"+name);
  const receiptNames=a.receipt.files.map(x=>x.path);
  check(new Set(receiptNames).size===52,"52 unique receipt paths");
  const ancillary=t.contract.expected_ancillary_names;
  check(ancillary.length===16 && ancillary.every(x=>!receiptNames.includes(x)),"16 distinct ancillary paths");
  const names=[...receiptNames,...ancillary].sort();
  check(names.length===68 && new Set(names).size===68,"68 derived unique archive names");
  check(JSON.stringify(names)===JSON.stringify(a.expected_archive.names),"source-reviewed derived names unchanged");
  const c=clone(t.contract);
  Object.assign(c,{
    schema:"p196-phase53-head-lower-first-owner-input-contract-v1",
    canonical_source:a.source_commit,canonical_tree:a.source_tree,
    immediate_parent:a.immediate_parent,canonical_base:a.canonical_base,
    canonical_run:a.run_id,canonical_job:a.job_id,canonical_run_attempt:1,
    canonical_artifact:a.artifact_id,archive_bytes:a.artifact.size_in_bytes,
    archive_sha256:a.artifact.digest.slice(7),payload_files:input.payload_files,
    expected_endpoint_audits:3,required_final_endpoints:["N228ClosingPrefix85.first228_phase54_head_ge_ten"],
    required_fresh_modules:["P196.N228ClosingPrefix85.Phase53HeadLowerBound"],
    expected_selected_modules_sorted:["P196.N228ClosingPrefix85.Phase53HeadLowerBound"],
    expected_archive_member_count:68,expected_archive_members:names,expected_receipt_file_count:52,
    archive_member_count_basis:"Derived from 52 exact logged receipt paths plus 16 distinct unchanged workflow ancillary paths. Original archive bytes and members have not been observed.",
    validator:a.validator,launcher:a.launcher,delivery:a.delivery,input_pins:a.input_pins,
    scope:a.scope,canonical_manifest:a.manifest,canonical_workflow:a.workflow,
    canonical_controls_review:a.canonical_controls_review,canonical_activation:a.canonical_activation,
    canonical_observation_qualification:"The owner collected the original canonical job log exactly once. Canonical compilation, one fresh official replay and three audits passed. No first-owner archive or validator action has occurred.",
    ownership_reservation:{
      canonical_original_log_and_outcome_collection:"/root/dedup_and_closure",
      first_intake_preparation:"/root/dedup_and_closure",
      future_single_intake_owner:"/root/dedup_and_closure",
      final_intake_controls_review:"/root",
      future_actual_output_review:"/root/carry_invariant",
      publication:"/root/dedup_and_closure",
      execution_hold:"Root independent final controls PASS, fresh absent-ref/unencoded-branch/search/zero-run/commit guards and immutable owner intent are required before the single first transfer and validator."
    },
    actual_source_binding_packet:a.source_packet,
    actual_source_binding_review:a.source_peer_pin,
    actual_source_binding_comparison:a.source_comparison,
    original_canonical_outcome:a.outcome,original_canonical_log:a.original_log,
    acceptance_qualification:"Canonical Lean compilation, official replay and three axiom audits passed. Original artifact members are derived, not observed. Final remote controls, one first owner intake and independent actual-output review remain required.",
    scope_qualification:"Necessary structure only; arbitrary finite tails, complete borders and all independent laps. No existence or whole-prefix exclusion claim.",
    accepted_transport_template:t.bindings,
    actual_source_bindings_ready:true,
    canonical_workflow_may_be_absent_from_thin_original_artifact:true,
    canonical_workflow_exact_checkout_binding_required:true
  });
  for(const k of ["prospective_source_packet","prospective_source_review","source_qualified_as_two_phase56_exclusions_only"])delete c[k];
  const contract=encode(c),contractPin=identity(contract), edits=[];
  function replace(raw,before,after,label){
    check(before!==after,"nontrivial:"+label);
    const count=raw.split(before).length-1;
    check(count>0,"found:"+label);
    const output=raw.split(before).join(after);
    check(output.split(after).join(before)===raw,"inverse:"+label);
    edits.push({label,before,after,count,input:identity(raw),output:identity(output)});
    return output;
  }
  let transport=t.transport;
  for(const [before,after,label] of [
    ["phase55-high-branch","phase53-head-lower","lane"],
    ["Phase55HighBranchExclusions","Phase53HeadLowerBound","module"],
    ["N228ClosingPrefix85Phase55HighBranch","N228ClosingPrefix85Phase53HeadLowerBound","registry"],
    [t.contract.canonical_source,a.source_commit,"canonical commit"],
    [t.contract.canonical_tree,a.source_tree,"canonical tree"],
    ["RUN = "+t.contract.canonical_run,"RUN = "+a.run_id,"canonical run"],
    ["JOB = "+t.contract.canonical_job,"JOB = "+a.job_id,"canonical job"],
    ["ARTIFACT = "+t.contract.canonical_artifact,"ARTIFACT = "+a.artifact_id,"original artifact"],
    ["SIZE = "+t.contract.archive_bytes,"SIZE = "+a.artifact.size_in_bytes,"archive size"],
    [t.contract.archive_sha256,a.artifact.digest.slice(7),"archive digest"],
    [t.contract.input_pins["exact_artifact/verification.json"],a.report.sha256,"report digest"],
    [t.contract.input_pins["exact_artifact/source_bound_receipt.json"],a.receipt_pin.sha256,"receipt digest"],
    [t.bindings.contract.sha256,contractPin.sha256,"contract digest"],
    [t.contract.validator.sha256,a.validator.sha256,"validator digest"],
    [t.contract.launcher.sha256,a.launcher.sha256,"launcher digest"],
    [t.contract.delivery.sha256,a.delivery.sha256,"delivery digest"],
    ["EXPECTED_ARCHIVE_MEMBER_COUNT = 83","EXPECTED_ARCHIVE_MEMBER_COUNT = 68","archive count"],
    ["EXPECTED_RECEIPT_FILE_COUNT = 67","EXPECTED_RECEIPT_FILE_COUNT = 52","receipt count"],
    ["EXPECTED_FRESH_REPLAYS, EXPECTED_UNCHANGED_REPLAYS, 8)","EXPECTED_FRESH_REPLAYS, EXPECTED_UNCHANGED_REPLAYS, 3)","contract audit count"],
    ["gate['endpoints_audited'] == 8","gate['endpoints_audited'] == 3","actual gate audit count"]
  ])transport=replace(transport,before,after,label);
  const transportEdits=edits.splice(0),transportPin=identity(transport);
  let workflow=t.workflow;
  workflow=replace(workflow,"phase55-high-branch","phase53-head-lower","workflow lane");
  workflow=replace(workflow,t.bindings.transport.sha256,transportPin.sha256,"workflow transport hash");
  const workflowEdits=edits.splice(0),workflowPin=identity(workflow);
  for(const token of ["512 * 1024**2","(60, 60)","timeout=330","z.testzip() is None","EXPECTED_FRESH_REPLAYS == 1"])
    check(transport.includes(token),"unchanged guard:"+token);
  for(const token of ["timeout-minutes: 15","fetch-depth: 2","persist-credentials: false","cancel-in-progress: false","include-hidden-files: true"])
    check(workflow.includes(token),"unchanged workflow guard:"+token);
  check(!transport.includes("Phase55HighBranch") && !transport.includes("phase55-high-branch"),"no active old lane");
  check(c.expected_closure_modules===89 && c.expected_baseline_modules===88 && c.expected_selected_modules===1 && c.expected_fresh_replays===1 && c.expected_unchanged_replays===0,"unchanged source/replay counts");
  return {contract,transport,workflow,pins:{contract:contractPin,transport:transportPin,workflow:workflowPin},transport_edits:transportEdits,workflow_edits:workflowEdits,checks,checks_passed:checks.length};
}

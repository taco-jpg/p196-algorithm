function validateJointRuntimeRepair(input, hash) {
  const checks = [];
  function need(ok, label) { if (!ok) throw new Error(label); checks.push(label); }
  function inverse(parent, child, derivation) {
    let forward=parent;
    for(const e of derivation.edits) {
      need(forward.slice(e.offset,e.offset+e.old.length)===e.old, 'Forward span '+e.label);
      forward=forward.slice(0,e.offset)+e.replacement+forward.slice(e.offset+e.old.length);
    }
    need(forward===child, 'Exact forward source');
    let backward=child;
    for(const e of [...derivation.edits].reverse()) {
      need(backward.slice(e.offset,e.offset+e.replacement.length)===e.replacement, 'Inverse span '+e.label);
      backward=backward.slice(0,e.offset)+e.old+backward.slice(e.offset+e.replacement.length);
    }
    need(backward===parent, 'Exact inverse source');
  }
  for(const key of ['restorer','coordinator','workflow','diagnostic']) inverse(input.parents[key],input.sources[key],input.derivations[key]);
  need(input.derivations.restorer.edits.length===1 && input.derivations.coordinator.edits.length===2 && input.derivations.workflow.edits.length===7 && input.derivations.diagnostic.edits.length===7, 'Exact bounded edits');
  function blocks(text) {
    const matches=[...text.matchAll(/^(?:def|class) ([A-Za-z_][A-Za-z_0-9]*)\b/gm)];
    return Object.fromEntries(matches.map((m,i)=>[m[1],text.slice(m.index,i+1<matches.length?matches[i+1].index:text.length)]));
  }
  const parentBlocks=blocks(input.parents.coordinator),newBlocks=blocks(input.sources.coordinator);
  const unchanged=[];
  for(const [name,body] of Object.entries(parentBlocks)) if(name!=='context') {
    need(newBlocks[name]===body, 'Unchanged coordinator block '+name);unchanged.push(name);
  }
  const diagOld=blocks(input.parents.diagnostic),diagNew=blocks(input.sources.diagnostic);
  for(const name of ['emit','exact_regular_bytes']) need(diagOld[name]===diagNew[name], 'Unchanged safe diagnostic helper '+name);
  need(input.sources.diagnostic.includes('MAX_FILE_BYTES = 2 * 1024 * 1024') && input.sources.diagnostic.includes('MAX_TOTAL_BYTES = 8 * 1024 * 1024') && input.sources.diagnostic.includes('CHUNK_BYTES = 3072'), 'Original diagnostic bounds');
  const selection=input.sources.diagnostic.split('    selections = [\n')[1].split('    ]\n')[0];
  need(selection.split('\n').filter(x=>x.trim().startsWith("('")).length===20, 'Exactly20 fixed diagnostic files');
  need(!/import (subprocess|urllib|zipfile)|os\.system|Popen\(/.test(input.sources.diagnostic), 'No diagnostic execution or network imports');
  const originalPlan=JSON.parse(input.originalHostedPlan),plan=JSON.parse(input.newHostedPlan);
  for(const key of Object.keys(originalPlan)) if(!['branch','workflow_path','workflow_sha256','restorer_sha256'].includes(key)) need(JSON.stringify(originalPlan[key])===JSON.stringify(plan[key]), 'Unchanged hosted plan field '+key);
  need(hash(input.requirements).sha256===originalPlan.requirements_sha256 && plan.requirements_sha256===originalPlan.requirements_sha256, 'All original requirement bytes unchanged');
  const req=JSON.parse(input.requirements),strict=JSON.parse(input.strictPlan);
  const runtime=plan.repair.new_runtime_directory;
  need(runtime==='/workspace/scratch/41adaf5a294f/profile_strengthened_witness/first_compile/hosted_official_runtime', 'Exact fresh runtime path');
  need(req.destinations.length===1556 && Object.keys(req.contents).length===848 && req.destinations.every(row=>row.path!==runtime&&!row.path.startsWith(runtime+'/')), 'New runtime disjoint from all original1556 destinations');
  const relative=runtime.slice('/workspace/scratch/41adaf5a294f/'.length);
  need(Object.keys(strict.files).length===1537 && Object.keys(strict.files).every(path=>path!==relative&&!path.startsWith(relative+'/')), 'New runtime disjoint from all1537 strict plan inputs');
  need(hash(input.strictPlan).sha256===plan.official_plan_sha256 && hash(input.freezer).sha256===plan.freezer_sha256 && hash(input.wrapper).sha256===plan.wrapper_sha256, 'Original strict plan freezer and wrapper unchanged');
  need(plan.helper_sha256==='6060ede25bca29038521a3c6756fde10aaae89b5d9232bb217670ac51d047b1c', 'Original same-object helper');
  const directories=["compile_preparation_history","compile_history","source_packet","harness/history","prepared_source","hosted_first_compile"];
  for(const dir of directories) need(runtime!=='/workspace/scratch/41adaf5a294f/profile_strengthened_witness/first_compile/'+dir&&!runtime.startsWith('/workspace/scratch/41adaf5a294f/profile_strengthened_witness/first_compile/'+dir+'/'), 'New runtime outside freezer scan '+dir);
  need(!runtime.startsWith('/workspace/scratch/41adaf5a294f/profile_strengthened_witness/first_compile/official_gate/'), 'New runtime outside gate history scan');
  need(plan.branch.endsWith('-repair1') && plan.workflow_path.endsWith('-repair1.yml'), 'Separate owned first-proof continuation');
  need(input.sources.workflow.includes('if: always()') && input.sources.workflow.includes('hosted_official_runtime/NATIVE_RUNTIME_READY.json') && input.sources.workflow.includes('hosted_official_runtime/NATIVE_RUNTIME_FAILED.json'), 'Fresh runtime records retained and printed in original job');
  need(plan.per_stage_timeout_seconds===1200 && plan.official_wrapper_outer_timeout_seconds===2460 && plan.address_space_limit_bytes===8589934592 && plan.accepted_dependencies===82 && plan.target_closure===83 && plan.actual_official_expected_protection_entries===1701, 'Original proof resource and protection scope');
  need(plan.repair.original_freezer_invocations===0&&plan.repair.original_official_wrapper_invocations===0&&plan.repair.original_target_source_compilations===0, 'No completed original proof stage to repeat');
  return {schema:'p196-joint-runtime-isolation-repair-static-readback-v1',status:'PASS_SOURCE_ONLY_EXACT_RUNTIME_ISOLATION_REPAIR',checks:checks.length,check_labels:checks,unchanged_coordinator_blocks:unchanged,restorer_edits:1,coordinator_edits:2,workflow_edits:7,diagnostic_edits:7,original_destinations:1556,distinct_payloads:848,accepted_dependencies:82,target_closure:83,strict_plan_files:1537,complete_official_protection_entries:1701,source_execution:0,compiler_calls:0,checker_calls:0,restorations:0,freezer_calls:0,wrapper_calls:0,archive_reads:0,controls:0,native_queries:0,activation:'PENDING_INDEPENDENT_REVIEW'};
}

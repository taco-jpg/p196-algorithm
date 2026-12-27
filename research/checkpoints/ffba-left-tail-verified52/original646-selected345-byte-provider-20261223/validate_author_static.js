function validateCopy345(files, H) {
  const checks = [];
  const eq = (a,b) => {
    if (a===b) return true;
    if (a===null||b===null||typeof a!=="object"||typeof b!=="object"||Array.isArray(a)!==Array.isArray(b)) return false;
    const x=Object.keys(a).sort(),y=Object.keys(b).sort();
    return JSON.stringify(x)===JSON.stringify(y)&&x.every(k=>eq(a[k],b[k]));
  };
  const check=(name,ok)=>checks.push({name,pass:!!ok});
  const json=p=>JSON.parse(files[p]);
  const core=json("core678.json"), old=json("history/core677.json");
  const spec=json("copy646_spec.json"), consumer=json("consumer_contract.json");
  const selected=json("selected345_pairs.json"), prior=json("prior_selected344_pairs.json");
  const closure=json("accepted345_closure.json"), plan=json("original646_target_plan.json");
  const catalog=json("original646_provider_catalog.json");
  const root=json("root_authority/original646_root_intake.json");
  const batch=json("root_authority/original646_batch_projection.json");
  const savedProvider=json("root_authority/original646_provider_projection.json");
  const savedRuntime=json("root_authority/original646_runtime_projection.json");
  const accepted=json("original646_acceptance_projection.json");
  const publication=json("root_authority/publication_commit.json");
  const code=files["copy_original646_selected345.py"];
  check("core:count",core.accepted_count===678&&core.pairs.length===678);
  check("core:old677literal",old.accepted_count===677&&eq(core.pairs.slice(0,677),old.pairs));
  check("core:old-digest",core.previous_core_sha256===H.id(files["history/core677.json"]).sha256);
  check("core:root-digest",core.root_original_intake_sha256===H.id(files["root_authority/original646_root_intake.json"]).sha256);
  check("root:summary",eq(root.summary,{checks:45,passed:45,failed:0,accepted_before:677,accepted_after:678,new_successes:1,failed_targets:1,unattempted_targets:46}));
  check("root:all45",root.checks.length===45&&root.checks.every(c=>c.pass===true));
  check("root:all-exact-names",eq(root.checks.map(c=>c.name),json("root_authority/expected_intake_check_names.json")));
  check("root:closed",root.original_endpoint==="PERMANENTLY_CLOSED"&&root.accepted_proofs_replayed_by_Root===0);
  check("publication:commit",publication.sha==="29f1f7e6d9c4a424612892c3e19a256cf1e2af4f");
  check("publication:tree",publication.tree.sha==="1a369b21887dfa180e89c259f78fd927813a7792");
  check("publication:sole-parent",publication.parents.length===1&&publication.parents[0].sha==="81337156f4e4407aed264ced89d254e1c351612b");
  check("batch:accepted",eq(batch.completed_targets,[root.accepted]));
  check("batch:failed",eq(batch.active_target,root.failed)&&batch.active_target.position===2);
  check("batch:binding-flags",batch.all344_and48_sources_tools_and_verified_prefix_unchanged===true&&batch.all344_provider_pairs_runtime_zip_and_receipts_unchanged===true);
  check("batch:source-plan",batch.plan_sha256===H.id(files["original646_target_plan.json"]).sha256);
  check("batch:catalog",batch.provider_catalog_sha256===H.id(files["original646_provider_catalog.json"]).sha256);
  check("batch:core",batch.core_sha256===H.id(files["history/core677.json"]).sha256);
  check("batch:closure",batch.closure_sha256===plan.authority.closure_sha256);
  check("batch:result",batch.original_result_sha256===core.new_original_batch_receipt_sha256);
  check("batch:two-attempts",batch.builder_call_attempts===2&&eq(batch.builder_targets,plan.targets.slice(0,2).map(x=>x.module)));
  check("admission:one678",eq(accepted.new_pairs,core.pairs.slice(677))&&eq(accepted.accepted_ordinals,[678]));
  check("admission:unattempted46",eq(accepted.unattempted_targets,plan.targets.slice(2).map(x=>x.module))&&accepted.unattempted_targets.length===46);
  check("admission:receipt-exact",H.id(files["root_authority/original646_success_builder_receipt.json"]).sha256===root.accepted.original_builder_receipt.sha256);
  check("admission:receipt-object",eq(json("root_authority/original646_success_builder_receipt.json"),root.accepted.original_builder_result));
  check("artifact:exact-root",eq(json("retained_artifact_metadata.json"),root.artifact));
  check("artifact:id",spec.artifact.id===17979357904);
  check("artifact:bytes",spec.artifact.size_in_bytes===1177848081);
  check("artifact:digest",spec.artifact.sha256==="8f5b9941b6165d8af6ddfa9f445177f01188293c1560904779b10e602b2133a4");
  check("artifact:head",spec.artifact.workflow_run.head_sha==="41e71742d1d4c71d2f649d9761e6d46c24b27633");
  check("artifact:run",spec.artifact.workflow_run.id===52118158170);
  check("inputs:all40",Object.keys(spec.input_pins).length===40);
  for(const [path,pin] of Object.entries(spec.input_pins)) {
    check("pin:"+path,typeof files[path]==="string"&&eq(H.id(files[path]),pin));
  }
  check("prior:344",prior.length===344&&eq(prior,[...catalog.providers.original645].sort((a,b)=>a.ordinal-b.ordinal)));
  check("catalog:exact344",catalog.union_pairs===344&&catalog.selected_pairs===344&&catalog.current_tuple_authority===677&&eq(catalog.excluded_superset_modules,[]));
  check("selection:345",selected.length===345&&spec.selected_pairs===345);
  check("closure:345",closure.accepted_pairs===345&&closure.pairs.length===345&&closure.current_authority===678&&closure.maximum_ordinal===678);
  const ordered=[], seen=new Set(), priorMap=new Map(prior.map(r=>[r.module,r]));
  let bytes=0,previous=0,newCount=0,priorCount=0;
  for(const row of selected) {
    const name=row.module, authoritative=core.pairs[row.ordinal-1];
    check("ordinal:"+name,Number.isInteger(row.ordinal)&&row.ordinal>previous&&row.ordinal<=678);
    check("unique:"+name,!seen.has(name));
    for(const key of ["module","imports","source_sha256","object_sha256"])check("tuple:"+name+":"+key,eq(row[key],authoritative[key]));
    check("order:"+name,row.imports.every(m=>!m.startsWith("P196.")||seen.has(m)));
    const fresh=row.ordinal===678, origin=fresh?root.accepted:priorMap.get(name);
    const provenance=fresh?"ORIGINAL646_ACCEPTED_SUCCESS_PREFIX":"ORIGINAL646_SELECTED344_STAGED_INPUT";
    check("origin:"+name,!!origin&&row.provenance===provenance);
    if(fresh)newCount++;else priorCount++;
    check("root:"+name,row.original_location==="p196_native646_middle_fifteen/lean");
    for(const kind of ["source","object"]) {
      const member=row[kind],relative=name.replaceAll(".","/")+(kind==="source"?".lean":".olean");
      const size=fresh?(kind==="source"?plan.targets[0].source_bytes:origin.object_bytes):origin[kind].bytes;
      check("member-relative:"+name+":"+kind,member.relative===relative);
      check("member-suffix:"+name+":"+kind,member.archive_suffix==="p196_native646_middle_fifteen/lean/"+relative);
      check("member-absolute:"+name+":"+kind,member.original_absolute_path==="/home/runner/work/_temp/"+member.archive_suffix);
      check("member-size:"+name+":"+kind,member.bytes===size&&size>0&&size<=67108864);
      check("member-sha:"+name+":"+kind,member.sha256===row[kind+"_sha256"]);
      check("member-mode:"+name+":"+kind,member.mode==="0444"&&member.mode_semantics==="COPIED_DESTINATION_ONLY_NOT_AN_ARCHIVE_MODE_PIN");
      check("member-unobserved:"+name+":"+kind,member.full_archive_member===null&&member.crc32===null&&member.archive_mode===null);
      bytes+=member.bytes;
    }
    ordered.push(Object.fromEntries(["ordinal","module","imports","source_sha256","object_sha256"].map(k=>[k,row[k]])));
    seen.add(name);previous=row.ordinal;
  }
  check("selection:groups",priorCount===344&&newCount===1&&eq(spec.selected_groups,{ORIGINAL646_SELECTED344_STAGED_INPUT:344,ORIGINAL646_ACCEPTED_SUCCESS_PREFIX:1}));
  check("selection:all-prior",prior.every(r=>seen.has(r.module)));
  check("selection:no-failure",!seen.has(root.failed.module));
  check("selection:full-closure",eq(ordered,closure.pairs));
  check("selection:proof-bytes",bytes===274013192&&spec.selected_pair_bytes===bytes);
  check("selection:total",bytes+560416578===834429770&&spec.selected_total_bytes===834429770&&spec.opened_member_body_limit===691);
  const acceptedMap=new Map(core.pairs.map((r,i)=>[r.module,{...r,ordinal:i+1}]));
  const pendingMap=new Map(plan.targets.slice(1).map(r=>[r.module,r]));
  const needed=new Set(),visited=new Set(),missing=[];
  function walk(m) {
    if(!m.startsWith("P196.")||visited.has(m))return;
    visited.add(m);const r=acceptedMap.get(m),t=pendingMap.get(m);
    if(r){needed.add(m);r.imports.forEach(walk);}
    else if(t)t.direct_imports.forEach(walk);
    else missing.push(m);
  }
  for(const t of pendingMap.values())t.direct_imports.forEach(walk);
  check("closure:recursive",missing.length===0&&needed.size===345&&[...needed].every(m=>seen.has(m)));
  for(const [k,v] of Object.entries(plan.providers[0].receipt_expected))check("saved-provider:"+k,typeof savedProvider[k]===typeof v&&eq(savedProvider[k],v));
  for(const k of plan.providers[0].zero_counters)check("saved-provider-zero:"+k,Number.isInteger(savedProvider[k])&&savedProvider[k]===0);
  check("saved-provider:job",eq(savedProvider.new_job,root.accepted.new_job));
  check("runtime:path",savedRuntime.runtime_archive_path==="/home/runner/work/_temp/p196_native646_original645_copy344/runtime/P196_Completion36_Runtime_51818078399.zip");
  check("runtime:hash",savedRuntime.zip_sha256==="52623f15a4f977229e2ee7c4fedd8725fa497917a99cd3ec2ba3a066f51b2d38"&&savedRuntime.zip_bytes===560416578);
  check("runtime:provider-digest",savedRuntime.provider_receipt_sha256===H.id(files["root_authority/original646_provider_projection.json"]).sha256);
  check("runtime:typed-path",eq(spec.auxiliary_runtime_archive,consumer.runtime_archive)&&spec.auxiliary_runtime_archive.original_absolute_path===savedRuntime.runtime_archive_path);
  check("runtime:unobserved",spec.auxiliary_runtime_archive.full_archive_member===null&&spec.auxiliary_runtime_archive.crc32===null&&spec.auxiliary_runtime_archive.archive_mode===null);
  check("guards:member",spec.guards.max_accepted_source_or_object_member_bytes===67108864);
  check("guards:archive",spec.guards.max_archive_members===10000&&spec.guards.max_archive_expanded_bytes===1177848081);
  check("guards:disk",spec.guards.transport_disk_free_minimum_bytes===1177848081+834429770+64*1024*1024);
  check("guards:single-download",spec.guards.download_attempts===1);
  check("guards:unchanged-native",eq(spec.explicit_transport_bound_delta.proof_guards,json("history/copy645_spec.json").explicit_transport_bound_delta.proof_guards));
  check("consumer:source",eq(consumer.script_identity,H.id(code)));
  check("consumer:spec",eq(consumer.specification_identity,H.id(files["copy646_spec.json"])));
  check("consumer:691",consumer.receipt_expected.opened_archive_member_bodies===691&&consumer.receipt_expected.selected_bytes===834429770);
  check("consumer:paths",consumer.receipt_file==="copy646_receipt.json"&&consumer.members_file==="selected345_members.json"&&consumer.downloaded_enclosing_zip_relative==="P196_Original646_52118158170.zip");
  const fs=json("validation/complete_function_bodies.json");
  check("functions:12",fs.length===12);
  for(const row of fs) {
    check("function-before:"+row.name_before,eq(H.id(row.before),row.before_identity));
    check("function-after:"+row.name_after,eq(H.id(row.after),row.after_identity));
    check("function-contained:"+row.name_after,code.includes(row.after));
  }
  check("functions:8-literal",fs.slice(0,8).every(r=>r.literal&&r.before===r.after));
  check("copy-member:only-count",fs[9].before.replace("<= 689","<= 691")===fs[9].after);
  check("main:only-entry",fs[11].before.replace("copy645(packet, work)","copy646(packet, work)")===fs[11].after);
  check("source:no-placeholder",!/@[A-Z0-9_]+@/.test(code));
  for(const [path,beforePath,afterPath]of[
    ["source_delta.json","history/copy_original645_selected344.py","copy_original646_selected345.py"],
    ["specification_delta.json","history/copy645_spec.json","copy646_spec.json"],
    ["consumer_delta.json","history/Copy344_consumer.json","consumer_contract.json"]]) {
    const d=json(path),edits=d.edits||d.text_edits;
    let f=files[beforePath],r=files[afterPath];
    check("delta-before:"+path,eq(H.id(f),d.before));check("delta-after:"+path,eq(H.id(r),d.after));
    for(const e of [...edits].reverse()) {
      check("delta-forward-interval:"+path+":"+e.before_offset,f.slice(e.before_offset,e.before_offset+e.before.length)===e.before);
      check("delta-inverse-interval:"+path+":"+e.after_offset,r.slice(e.after_offset,e.after_offset+e.after.length)===e.after);
      f=f.slice(0,e.before_offset)+e.after+f.slice(e.before_offset+e.before.length);
      r=r.slice(0,e.after_offset)+e.before+r.slice(e.after_offset+e.after.length);
    }
    check("delta-forward:"+path,f===files[afterPath]);check("delta-inverse:"+path,r===files[beforePath]);
  }
  const failed=checks.filter(x=>!x.pass);
  return {schema:"p196-copy345-author-static-validation/v1",status:failed.length?"FAIL":"PASS",checks,summary:{checks:checks.length,passed:checks.length-failed.length,failed:failed.length},subject_execution:false,proof_or_payload_actions:0};
}

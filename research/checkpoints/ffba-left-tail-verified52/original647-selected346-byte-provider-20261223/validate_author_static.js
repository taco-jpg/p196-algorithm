function validateCopy346(files, H) {
  const checks = [];
  const eq = (a,b) => {
    if (a===b) return true;
    if (a===null||b===null||typeof a!=="object"||typeof b!=="object"||Array.isArray(a)!==Array.isArray(b)) return false;
    const x=Object.keys(a).sort(),y=Object.keys(b).sort();
    return JSON.stringify(x)===JSON.stringify(y)&&x.every(k=>eq(a[k],b[k]));
  };
  const check=(name,ok)=>checks.push({name,pass:!!ok});
  const json=p=>JSON.parse(files[p]);
  const core=json("core679.json"), old=json("history/core678.json");
  const spec=json("copy647_spec.json"), consumer=json("consumer_contract.json");
  const selected=json("selected346_pairs.json"), prior=json("prior_selected345_pairs.json");
  const closure=json("accepted346_closure.json"), plan=json("original647_target_plan.json");
  const catalog=json("original647_provider_catalog.json");
  const root=json("root_authority/original647_root_intake.json");
  const original=json("root_authority/original647_success_target_wrapper.json");
  const batch=json("root_authority/original647_batch_projection.json");
  const savedProvider=json("root_authority/original647_provider_projection.json");
  const savedRuntime=json("root_authority/original647_runtime_projection.json");
  const accepted=json("original647_acceptance_projection.json");
  const publication=json("root_authority/publication_commit.json");
  const code=files["copy_original647_selected346.py"];
  check("core:count",core.accepted_count===679&&core.pairs.length===679);
  check("core:old677literal",old.accepted_count===678&&eq(core.pairs.slice(0,678),old.pairs));
  check("core:old-digest",core.previous_core_sha256===H.id(files["history/core678.json"]).sha256);
  check("core:root-digest",core.root_original_intake_sha256===H.id(files["root_authority/original647_root_intake.json"]).sha256);
  check("root:counts",root.checks===32&&root.passed===32&&root.failed===0);
  check("root:all32",root.rows.length===32&&root.rows.every(c=>c.pass===true));
  check("root:all-exact-ids",eq(root.rows.map(c=>c.id),json("root_authority/expected_intake_check_names.json")));
  check("root:closed",root.original_endpoint==="CLOSED_AFTER_ONE_ACQUISITION");
  check("root:admission",root.previous_accepted===678&&root.admitted_ordinal===679&&root.whole_batch_success===false&&eq(root.admitted_tuple,core.pairs[678]));
  check("publication:commit",publication.sha==="6bc2ce7b5c199491f10a2e7b35ae25721c3e9828");
  check("publication:tree",publication.tree.sha==="3b89263cbda12a681ed9d6fc76bd2f085b5c7a37");
  check("publication:sole-parent",publication.parents.length===1&&publication.parents[0].sha==="5e24fc9af68fe68fbce68447afaff282c433e231");
  check("batch:accepted",eq(batch.completed_targets,[original]));
  check("batch:failed",batch.active_target.module===root.failed_module&&batch.active_target.position===2);
  check("batch:binding-flags",batch.all345_and47_sources_tools_and_verified_prefix_unchanged===true&&batch.all345_provider_pairs_runtime_zip_and_receipts_unchanged===true);
  check("batch:source-plan",batch.plan_sha256===H.id(files["original647_target_plan.json"]).sha256);
  check("batch:catalog",batch.provider_catalog_sha256===H.id(files["original647_provider_catalog.json"]).sha256);
  check("batch:core",batch.core_sha256===H.id(files["history/core678.json"]).sha256);
  check("batch:closure",batch.closure_sha256===plan.authority.closure_sha256);
  check("batch:projection",core.new_original_batch_receipt_scope==="SAVED_TERMINAL_CONSOLE_PROJECTION"&&core.new_original_batch_receipt_sha256===H.id(files["root_authority/original647_batch_projection.json"]).sha256);
  check("batch:declared-result",batch.original_result_sha256===core.new_original_result_declared_sha256);
  check("batch:two-attempts",batch.builder_call_attempts===2&&eq(batch.builder_targets,plan.targets.slice(0,2).map(x=>x.module)));
  check("admission:one678",eq(accepted.new_pairs,core.pairs.slice(678))&&eq(accepted.accepted_ordinals,[679]));
  check("admission:unattempted46",eq(accepted.unattempted_targets,plan.targets.slice(2).map(x=>x.module))&&accepted.unattempted_targets.length===45);
  check("admission:receipt-exact",H.id(files["root_authority/original647_success_builder_receipt.json"]).sha256===original.original_builder_receipt.sha256);
  check("admission:receipt-object",eq(json("root_authority/original647_success_builder_receipt.json"),original.original_builder_result));
  check("artifact:exact-root",eq(json("retained_artifact_metadata.json"),root.artifact));
  check("artifact:id",spec.artifact.id===17983022349);
  check("artifact:bytes",spec.artifact.size_in_bytes===1193891973);
  check("artifact:digest",spec.artifact.sha256==="a6453c7eca9561b789a62292d2a4c924042c7140016b22c03e630b0586b068f6");
  check("artifact:head",spec.artifact.workflow_run.head_sha==="bfbba4e629ed85825cba2b20d480e7e4f7254f8e");
  check("artifact:run",spec.artifact.workflow_run.id===52127067577);
  check("inputs:exact-count",Object.keys(spec.input_pins).length===48);
  for(const [path,pin] of Object.entries(spec.input_pins)) {
    check("pin:"+path,typeof files[path]==="string"&&eq(H.id(files[path]),pin));
  }
  check("prior:345",prior.length===345&&eq(prior,[...catalog.providers.original646].sort((a,b)=>a.ordinal-b.ordinal)));
  check("catalog:exact344",catalog.union_pairs===345&&catalog.selected_pairs===345&&catalog.current_tuple_authority===678&&eq(catalog.excluded_superset_modules,[]));
  check("selection:346",selected.length===346&&spec.selected_pairs===346);
  check("closure:346",closure.accepted_pairs===346&&closure.pairs.length===346&&closure.current_authority===679&&closure.maximum_ordinal===679);
  const ordered=[], seen=new Set(), priorMap=new Map(prior.map(r=>[r.module,r]));
  let bytes=0,previous=0,newCount=0,priorCount=0;
  for(const row of selected) {
    const name=row.module, authoritative=core.pairs[row.ordinal-1];
    check("ordinal:"+name,Number.isInteger(row.ordinal)&&row.ordinal>previous&&row.ordinal<=679);
    check("unique:"+name,!seen.has(name));
    for(const key of ["module","imports","source_sha256","object_sha256"])check("tuple:"+name+":"+key,eq(row[key],authoritative[key]));
    check("order:"+name,row.imports.every(m=>!m.startsWith("P196.")||seen.has(m)));
    const fresh=row.ordinal===679, origin=fresh?original:priorMap.get(name);
    const provenance=fresh?"ORIGINAL647_ACCEPTED_SUCCESS_PREFIX":"ORIGINAL647_SELECTED345_STAGED_INPUT";
    check("origin:"+name,!!origin&&row.provenance===provenance);
    if(fresh)newCount++;else priorCount++;
    check("root:"+name,row.original_location==="p196_native647_middle_fifteen/lean");
    for(const kind of ["source","object"]) {
      const member=row[kind],relative=name.replaceAll(".","/")+(kind==="source"?".lean":".olean");
      const size=fresh?(kind==="source"?plan.targets[0].source_bytes:origin.object_bytes):origin[kind].bytes;
      check("member-relative:"+name+":"+kind,member.relative===relative);
      check("member-suffix:"+name+":"+kind,member.archive_suffix==="p196_native647_middle_fifteen/lean/"+relative);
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
  check("selection:groups",priorCount===345&&newCount===1&&eq(spec.selected_groups,{ORIGINAL647_SELECTED345_STAGED_INPUT:345,ORIGINAL647_ACCEPTED_SUCCESS_PREFIX:1}));
  check("selection:all-prior",prior.every(r=>seen.has(r.module)));
  check("selection:no-failure",!seen.has(root.failed_module));
  check("selection:full-closure",eq(ordered,closure.pairs));
  check("selection:proof-bytes",bytes===277097924&&spec.selected_pair_bytes===bytes);
  check("selection:total",bytes+560416578===837514502&&spec.selected_total_bytes===837514502&&spec.opened_member_body_limit===693);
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
  check("closure:recursive",missing.length===0&&needed.size===346&&[...needed].every(m=>seen.has(m)));
  for(const [k,v] of Object.entries(plan.providers[0].receipt_expected))check("saved-provider:"+k,typeof savedProvider[k]===typeof v&&eq(savedProvider[k],v));
  for(const k of plan.providers[0].zero_counters)check("saved-provider-zero:"+k,Number.isInteger(savedProvider[k])&&savedProvider[k]===0);
  check("saved-provider:job",eq(savedProvider.new_job,original.new_job));
  check("runtime:path",savedRuntime.runtime_archive_path==="/home/runner/work/_temp/p196_native647_original646_copy345/runtime/P196_Completion36_Runtime_51818078399.zip");
  check("runtime:hash",savedRuntime.zip_sha256==="52623f15a4f977229e2ee7c4fedd8725fa497917a99cd3ec2ba3a066f51b2d38"&&savedRuntime.zip_bytes===560416578);
  check("runtime:provider-digest",savedRuntime.provider_receipt_sha256===H.id(files["root_authority/original647_provider_projection.json"]).sha256);
  check("runtime:typed-path",eq(spec.auxiliary_runtime_archive,consumer.runtime_archive)&&spec.auxiliary_runtime_archive.original_absolute_path===savedRuntime.runtime_archive_path);
  check("runtime:unobserved",spec.auxiliary_runtime_archive.full_archive_member===null&&spec.auxiliary_runtime_archive.crc32===null&&spec.auxiliary_runtime_archive.archive_mode===null);
  check("guards:member",spec.guards.max_accepted_source_or_object_member_bytes===67108864);
  check("guards:archive",spec.guards.max_archive_members===10000&&spec.guards.max_archive_expanded_bytes===1193891973);
  check("guards:disk",spec.guards.transport_disk_free_minimum_bytes===1193891973+837514502+64*1024*1024);
  check("guards:single-download",spec.guards.download_attempts===1);
  check("guards:unchanged-native",eq(spec.explicit_transport_bound_delta.proof_guards,json("history/copy646_spec.json").explicit_transport_bound_delta.proof_guards));
  check("consumer:source",eq(consumer.script_identity,H.id(code)));
  check("consumer:spec",eq(consumer.specification_identity,H.id(files["copy647_spec.json"])));
  check("consumer:693",consumer.receipt_expected.opened_archive_member_bodies===693&&consumer.receipt_expected.selected_bytes===837514502);
  check("consumer:paths",consumer.receipt_file==="copy647_receipt.json"&&consumer.members_file==="selected346_members.json"&&consumer.downloaded_enclosing_zip_relative==="P196_Original647_52127067577.zip");
  const fs=json("validation/complete_function_bodies.json");
  check("functions:12",fs.length===12);
  for(const row of fs) {
    check("function-before:"+row.name_before,eq(H.id(row.before),row.before_identity));
    check("function-after:"+row.name_after,eq(H.id(row.after),row.after_identity));
    check("function-contained:"+row.name_after,code.includes(row.after));
  }
  check("functions:8-literal",fs.slice(0,8).every(r=>r.literal&&r.before===r.after));
  check("copy-member:only-count",fs[9].before.replace("<= 691","<= 693")===fs[9].after);
  check("main:only-entry",fs[11].before.replace("copy646(packet, work)","copy647(packet, work)")===fs[11].after);
  check("source:no-placeholder",!/@[A-Z0-9_]+@/.test(code));
  for(const [path,beforePath,afterPath]of[
    ["source_delta.json","history/copy_original646_selected345.py","copy_original647_selected346.py"],
    ["specification_delta.json","history/copy646_spec.json","copy647_spec.json"],
    ["consumer_delta.json","history/Copy345_consumer.json","consumer_contract.json"]]) {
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
  return {schema:"p196-copy346-author-static-validation/v1",status:failed.length?"FAIL":"PASS",checks,summary:{checks:checks.length,passed:checks.length-failed.length,failed:failed.length},subject_execution:false,proof_or_payload_actions:0};
}

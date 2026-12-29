return function current246Custody(input,H){
  const d=JSON.parse(input.sidecars.descriptor),m=JSON.parse(input.sidecars.main),i=JSON.parse(input.sidecars.index),c=JSON.parse(input.sidecars.carrier),r=JSON.parse(input.sidecars.readback);
  const f=c.files,obs=[];const add=(id,pass,evidence={})=>obs.push({id,pass,...evidence});
  const equalPin=(a,b)=>["bytes","sha256","git_blob_sha1","mode"].every(k=>a?.[k]===b?.[k]);
  add("complete28_path_sets",i.member_count===28&&c.member_count===28&&r.member_count===28&&Object.keys(f).length===28&&JSON.stringify(i.members.map(x=>x.path).sort())===JSON.stringify(Object.keys(f).sort()));
  for(const item of i.members){
    const raw=f[item.path],pin=typeof raw==="string"?H.fingerprint(raw):null;
    const manifest=c.manifest.find(x=>x.path===item.path),readback=r.members.find(x=>x.path===item.path);
    add("whole_body."+item.path,!!pin&&equalPin(pin,item)&&equalPin(pin,manifest)&&equalPin(pin,readback)&&item.origin.kind==="git_blob"&&item.origin.blob_sha===pin.git_blob_sha1,
      {pin,origin_qualified:"Whole embedded text authenticated through the complete immutable carrier; direct standalone reachability is not newly asserted for every historical member."});
  }
  const sidecarMap={main:"main",complete_origin_index:"index",complete_text_carrier:"carrier",whole_readback:"readback"};
  for(const [field,key]of Object.entries(sidecarMap))add("descriptor_whole_sidecar."+field,equalPin(d[field],H.fingerprint(input.sidecars[key])));
  add("whole_author_main_same_member",f["AUTHOR_REPORT.json"]===input.sidecars.main);
  const currentSource=f["source/OneEightLow111FourBaseTwoEighteenReturn.lean.txt"],currentAudit=f["source/OneEightLow111FourBaseTwoEighteenReturnLiteralAudit.lean.txt"];
  add("early_source_reading_is_final",currentSource===input.source);
  add("early_full_audit_reading_is_final",currentAudit===input.audit);
  add("source_all_current_pins",equalPin(H.fingerprint(currentSource),d.source)&&equalPin(d.source,m.source)&&equalPin(d.source,r.source));
  add("audit_all_current_pins",equalPin(H.fingerprint(currentAudit),d.full_literal_audit)&&equalPin(d.full_literal_audit,m.full_literal_audit)&&equalPin(d.full_literal_audit,r.full_literal_audit));
  const copies={
    "reference/OneEightLow111FourBaseTwoLowerOne.lean.txt":"source244",
    "reference/OneEightLow111FourBaseTwoLowerOneLiteralAudit.lean.txt":"audit244",
    "reference/SOURCE244_GENUINE_REVIEW.json":"peer244",
    "reference/OneEightLow111FourLowerFiniteExit.lean.txt":"source242",
    "reference/OneEightLow111FourLowerFiniteExitLiteralAudit.lean.txt":"audit242",
    "reference/OneEightLow111SmallSurvivorSuccessor.lean.txt":"source228",
    "reference/OneEightLow111LowerReturn.lean.txt":"lower_source",
    "reference/LOWER_RETURN_ACTUAL56324_ADMISSION.json":"lower_admission",
    "reference/ActualAncestorPhaseClosure.lean.txt":"phase_source"
  };
  for(const [path,key]of Object.entries(copies))add("independent_held_dependency."+key,f[path]===input.references[key]);
  const b=JSON.parse(f["ACCEPTED_LOWER_SUPPLIER_BINDING.json"]),q=JSON.parse(input.lower_queue),admission=JSON.parse(input.references.lower_admission);
  const node=q.nodes.find(x=>x.module==="OneEightLow111LowerReturn");
  add("actual_whole_queue_selected_node",JSON.stringify(node)===JSON.stringify(b.exact_historical_node));
  add("accepted_lower_source_from_original_queue",equalPin(node.source.binding,H.fingerprint(input.references.lower_source)));
  add("accepted_lower_original_receipt_source_commit",admission.source_commit===b.source_queue_commit&&b.source_queue_commit==="ac91e75f3e4bfe5593ab54a0ecf382ff6f80cbe7");
  add("accepted_lower_receipt_binding",equalPin(b.actual_admission,H.fingerprint(input.references.lower_admission)));
  add("historical_pending_node_qualified",node.status==="SOURCE_ONLY_PENDING_FIRST_NATIVE"&&b.scope.includes("preparation history")&&b.selected_module_status==="THREE_PASS_COMPONENT");
  add("current_author_no_self_peer",d.genuine_current_source_peer===null&&m.source_status.genuine_current_source_peer===null&&r.genuine_current_peer===null);
  add("current_source_only_status",d.status==="SOURCE_ONLY_UNCOMPILED_READY_FOR_GENUINE_REVIEW"&&m.source_status.native_compile===false&&m.source_status.object===null&&m.original_parent.status.includes("source-only"));
  add("no_author_native_provider_or_ref_action",d.native_execution===0&&d.provider_execution===0&&d.controller_creation===0&&d.executor_probes===0&&d.old_suites===0&&d.ref_mutations===0);
  add("17_17_4_4_inventory_bound",JSON.stringify(d.full_public_arguments)==="[17,17]"&&d.source_ordered_commands===4&&d.audit_ordered_commands===4&&d.full_literal_declarations===2);
  const history=JSON.parse(f["PREFREEZE_OBSERVATIONS.json"]);
  add("author_selector_history_preserved",history.source_or_audit_corrections===0&&history.observations.length===1&&history.observations[0].retained_passes===143&&history.observations[0].focused_new_checks===1&&typeof f["history/INITIAL_AUTHOR_COMPARISONS.json"]==="string"&&typeof f["history/INITIAL_AUTHOR_CHECKER.js"]==="string");
  return {schema:"p196-source246-current-independent-custody-comparisons-v1",observations:obs,passed:obs.filter(x=>x.pass).length,total:obs.length,failures:obs.filter(x=>!x.pass),historical_suites_repeated:0,author_suite_execution:0,native_execution:0};
};
return function projectPreparedRebind(configRaw, guardRaw, readyRaw, H, mode) {
  function stable(x) {
    if (Array.isArray(x)) return x.map(stable);
    if (x && typeof x === "object") return Object.fromEntries(Object.keys(x).sort().map(k => [k, stable(x[k])]));
    return x;
  }
  function encoded(x) {
    return JSON.stringify(stable(x), null, 2).replace(/[\u007f-\uffff]/g, c => "\\u" + c.charCodeAt(0).toString(16).padStart(4, "0")) + "\n";
  }
  function need(ok, message) { if (!ok) throw Error(message); }
  function same(a,b) { return encoded(a) === encoded(b); }
  const C=JSON.parse(configRaw),F=JSON.parse(guardRaw),R=JSON.parse(readyRaw);
  need(mode === "REVIEW_ONLY" || mode === "FROZEN", "Explicit projection mode required");
  need(F.schema === "p196.root972.current-native-source-guard.v2" &&
       F.owner === "Root972" && F.target === "646137d668645465989a23a11863737669216e09",
       "Wrong singleton guard");
  need(mode === "REVIEW_ONLY" ? (F.status === "UNSELECTED_ROOT_REVIEW_PENDING" && F.execution_authorized === false) :
       (F.status === "ROOT_FROZEN_ONE_NATIVE_ENTRY" && F.execution_authorized === true),
       "Guard status does not match projection mode");
  need(same(C.fresh_authority.pin,H.pin(guardRaw)) && same(C.prepared_origin,F.prepared_origin),
       "Guard/configuration binding differs");
  need(same(C.prepared_origin.ready.pin,H.pin(readyRaw)) &&
       same(R.config,C.prepared_origin.config.pin) && same(R.adapter,C.prepared_origin.adapter.pin),
       "Original prepared tuple differs");
  need(R.target === "646137" && R.source === F.target && R.module === F.module &&
       R.provider_count === 125 && R.restored_accepted_objects.length === 125 &&
       R.context_files.length === 253 && R.runtime_records.length === 1497,
       "Original singleton scope differs");
  need(F.guards.length === 8 && F.guards.every((g,i) => g.label === "Guard"+(i+1) &&
       g.status === "SEALED_EXACT_SOURCE_SCOPE"), "Unsealed guards");
  const inputs=F.inputs;
  const A={
    reservation:inputs.reservation.pin,registry:inputs.registry.pin,
    consumption:C.fresh_authority.pin,global_consumption:inputs.global_consumption.pin,
    active_selection:C.fresh_authority.pin,owner_snapshot:inputs.owner_snapshot.pin,
    join:C.fresh_authority.pin,target_unconsumed:true,
    scope:"PINNED_PREENTRY_SNAPSHOT_LOCAL_DURABLE_ENTRY_REVALIDATED_SEPARATELY",provider_overlap:0,
    observed_global_counts:[F.registry_count,F.global_consumed_count],local_consumption_union:F.consumed_count,
    canonical_registry_adoption_by_this_run:false,private_task_or_ci_identity_claimed:false,
    external_original_outcomes:"EXACT_ORIGINAL_GUARD1_TO8_RECORDS_BOUND",
    active_selection_record_role:"PINNED_GUARD1_TO8_AND_ROOT972_OWNERSHIP",
    externally_reserved_count:F.reserved_source_ids.length,canonical_global_snapshot_mutated:false,
    guard_scopes:F.guards.map(g=>({label:g.label,authority:g.authority.pin,selection:g.selection.pin,
      consumed:[...g.consumed_source_ids].sort(),selected:[...g.source_ids].sort()})),
    known_consumed_source_ids:[...F.consumed_source_ids].sort(),
    reserved_source_ids:[...F.reserved_source_ids].sort(),
    original_local_overlay:inputs.local_overlay.pin,
    retained_historical_exclusions:inputs.historical_selection.pin,
    consumption_scope:"KNOWN_ACTUAL_CONSUMPTION_PLUS_CONSERVATIVE_SELECTED_EXCLUSIONS"
  };
  const record={
    schema:"p196.root972.prepared-authority-rebind.v1",
    status:"EXACT_ORIGINAL_CONTEXT_FRESH_AUTHORITY_BOUND_NATIVE_NOT_RUN",
    target:"646137",source:F.target,module:F.module,context:R.context,original_ready:H.pin(readyRaw),
    original_config:R.config,original_adapter:R.adapter,fresh_config:H.pin(configRaw),
    fresh_adapter:C.adapter_pin,fresh_guard:C.fresh_authority.pin,public_authority:A,
    context_files:H.pin(encoded(R.context_files)),runtime_records:H.pin(encoded(R.runtime_records)),
    restored_accepted_objects:H.pin(encoded(R.restored_accepted_objects)),
    selected_target:H.pin(encoded(R.selected_target)),provider_count:125,context_file_count:253,
    runtime_record_count:1497,native_actions:0,provider_builds:0,provider_replays:0,
    restoration_actions:0,fixture_runs:0,original_ready_modified:false,
    mathematical_source_audit_or_provider_change:false
  };
  const raw=encoded(record);
  return {mode,execution_authority_created:false,
          qualification:"Pure expected-byte projection only. The runtime adapter independently validates every pinned input, guard receipt, prepared context and local consumption state before it may create this receipt.",
          public_authority:A,record,raw,pin:H.pin(raw),
          receipt_path:R.context+"/AUTHORITY_REBIND.json",
          run_arguments:["run","--target","646137","--config-sha256",H.pin(configRaw).sha256,
             "--ready-sha256",H.pin(readyRaw).sha256,"--rebind-sha256",H.pin(raw).sha256]};
};
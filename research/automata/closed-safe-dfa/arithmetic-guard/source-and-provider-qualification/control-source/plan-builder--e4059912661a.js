function buildGuard21ObserverPlan(I,H){
 const canonical=v=>v===null||typeof v!=="object"?JSON.stringify(v):Array.isArray(v)?"["+v.map(canonical).join(",")+"]":"{"+Object.keys(v).sort().map(k=>JSON.stringify(k)+":"+canonical(v[k])).join(",")+"}";
 const digest=v=>{const p=H.textPin(canonical(v));return{sha256:p.sha256,bytes:p.bytes};};
 const d=I.descriptor,m=I.manifest,k=I.catalogue;
 const records=d.rows.map(row=>({
 module:row.module,source:row.source,object:row.object,status:"RESTORED_EXACT_PRIOR_QUALIFIED_OBJECT",kind:row.kind,
 original_guard20_cache:d.cache,original_guard20_adoption:d.root_adoption,
 original_snapshot_locator:row.snapshot_locator,original_snapshot_digest:row.snapshot_digest,
 original_qualification_locator:row.qualification_locator,original_qualification_digest:row.qualification_digest,
 retained_carrier:row.transport,original_qualification_scope_unchanged:true,new_full_public_type_credit:0,
 source_compiler_invocations:0,provider_compiler_invocations:0,imported_type_audit_invocations:0,
 original_endpoint_requests:0,old_archive_downloads:0,historical_registry_or_ledger_writes:0
 }));
 const providers=d.rows.map((r,i)=>({index:i,module:r.module,source:r.source,object:r.object,imports:r.imports,kind:r.kind,transport:r.transport,
 restore_receipt_path:"restored_"+i+"/RESTORE_RECEIPT.json",expected_restore_record_digest:digest(records[i]),
 original_snapshot_locator:r.snapshot_locator,original_qualification_locator:r.qualification_locator,
 original_qualification_digest:r.qualification_digest,catalogue_row:k.rows[i]}));
 const targets=m.build_order.map(t=>({
 index:t.index,module:t.module,source:t.source,source_path:"source_"+t.index+"/SOURCE.lean.txt",
 relative_source:t.relative_source,role:t.role,imports:t.imports,evidence_kind:t.evidence_kind,
 ordered_audits:t.audits,literal_ordered_audits:t.literal_ordered_audits,
 whole_target_digest:digest(t),driver:t.public_type_audit,
 source_object_path:"source_"+t.index+"/"+t.module.split(".").at(-1)+".olean",
 type_folder:"source_"+t.index+"_public_types",source_api:t.author_api,closed_source_peer:t.independent_peer
 }));
 const catalogueMeta=Object.fromEntries(Object.entries(k).filter(([key])=>key!=="rows"));
 const plan={
 schema:"P196_GUARD21_RESULT_OBSERVER_EXPECTED_PLAN_V1",status:"EXPECTED_FROZEN_CONTRACT_NOT_ACTUAL_RUN_EVIDENCE",
 repository:"taco-jpg/p196-algorithm",task:m.task,checkpoint_root:m.checkpoint_root,workflow_path:m.workflow_path,activation_path:m.activation_path,
 frozen:I.frozen,manifest:I.manifestPin,selection:m.selection,guard20_snapshot:m.guard20_snapshot,restoration_helper:m.restoration_helper,
 controller_review:{scope:"Exact frozen controls with independent whole control, copy component and bounded bootstrap reviews; source peers are bound per target.",whole:I.wholePeer,bootstrap:I.bootstrapPeer,freeze:I.freezePeer,copy_component:I.copyPeer,root_primary:I.rootPrimary,root_types:I.rootTypes},
 limits:m.limits,runtime:m.runtime,official_sdk_modules:["Std","Lean"],counts:m.counts,providers,targets,
 prior_carrier_catalog:m.prior_carrier_catalog,prior_catalogue_metadata:catalogueMeta,
 omission_inventory_path:"control_evidence/CLOUD_CARRIER_INVENTORY.json",
 omission_inventory_schema:"P196_GUARD21_ARTIFACT_RETAINED_CLOUD_OMISSION_INVENTORY_V1",
 omission_contract:{allowed_payloads:24,payload_bytes:20546673,object_bytes:29846296,catalogue_always_byte_read:true,inventory_always_byte_read:true,all_new_source_type_object_bytes_required:true,prior_scope_credit_added:0},
 foundation_carrier:providers[0].transport,foundation_relation:"Prior qualified compressed-to-object identity retained; observer performs no new decompression or provider proof.",
 zero_replay_policy:{provider_source_calls:0,prior_imported_type_replays:0,old_original_endpoint_requests:0,old_archive_downloads:0,historical_registry_or_ledger_writes:0,automatic_retry_allowed:false,separate_official_object_checker:false},
 subset_qualification:{available_current:45,copied_native:22,copied_external:2,omitted_available_current:21,historical_qualified_omissions_retained:48,total_original_qualified_omissions_not_revoked:69,new_external_full_type_credit:0},
 unknown_live_fields:["original run_id","original job_id","actual stage_commit","actual activation_commit","Root-authenticated original log/custody record identity","complete original output member catalogue and exact emitted bytes","actual final24-carrier omission inventory","all process outcomes/streams/elapsed times","new source/audit object identities","complete BATCH/cache or preserved incomplete-control disposition"],
 prior_authority_inputs:{cache:d.cache,adoption:d.root_adoption,inventory:d.inventory,original_custody:d.original_custody,old_carrier_catalog:d.original_carrier_catalog},
 qualification:"Expected controls and pinned prior identities are not outcomes. Only actual complete source plus imported-type evidence can yield new candidates. Exact prior-carrier omission witnesses grant no new provider/source/type credit. No actual orbit, maximality, rank or P196 conclusion.",
 execution:{source:0,provider:0,type_audit:0,endpoint:0,ref:0}
 };
 return{plan,records};
}
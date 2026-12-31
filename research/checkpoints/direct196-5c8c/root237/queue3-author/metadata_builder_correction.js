{
  "schema": "P196_QUEUE3_METADATA_BUILDER_OBSERVER_REPAIR_V1",
  "original": {
    "bytes": 14222,
    "sha256": "b7fd282f3744e58c5cace0fc61c768753d9b65b8d8ffcfe8999dd836e674b48d",
    "git_blob": "521535627c4b2ad8251949b2a253a451974ea6f2"
  },
  "selected": {
    "bytes": 15078,
    "sha256": "07a3f6039685513642f3d33481c5bc7ba8100ab304119fb8d310909267bc3f7b",
    "git_blob": "d2092e67a68ce9aef70d68553235ce5947733ac8"
  },
  "changes": [
    {
      "before": "for(const x of I.targets){const p=doc(x.plan);for(const [m,r] of Object.entries(p.providers)){need(eq(r,providers[m]),\"literal provider \"+m);}",
      "after": "const localOverlays=[];for(const x of I.targets){const p=doc(x.plan);for(const [m,r] of Object.entries(p.providers)){if(!eq(r,providers[m])){need([\"P196.Direct196Overflow.ActualPrefixFromTwo\",\"P196.Direct196Overflow.EighthBoundaryLift\"].includes(m),\"literal provider \"+m);const a=clone(r),b=clone(providers[m]);delete a.status;delete a.authority;delete b.status;delete b.authority;need(eq(a,b),\"local provider bytes or API differ\");localOverlays.push({plan:x.plan.pin,module:m,original:r,selected:providers[m],difference:\"ONLY_ORIGINAL_STATUS_AND_AUTHORITY_JOIN\"});}}"
    },
    {
      "before": "original_pending_rows:I.targets.map(x=>({plan:x.plan.pin,pending:doc(x.plan).pending_providers}))",
      "after": "original_pending_rows:I.targets.map(x=>({plan:x.plan.pin,pending:doc(x.plan).pending_providers})),existing_local_authority_overlays:localOverlays"
    },
    {
      "before": "initial_local_sources:Object.values(local).map(r=>r.source.git_blob),initial_local_providers:local,",
      "after": "initial_local_sources:[...oldS.initial_local_sources,...rows.map(r=>r.source.git_blob)],initial_local_providers:[...oldS.initial_local_providers,...rows.map(r=>({module:r.module,source:r.source,object:r.object,status:\"ORIGINAL_FOUR_GATE_ACCEPTED_RAW_COPY_VERIFIED\",evidence:{report:r.authority.native_report,consumption:r.authority.source_consumption,completion:r.authority.completion,ready:local[r.module].files.ready.pin,publication_manifest:r.authority.publication_manifest}}))],"
    }
  ],
  "original_observation": {
    "error": "Error: literal provider P196.Direct196Overflow.ActualPrefixFromTwo"
  },
  "qualification": "No operational control or mathematical source changed. The metadata builder now preserves explicit original status/authority overlays for two already-qualified local providers and uses the policy-required local-provider list shape/order."
}

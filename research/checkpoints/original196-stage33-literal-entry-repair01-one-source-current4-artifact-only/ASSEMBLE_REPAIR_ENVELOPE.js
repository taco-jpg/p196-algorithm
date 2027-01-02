function buildLiteral33RepairEnvelope(x,H) {
 const old=JSON.parse(x.old_manifest),m=JSON.parse(x.old_manifest),ns=x.namespace,cat=JSON.parse(x.catalog),t=cat.sources[0],b=JSON.parse(x.old_budget);
 b.controller=H(x.controller);
 const slots=b.immutable_metadata_pins.filter(z=>z.roles.includes("current_source_catalog"));
 if(slots.length!==1)throw Error("Exact source catalogue budget row required");
 slots[0].pin=H(x.catalog);
 const budget=JSON.stringify(b,null,2)+"\n";
 const template=JSON.parse(x.old_templates);
 template.renderer=H(x.renderer);template.inputs.catalog_text=H(x.catalog);
 template.outputs.global_path=m.global_source_entry_prefix+"/"+t.source_identity.git_blob+".json";
 template.admission.begin="<!-- "+ns.admission+" -->";template.admission.end="<!-- /"+ns.admission+" -->";
 const templates=JSON.stringify(template,null,2)+"\n";
 m.status="AUTHOR_PREPARED_DISTINCT_ROOT_CONTROL_PENDING";m.prefix=ns.prefix;m.claim_marker=ns.marker;m.workflow_path=".github/workflows/"+ns.slug+".yml";m.workflow_job_name=ns.job;
 m.controller_identity=H(x.controller);m.workflow_identity=H(x.workflow);m.source_catalog=H(x.catalog);
 m.excluded_prior_source_ids=x.exclusions;
 m.source_selection.source_ids=[t.source_identity.git_blob];m.source_selection.ordered=[{module:t.module,source:t.source_identity,entry_kind:t.entry_kind}];
 m.source_selection.scope="Only the fresh measured literal196 stage33 canonical proof repair. Consumed c056 is excluded; no held or continuation source is selected.";
 m.read_only_route.budget=H(budget);
 m.root_binding_details.typed_renderer=H(x.renderer);m.root_binding_details.typed_templates=H(templates);
 m.root_binding_details.admission_delimiters={begin:template.admission.begin,end:template.admission.end};
 m.activation_policy.sole_added_activation_file=ns.prefix+"/ACTIVATE.json";
 m.review_evidence.source_review=t.source_review;
 m.review_evidence.selected_controller_delta=x.delta;m.review_evidence.selected_assembler=x.core_builder;m.review_evidence.static_budget=H(budget);
 m.review_evidence.literal_entry_repair={
  status:"FRESH_SOURCE_NATIVE_PENDING",
  executed_controller:H(x.old_controller),executed_prepared_manifest:H(x.old_manifest),executed_frozen_manifest:H(x.old_frozen_manifest),
  executed_source_catalog:H(x.old_catalog),original_final_INDEX:x.old_INDEX,original_complete_API:x.old_API,mandatory_original_API_route:x.old_API_route,
  executed_Root_control:x.old_Root_control,consumed_c056_predecessor:t.predecessor,
  exact_source_delta:x.source_delta,complete_driver_unchanged:old.source_selection.literal_imported_driver,
  scope:"Fresh proof-body successor after a measured canonical_stage33 heartbeat failure. Original c056 binding remains held and excluded. All four accepted copy qualifications, verification/runtime/entry predicates and resource caps remain literal; no accepted proof replay.",
  source_authority:"Fresh original-source path only; no continuation authority."
 };
 m.review_evidence.current_distinct_control_review={status:"PENDING_DISTINCT_ROOT_CONTROL"};m.review_evidence.Root_freeze_review=null;
 return {budget,templates,manifest:JSON.stringify(m,null,2)+"\n"};
}

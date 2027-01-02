function buildCurrent8RepairEnvelope(x,H) {
 const ns=x.namespace, m=JSON.parse(x.old_manifest), budget=JSON.parse(x.old_budget);
 budget.controller=H(x.controller);
 const budget_text=JSON.stringify(budget,null,2)+"\n";
 m.prefix=ns.prefix;m.claim_marker=ns.marker;m.workflow_path=".github/workflows/"+ns.slug+".yml";m.workflow_job_name=ns.job;
 m.controller_identity=H(x.controller);m.workflow_identity=H(x.workflow);
 m.execution_budget.model=H(budget_text);
 m.root_binding_details.typed_renderer=H(x.renderer);
 m.root_binding_details.admission_delimiters=["<!-- "+ns.admission+" -->","<!-- /"+ns.admission+" -->"];
 m.activation_policy.sole_added_activation_file=ns.prefix+"/ACTIVATE.json";
 m.review_evidence.environment_namespace_repair={
  status:"AUTHOR_PREPARED_NARROW_DISTINCT_ROOT_CONTROL_PENDING",
  original_prepared_manifest:H(x.old_manifest),original_frozen_manifest:H(x.old_frozen_manifest),
  original_controller:H(x.old_controller),original_complete_INDEX:x.original_INDEX,original_complete_API:x.original_API,mandatory_original_API_route:x.original_API_route,
  original_Root_control:x.original_Root_control,
  actual_failed_run_zero_adoption:H(x.zero_adoption),actual_failed_run_summary:H(x.zero_summary),
  exact_current_controller_renderer_workflow_delta:x.delta,core_reproduction_recipe:x.core_builder,
  authority_scope:"Environment-only namespace successor. The failed current8 run created no current files or admission and consumed no compiler entry or continuation. Original current7 e24 authority stays exactly in the unchanged policy; this environment failure is not replacement source authority.",
  measured_terminal_exception:"EntryBudgetReached while waiting for Root exact original-run bindings",
  additional_measured_artifact_mismatch:"The predecessor upload_package used the old current7 prefix while its strict renderer required current8. Uploader, renderer and fallback now use one fresh environment-repair namespace.",
  original_endpoint_recalled:false,resource_limits_changed:false,mathematical_sources_changed:false,accepted_providers_changed:false,sole_continuation_paths_changed:false
 };
 m.review_evidence.current_distinct_control_review={status:"PENDING_DISTINCT_ROOT_CONTROL"};
 m.review_evidence.Root_freeze_review=null;
 return{budget:budget_text,manifest:JSON.stringify(m,null,2)+"\n"};
}

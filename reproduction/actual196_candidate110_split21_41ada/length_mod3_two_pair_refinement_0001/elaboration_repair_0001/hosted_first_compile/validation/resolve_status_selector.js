function resolveStatusSelector(coordinator, plan, required, prior) {
 const check={name:"current_status_chain.coordinator_plan_selector",pass:
  coordinator.includes("need(review['status'] == plan['required_review_status'] and review['module'] == MODULE and") &&
  plan.required_review_status===required.status &&
  prior.coordinator_has_literal===false && prior.wrapper_has_literal===true,
  evidence:{operative_selector:"review['status'] == plan['required_review_status']",status:plan.required_review_status}};
 return {schema:"p196.generic_length.repair1.status_selector_correction.v1",finding:"The new static comparator incorrectly required a literal PASS string in the coordinator; its accepted code consumes the exact current plan status.",resolution:"Use the actual plan-bound coordinator selector. No program, source, plan, request or proof change.",retained_prior_passes:248,prior_failed_rows:1,checks:[check],passed:check.pass?1:0,failed:check.pass?0:1,unaffected_checks_replayed:0,subject_calls:0};
}
return resolveStatusSelector;

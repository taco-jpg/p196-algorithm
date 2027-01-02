export function buildNative38ObserverBinding(d,H){
 const j=k=>JSON.parse(d[k].raw),clone=x=>JSON.parse(JSON.stringify(x));
 const p=clone(j("unbound_plan")),o=j("origin"),act=j("activation"),gr=j("gate_receipt"),pub=j("publisher_receipt"),pr=j("publisher_result");
 if(o.head!==pr.commit||o.stage!==pr.parent||!H.equal(pr.activation,d.activation.pin))throw Error("Exact supplied origin differs from actual publisher result");
 if(!H.equal(act.controller,p.frozen.controller)||!H.equal(act.manifest,p.frozen.manifest)||!H.equal(act.workflow,p.frozen.workflow))throw Error("Frozen current controls differ");
 p.status="BOUND_TO_EXACT_ORIGINAL_NATIVE38_PENDING_ROOT_REVIEW";
 p.frozen.control_peer=clone(d.control_peer.pin);p.frozen.release=clone(d.release.pin);p.frozen.activation=clone(d.activation.pin);
 p.original_activation=clone(act);
 p.expected_run.id=o.run_id;p.expected_run.job_id=o.job_id;p.expected_run.head=o.head;p.expected_run.stage=o.stage;
 p.root_stage_readback=clone(d.initial_stage_readback.pin);
 p.current_publication_history={
  status:"ACTUAL_ROOT_PUBLICATION_COMPLETE_ORIGINAL_RUN_TERMINAL",
  publisher_invocations:pub.publisher_invocations,actual_native_activations:pub.publication_successful===true?1:null,
  activation_receipt:clone(d.publisher_receipt.pin),publisher_entry:clone(d.publisher_entry.pin),publication_result:clone(d.publisher_result.pin),
  initial_stage_checkpoint:j("initial_stage_readback").commit,initial_stage_readback:clone(d.initial_stage_readback.pin),
  actual_activation_parent:pr.parent,actual_activation_head:pr.commit,automatic_retry:false,
  qualification:"Exact Root publication entry, separate result pin and receipt authenticate the current Native38 origin. The completed data-only gate is separate. Current source/type dispositions and admission remain subject to whole authenticated original evidence."
 };
 const g=p.complete_validation_preflight;
 g.result=clone(d.gate_result.pin);g.receipt=clone(d.gate_receipt.pin);g.envelope=clone(d.gate_envelope.pin);
 g.status=j("gate_result").status;g.actual_helper_invocations=gr.execution.data_only_checker_invocations;
 g.extracted_validate_inputs_invocations=gr.execution.extracted_validate_inputs_invocations;
 g.original_gate_log_requests=gr.original_job_log_requests;g.failed_or_unvisited_sites=gr.unvisited_sites;
 g.network_adapter_calls=j("gate_result").cases[0].api_adapter_attempts.length;
 g.controller_main_invocations=gr.execution.controller_main_invocations;
 g.Lean_invocations=gr.execution.source_compiler_invocations+gr.execution.imported_type_compiler_invocations;
 g.provider_restores=gr.execution.provider_restores;g.runtime_installs=gr.execution.runtime_installs;
 g.gate_route="CLOSED_NO_REENTRY";g.entry=clone(d.gate_entry.pin);g.origin=clone(gr.origin);
 g.final_predicate_sites=gr.predicate_sites;g.final_require_evaluations=gr.require_evaluations;
 g.previous_closed_failed_attempt.receipt=clone(d.failed_gate_receipt.pin);
 p.unbound_fields=[];
 p.current_original_evidence={
  run:clone(d.run.pin),jobs:clone(d.jobs.pin),result:clone(d.original_result.pin),inventory:clone(d.inventory.pin),custody:clone(d.custody.pin),
  original_log_receipt:clone(d.original_log_receipt.pin),original_job_log:clone(d.original_log.pin),
  whole_member_readback:clone(d.member_readback.pin),physical_checkpoint:j("member_readback").commit,physical_readback:clone(d.physical_readback.pin),
  complete_original_job_log_requests:j("original_log_receipt").complete_original_job_log_requests,
  qualification:"Saved Root-authenticated whole current evidence. The observer derives the complete source/type/candidate partition from all original inventory bytes with every existing gate unchanged; no admission is inferred here.",
  initial_member_readback:clone(d.initial_member_readback.pin),original_log_entry:clone(d.original_log_entry.pin),
  raw_tree:j("original_result").raw_tree,original_batch:clone(d.batch.pin),
  prior_compact_run:clone(d.compact_run.pin),
  full_run_completion:"Full individual original run metadata supplies all retained observer-required fields. The earlier compact run remains historical; no missing fields were synthesized."
 };
 p.unbound_preparation={
  source:clone(d.unbound_source.pin),plan:clone(d.unbound_plan.pin),
  source_inverse:clone(d.unbound_source_inverse.pin),plan_inverse:clone(d.unbound_plan_inverse.pin),
  checker:clone(d.unbound_checker.pin),input_map:clone(d.unbound_input_map.pin),checks:clone(d.unbound_checks.pin),
  interface:clone(d.unbound_interface.pin),actual_observer_invocations:0,
  qualification:"The genuine preparation snapshot had no assigned native origin and remains unentered. This successor binds only the Root-supplied actual origin and publication/gate records."
 };
 p.current_origin_binding=clone(d.origin.pin);
 const planRaw=JSON.stringify(p,null,2)+"\n",planPin=H.textPin(planRaw);
 const before="const EXPECTED_PLAN="+JSON.stringify(d.unbound_plan.pin)+";";
 const after="const EXPECTED_PLAN="+JSON.stringify(planPin)+";";
 if(d.unbound_source.raw.split(before).length!==2)throw Error("Unique immutable plan binding required");
 const sourceRaw=d.unbound_source.raw.replace(before,after),sourcePin=H.textPin(sourceRaw);
 return {plan:p,planRaw,planPin,sourceRaw,sourcePin};
}

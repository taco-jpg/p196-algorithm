function buildNative36ObserverPreparation(d,H){
 const clone=x=>JSON.parse(JSON.stringify(x)),must=(v,m)=>{if(!v)throw Error(m)},m=d.manifest.data,prior=d.prior_plan35.data;
 for(const[k,w]of Object.entries(d))if(w&&w.pin&&typeof w.raw==="string")must(H.equal(H.textPin(w.raw),w.pin),"Whole exact observer-preparation input "+k);
 must(m.schema==="P196_FINITE196_NATIVE36_MANIFEST_V1"&&m.counts.copied_providers===195&&m.counts.new_sources===9&&m.counts.public_types===28&&m.counts.ordered_audits===28,"Exact current36 controls and same nine");
 must(H.equal(prior.targets,m.build_order)&&H.equal(prior.counts,m.counts),"Literal prior fixed source/type list");
 must(d.zero35.data.execution.observer_invocations===0&&d.zero35.data.execution.adopter_invocations===0&&d.zero35.data.execution.controller_successful_execution===0,"Actual35 zero-entry history");
 must(H.equal(d.zero35.data.uninvoked_observer_preparation.source,d.prior_source35.pin)&&H.equal(d.zero35.data.uninvoked_observer_preparation.plan,d.prior_plan35.pin),"Original35 observer was preparation only");
 must(d.python_result.data.status==="COMPLETE_SYNTAX_ONLY_PASS"&&d.python_result.data.comparisons===38&&d.python_result.data.findings.length===0&&H.equal(d.python_result.data.subjects.final_controller,d.controller.pin),"Exact real syntax-only pass");
 const p=clone(prior);
 p.schema="P196_FINITE196_NATIVE36_OBSERVER_PLAN_V1";p.status="UNBOUND_PREPARATION_ONLY_ACTUAL_NATIVE36_ORIGIN_UNASSIGNED";
 p.workflow_path=m.workflow_path;p.checkpoint_root=m.checkpoint_root;
 p.frozen={controller:d.controller.pin,manifest:d.manifest.pin,workflow:d.workflow.pin,control_peer:null,release:null,activation:null};
 p.original_activation={...p.original_activation,schema:"P196_FINITE196_NATIVE36_ACTIVATION_V1",controller:d.controller.pin,manifest:d.manifest.pin,workflow:d.workflow.pin,stage_commit:null,peer:null,release:null};
 p.expected_run={...p.expected_run,id:null,head:null,stage:null,job_id:null,attempt:1,run_number:1};
 p.baseline=clone(m.baseline);
 p.expected_inputs_verified={...p.expected_inputs_verified,manifest:d.manifest.pin,baseline:clone(m.baseline)};
 p.expected_restore={...p.expected_restore,authority:clone(m.baseline)};
 p.input_contract={...p.input_contract,schema:"P196_FINITE196_NATIVE36_OBSERVER_INPUT_V1",custody_schema:"P196_FINITE196_NATIVE36_ROOT_CUSTODY_V1"};
 p.prior_actual_authority={...p.prior_actual_authority,native35_zero_entry_history:{closure:d.zero35.pin,history:clone(d.zero35.data),new_adoption_created:false,observer_invoked:false,adopter_invoked:false}};
 p.syntax_only_preflight={qualification:d.syntax_qualification.pin,result:d.python_result.pin,receipt:d.python_receipt.pin,comparisons:38,subject_module_executions:0,Lean_invocations:0,not_the_current_native_origin:true};
 p.root_stage_readback=null;
 p.current_publication_history={...p.current_publication_history,status:"PENDING_ACTUAL_NATIVE36_PUBLICATION",qualification:"No actual Native36 publication identity or execution count is assigned by this preparation. The separate completed Root Python syntax-only job did not execute the subject controller or Lean. Root supplies authenticated original Native36 publisher and run/job records before binding and any actual observer call."};
 p.qualification="Prepare-only same-nine Native36 plan on the unchanged actual195/current1130 adoption34 authority. Exact Native35 parse-only zero entry and its wholly uninvoked observer preparation are retained separately, without inventing an observation or adoption. The completed38/0 Python syntax-only job is not a native/source/type invocation or the current native origin. All source/type/object/runtime/axiom/partition gates and the numeric native311-runtime path are literal. Actual Native36 run/job/head/stage/activation/publisher records remain unassigned until Root supplies them. Complete earlier Native32 two-outcome, Native33 zero-entry, Native34 adoption and older histories remain literal. Root alone obtains current original evidence and invokes the reviewed observer/adopter.";
 const raw=JSON.stringify(p,null,2)+"\n";
 return{plan:p,raw,inverse:{schema:"P196_NATIVE36_OBSERVER_PREPARATION_PLAN_WHOLE_INVERSE_V1",before:d.prior_plan35.pin,after:H.textPin(raw),before_utf8:d.prior_plan35.raw,after_utf8:raw,forward_exact:true,inverse_exact:true,scope:"Fresh36 identity/control/baseline pins plus exact separate Native35 zero-entry and syntax-only histories. Fixed source/type/restore projections and all earlier actual authority fields remain literal."},execution:{observer:0,native:0,source:0,type:0,provider:0,original_endpoints:0,publisher:0,refs:0}};
}

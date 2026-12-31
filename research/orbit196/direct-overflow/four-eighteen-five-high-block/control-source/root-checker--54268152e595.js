function(I,F,H,author){
 const q=[],t=(name,v)=>q.push({name,pass:!!v}),norm=x=>Array.isArray(x)?x.map(norm):x&&typeof x==="object"?Object.fromEntries(Object.keys(x).sort().map(k=>[k,norm(x[k])])):x,eq=(a,b)=>JSON.stringify(norm(a))===JSON.stringify(norm(b)),p=x=>x&&Number.isInteger(x.bytes)&&x.bytes>=0&&/^[0-9a-f]{40}$/.test(x.git_blob)&&/^[0-9a-f]{64}$/.test(x.sha256);
 const B=I.base,R=I.repair,P=JSON.parse(F.HostedPlan.body),S=JSON.parse(F.StageContract.body),G=JSON.parse(F.Guard.body),C=JSON.parse(F.Config.body),M=JSON.parse(F.InputMap.body);
 t("author381_reproduced",author.passed===381&&author.failed===0);
 for(const[k,v]of Object.entries(F))t("whole_frozen_input:"+k,p(v.pin)&&eq(H.pin(v.body),v.pin));
 for(const k of ["Adapter","Config","Guard","InputMap","Finalizer","CurrentPlan","PeerBinding","TargetSpec","ProviderFunction"])t("unchanged_selected_operational_input:"+k,F[k].body===B[k].body&&eq(F[k].pin,B[k].pin));
 const pp=JSON.parse(R.HostedPlan.body);pp.status="ROOT_FROZEN_HOSTED1902D4_COPIED_PROVIDER";pp.execution.authorized=true;t("only_two_plan_freeze_fields",eq(P,pp));
 t("real_acyclic_adapter_peer",p(P.fresh.independent_adapter_peer)&&P.fresh.independent_adapter_peer.git_blob==="f0eff96c3583e10567765107a4be34fa00688ee7");
 for(const k of ["adapter","config","guard","input_map","finalizer","independent_adapter_peer","source_peer"])t("required_runtime_pin_nonnull:"+k,p(P.fresh[k]));
 t("adapter_runtime_binding",eq(P.fresh.adapter,F.Adapter.pin)&&eq(P.fresh.config,F.Config.pin)&&eq(P.fresh.guard,F.Guard.pin)&&eq(P.fresh.input_map,F.InputMap.pin)&&eq(P.fresh.finalizer,F.Finalizer.pin)&&eq(P.fresh.source_peer,F.PeerBinding.pin));
 t("exact_preflight_actual_pin",eq(P.preflight.pin,F.Preflight.pin)&&P.preflight.test_count===8&&P.preflight.original_test_count===14);
 t("same_131_actual_inputs",P.fresh.files.length===131&&eq(P.fresh.files,M.files)&&eq(M.files,JSON.parse(B.InputMap.body).files)&&P.fresh.files.every(r=>p(r.pin)));
 t("same85pairs173context",P.fresh.effective_provider_count===85&&P.fresh.fresh_context_files===173&&Object.keys(C.provider_basis.providers).length===85);
 t("original4stages_and_counts",eq(P.execution.stages,["compile","default_replay","imported_axiom_audit","full_literal_audit"])&&eq(P.execution.query_events,[2,0,4,2]));
 t("limits_and_consumption_unchanged",eq(P.execution.limits,JSON.parse(B.HostedPlan.body).execution.limits)&&P.execution.runner_budget_seconds===750&&P.execution.finalization_reserve_seconds===30&&P.execution.automatic_retry===false&&P.execution.automatic_target_iteration===false);
 const parse=s=>{const l=s.split("\n"),out={};for(let i=0;i<l.length;i++){const m=l[i].match(/^def (\w+)\(/);if(m){let j=i+1;while(j<l.length&&(l[j]===""||/^[ \t#]/.test(l[j])))j++;out[m[1]]=l.slice(i,j).join("\n");}}return out;};
 const a=parse(F.Controller.body),b=parse(B.Controller.body);t("same10_controller_functions",Object.keys(a).length===10&&eq(Object.keys(a),Object.keys(b)));for(const[k,v]of Object.entries(b))t("literal_operational_function:"+k,a[k]===v);
 t("freeze_controller_pin_only",F.Controller.body===R.Controller.body.replace("PLAN_PIN="+JSON.stringify(R.HostedPlan.pin),"PLAN_PIN="+JSON.stringify(F.HostedPlan.pin)));
 t("freeze_workflow_pin_only",F.Workflow.body===R.Workflow.body.replace("CONTROLLER_PIN="+JSON.stringify(R.Controller.pin),"CONTROLLER_PIN="+JSON.stringify(F.Controller.pin)));
 t("regression_no_dummy_pin",!parse(F.Preflight.body).selected_plan.includes('"git_blob":"0"*40')&&!parse(F.Preflight.body).selected_plan.includes('p["fresh"]["independent_adapter_peer"]={'));
 t("regression_actual_pin_required",F.Preflight.body.includes('self.assertIsNotNone(P["fresh"]["independent_adapter_peer"])')&&F.Preflight.body.includes('G["pin3"](P["fresh"]["independent_adapter_peer"])'));
 t("regression_three_bad_shapes",F.Preflight.body.includes('for malformed in (None, {}, "not-a-pin"):')&&F.Preflight.body.includes('missing["fresh"]["independent_adapter_peer"]=malformed'));
 function tests(s){const l=s.split("\n"),out={};for(let i=0;i<l.length;i++){const m=l[i].match(/^    def (test_\d\d_\w+)\(/);if(m){let j=i+1;while(j<l.length&&!/^    def |^if __name__/.test(l[j]))j++;out[m[1]]=l.slice(i,j).join("\n");}}return out;}
 const at=tests(F.Preflight.body),bt=tests(B.Preflight.body);t("same8_test_names",Object.keys(at).length===8&&eq(Object.keys(at),Object.keys(bt)));for(const[k,v]of Object.entries(bt))if(!k.startsWith("test_04_"))t("unchanged_other_test:"+k,at[k]===v);
 t("new_unique_repair_paths",S.packet_path==="research/checkpoints/root972-hosted1902d4-repair1"&&S.workflow_path===".github/workflows/research-root972-hosted1902d4-repair1.yml"&&F.Controller.body.includes('PACKET="'+S.packet_path+'"')&&F.Controller.body.includes('WORKFLOW="'+S.workflow_path+'"'));
 t("stage138_exact_pin_rows",S.stage_files.length===138&&new Set(S.stage_files.map(r=>r.path)).size===138&&S.stage_files.every(r=>p(r.pin)&&r.mode==="100644"));
 t("corrected_sole_activation_contract",eq(S.activation_rule.sole_child_delta,[{path:S.packet_path+"/ACTIVATE.json",status:"added"}]));
 t("three_stage_control_pins",eq(S.stage_files.find(r=>r.path===S.packet_path+"/CONTROLLER.py").pin,F.Controller.pin)&&eq(S.stage_files.find(r=>r.path===S.packet_path+"/PLAN.json").pin,F.HostedPlan.pin)&&eq(S.stage_files.find(r=>r.path===S.workflow_path).pin,F.Workflow.pin));
 t("first_workflow_attempt",F.Controller.body.includes('G["check_activation_identity"](expected,a,env,event,commit,run)')&&F.Workflow.body.includes('GITHUB_RUN_ATTEMPT"]=="1"')&&F.Workflow.body.includes('GITHUB_RUN_NUMBER"]=="1"'));
 t("old_failure_never_consumed",P.repair1.original_attempt.source_entry==="UNCONSUMED"&&P.repair1.original_attempt.native_calls===0&&P.repair1.original_attempt.run_id===53006586185);
 const A=JSON.parse(F.ActivationTemplate.body);t("frozen_disabled_template_exact_pins",eq(A.controller,F.Controller.pin)&&eq(A.workflow,F.Workflow.pin)&&eq(A.plan,F.HostedPlan.pin)&&A.independent_control_review===null&&A.stage_commit===null);
 return{schema:"p196.actual1902-repair1-root-checks.v1",passed:q.filter(x=>x.pass).length,failed:q.filter(x=>!x.pass).length,checks:q,python_calls:0,native_calls:0,provider_replays:0};
}
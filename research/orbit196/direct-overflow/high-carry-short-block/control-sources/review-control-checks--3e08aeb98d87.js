function(I,F,H){
 const checks=[],test=(name,pass)=>checks.push({name,pass:!!pass});
 const norm=x=>Array.isArray(x)?x.map(norm):x&&typeof x==="object"?Object.fromEntries(Object.keys(x).sort().map(k=>[k,norm(x[k])])):x;
 const eq=(a,b)=>JSON.stringify(norm(a))===JSON.stringify(norm(b)),clone=x=>JSON.parse(JSON.stringify(x));
 const old=I.files,j=k=>JSON.parse(F[k].body),o=k=>JSON.parse(old[k].body);
 for(const[k,v]of Object.entries(F))test("complete_frozen_pin:"+k,eq(H.pin(v.body),v.pin));
 for(const k of ["Adapter","Preflight","Finalizer","CurrentPlan","PeerBinding","TargetSpec"])test("unchanged_body:"+k,F[k].body===old[k].body);
 let g=j("Guard"),og=o("Guard");test("guard_freeze",g.status==="ROOT_FROZEN_ONE_NATIVE_ENTRY"&&g.execution_authorized===true);g.status=og.status;g.execution_authorized=og.execution_authorized;test("guard_only_disclosed_fields",eq(g,og));
 let c=j("Config"),oc=o("Config");test("config_freeze",c.status==="ROOT_FROZEN_COPIED_PROVIDER_SINGLETON"&&c.execution_authorized===true&&eq(c.adapter_pin,F.Adapter.pin)&&eq(c.fresh_authority.pin,F.Guard.pin));c.status=oc.status;c.execution_authorized=oc.execution_authorized;c.fresh_authority.pin=oc.fresh_authority.pin;test("config_only_disclosed_fields",eq(c,oc));
 let m=j("InputMap"),om=o("InputMap");test("map_count_unique",m.files.length===111&&new Set(m.files.map(r=>r.path)).size===111);
 test("map_status",m.status==="ROOT_FROZEN_HIGH_BLOCK_COMPLETE111_INPUT_MAP");
 for(let i=0;i<m.files.length;i++){let r=m.files[i],q=om.files[i],expected=q.pin;if(q.pin.git_blob===old.Config.pin.git_blob)expected=F.Config.pin;if(q.pin.git_blob===old.Guard.pin.git_blob)expected=F.Guard.pin;test("map_exact_row:"+i,eq(r,{...q,pin:expected}));}
 m.files=om.files;m.status=om.status;test("map_no_other_changes",eq(m,om));
 let p=j("HostedPlan"),op=o("HostedPlan");test("plan_frozen_selection",p.status==="ROOT_FROZEN_HOSTED45BBB6_COPIED_PROVIDER"&&p.execution.authorized===true&&p.fresh.status==="ROOT_SELECTED_HIGH_BLOCK_COPIED_PROVIDER");
 for(const[k,v]of Object.entries({adapter:F.Adapter,config:F.Config,guard:F.Guard,input_map:F.InputMap,finalizer:F.Finalizer}))test("plan_final_binding:"+k,eq(p.fresh[k],v.pin));
 test("plan_complete_map",eq(p.fresh.files,j("InputMap").files));
 p.status=op.status;p.execution.authorized=op.execution.authorized;p.fresh.status=op.fresh.status;for(const k of ["config","guard","input_map","files"])p.fresh[k]=op.fresh[k];test("plan_only_disclosed_fields",eq(p,op));
 const ct=F.Controller.body,oldct=old.Controller.body,oldPin="PLAN_PIN="+JSON.stringify(old.HostedPlan.pin),newPin="PLAN_PIN="+JSON.stringify(F.HostedPlan.pin);
 test("controller_single_pin",ct.split(newPin).length===2&&ct.replace(newPin,oldPin)===oldct);
 const w=F.Workflow.body,oldw=old.Workflow.body,cp="CONTROLLER_PIN="+JSON.stringify(F.Controller.pin),ocp="CONTROLLER_PIN="+JSON.stringify(old.Controller.pin);
 test("workflow_single_pin",w.split(cp).length===2&&w.replace(cp,ocp)===oldw);
 const stage=j("StageContract");test("stage118_unique",stage.stage_files.length===118&&new Set(stage.stage_files.map(x=>x.path)).size===118);
 const replace={};for(const k of ["Guard","Config","HostedPlan","Controller","Workflow"])replace[old[k].pin.git_blob]=F[k].pin;
 for(let i=0;i<stage.stage_files.length;i++){const q=o("StageContract").stage_files[i];test("stage_exact_path:"+i,eq(stage.stage_files[i],{...q,pin:replace[q.pin.git_blob]||q.pin}));}
 const A=F.Adapter.body,D=old.DonorAdapter.body,sec=(s,a,b)=>s.slice(s.indexOf(a),s.indexOf(b,s.indexOf(a)+a.length));
 test("original_LocalRun_literal",sec(A,"class LocalRun:","\ndef run(")===sec(D,"class LocalRun:","\ndef run("));
 test("new_provider_function_exact",A.includes(old.ProviderFunction.body));
 const C=j("Config"),P=j("CurrentPlan"),G=j("Guard"),HP=j("HostedPlan"),LP=C.local_verified_provider;
 test("one_target",HP.execution.targets.length===1&&HP.execution.targets[0]==="45bbb6"&&HP.source_git_blob==="45bbb686f3042dd478cb3ef29b0efcb5d5bd2b0e");
 test("no_auto_retry",HP.execution.automatic_retry===false&&HP.execution.automatic_target_iteration===false&&C.automatic_target_iteration===false&&G.automatic_reentry_allowed===false);
 test("three_original_one_local",Object.keys(P.providers).length===4&&Object.keys(P.pending_providers||{}).length===0&&LP.source.git_blob==="6f47e9ca23a8d82a120f1a34b7ededd04edccbae");
 test("local_report_custody",LP.files.report.pin.git_blob==="81ec6e4eacf2d9f0e3e3cdb45cb1253b0a18dd5e"&&LP.object.git_blob==="d2b905c3d4b2f981a4d7045e2998d37e15f4390d"&&LP.object.bytes===1070064);
 test("actual_clock_join",C.additional_actual_entries.some(r=>r.source==="9187de358d85e89f094769be886f58a236f07169"&&r.run_id===52994080384&&r.job_id===164083689386));
 test("bounded_consumption",G.post_basis_entries.length===6&&G.consumed_count===861&&G.reserved_source_ids.length===44);
 test("target_absent_consumption",!G.consumed_source_ids.includes(HP.source_git_blob));
 test("original_resource_limits",eq(HP.execution.limits,o("DonorHostedPlan").execution.limits)&&HP.execution.runner_budget_seconds===750&&HP.execution.finalization_reserve_seconds===30&&HP.execution.envelope_run_timeout_seconds===900);
 test("four_gates_events",eq(HP.execution.stages,["compile","default_replay","imported_axiom_audit","full_literal_audit"])&&eq(HP.execution.query_events,[1,0,2,1]));
 test("source_peer_exact",j("PeerBinding").original_packet.git_blob==="e2b09b8a2e9bad3059567db6c4d4862ce443c3ec");
 test("native_tests_pending_mandatory",HP.preflight.original_test_count===14&&HP.preflight.test_count===8&&HP.preflight.required_before_artifact_acquisition===true);
 test("original_archive_pin",HP.original_artifact.id===o("DonorHostedPlan").original_artifact.id&&eq(HP.original_artifact,o("DonorHostedPlan").original_artifact));
 test("original_checker_runtime_literal",C.checker_root===o("DonorConfig").checker_root&&eq(C.toolchain,o("DonorConfig").toolchain));
 test("read_only_workflow_permissions",w.includes("contents: read")&&w.includes("actions: read")&&!w.includes("contents: write"));
 test("exclusive_consumption_before_stage",A.indexOf("obj.consumption_path,obj.consumption_pin=consume_once")<A.indexOf("return obj.execute",A.indexOf("def run("))||A.includes("consume_once(CONSUMPTION,T,entry)"));
 return {schema:"p196.high45bbb.root-distinct-frozen-control-checks.v1",status:checks.every(x=>x.pass)?"PASS_SOURCE_TEXT_METADATA":"FAIL",passed:checks.filter(x=>x.pass).length,failed:checks.filter(x=>!x.pass).length,checks,native_calls:0,python_tests:"NOT_RUN_MANDATORY_HOSTED"};
}
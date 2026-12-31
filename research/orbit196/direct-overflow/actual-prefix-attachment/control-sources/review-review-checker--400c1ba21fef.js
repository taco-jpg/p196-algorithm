function(I,F,H,E){
 const checks=[],test=(name,pass)=>checks.push({name,pass:!!pass});
 const norm=x=>Array.isArray(x)?x.map(norm):x&&typeof x==="object"?Object.fromEntries(Object.keys(x).sort().map(k=>[k,norm(x[k])])):x;
 const eq=(a,b)=>JSON.stringify(norm(a))===JSON.stringify(norm(b)),clone=x=>JSON.parse(JSON.stringify(x));
 const old=I.files,j=k=>JSON.parse(F[k].body),o=k=>JSON.parse(old[k].body);
 for(const[k,v]of Object.entries(F))test("complete_frozen_pin:"+k,eq(H.pin(v.body),v.pin));
 for(const k of ["Adapter","Preflight","Finalizer","CurrentPlan","PeerBinding","TargetSpec"])test("unchanged_body:"+k,F[k].body===old[k].body);
 let g=j("Guard"),og=o("Guard");test("guard_freeze",g.status==="ROOT_FROZEN_ONE_NATIVE_ENTRY"&&g.execution_authorized===true);g.status=og.status;g.execution_authorized=og.execution_authorized;test("guard_only_disclosed_fields",eq(g,og));
 let c=j("Config"),oc=o("Config");test("config_freeze",c.status==="ROOT_FROZEN_COPIED_PROVIDER_SINGLETON"&&c.execution_authorized===true&&eq(c.adapter_pin,F.Adapter.pin)&&eq(c.fresh_authority.pin,F.Guard.pin));c.status=oc.status;c.execution_authorized=oc.execution_authorized;c.fresh_authority.pin=oc.fresh_authority.pin;test("config_only_disclosed_fields",eq(c,oc));
 let m=j("InputMap"),om=o("InputMap");test("map_count_unique",m.files.length===131&&new Set(m.files.map(r=>r.path)).size===131);
 test("map_status",m.status==="ROOT_FROZEN_ACTUAL_HIGH_BLOCK_COMPLETE131_INPUT_MAP");
 for(let i=0;i<m.files.length;i++){let r=m.files[i],q=om.files[i],expected=q.pin;if(q.pin.git_blob===old.Config.pin.git_blob)expected=F.Config.pin;if(q.pin.git_blob===old.Guard.pin.git_blob)expected=F.Guard.pin;test("map_exact_row:"+i,eq(r,{...q,pin:expected}));}
 m.files=om.files;m.status=om.status;test("map_no_other_changes",eq(m,om));
 let p=j("HostedPlan"),op=o("HostedPlan");test("plan_frozen_selection",p.status==="ROOT_FROZEN_HOSTED1902D4_COPIED_PROVIDER"&&p.execution.authorized===true&&p.fresh.status==="ROOT_SELECTED_ACTUAL_HIGH_BLOCK_COPIED_PROVIDER");
 for(const[k,v]of Object.entries({adapter:F.Adapter,config:F.Config,guard:F.Guard,input_map:F.InputMap,finalizer:F.Finalizer}))test("plan_final_binding:"+k,eq(p.fresh[k],v.pin));
 test("plan_complete_map",eq(p.fresh.files,j("InputMap").files));
 p.status=op.status;p.execution.authorized=op.execution.authorized;p.fresh.status=op.fresh.status;for(const k of ["config","guard","input_map","files"])p.fresh[k]=op.fresh[k];test("plan_only_disclosed_fields",eq(p,op));
 const ct=F.Controller.body,oldct=old.Controller.body,oldPin="PLAN_PIN="+JSON.stringify(old.HostedPlan.pin),newPin="PLAN_PIN="+JSON.stringify(F.HostedPlan.pin);
 test("controller_single_pin",ct.split(newPin).length===2&&ct.replace(newPin,oldPin)===oldct);
 const w=F.Workflow.body,oldw=old.Workflow.body,cp="CONTROLLER_PIN="+JSON.stringify(F.Controller.pin),ocp="CONTROLLER_PIN="+JSON.stringify(old.Controller.pin);
 test("workflow_single_pin",w.split(cp).length===2&&w.replace(cp,ocp)===oldw);
 const stage=j("StageContract");test("stage138_unique",stage.stage_files.length===138&&new Set(stage.stage_files.map(x=>x.path)).size===138);
 const replace={};for(const k of ["Guard","Config","HostedPlan","Controller","Workflow"])replace[old[k].pin.git_blob]=F[k].pin;
 for(let i=0;i<stage.stage_files.length;i++){const q=o("StageContract").stage_files[i];test("stage_exact_path:"+i,eq(stage.stage_files[i],{...q,pin:replace[q.pin.git_blob]||q.pin}));}

 function blocks(s){const a=[...s.matchAll(/^(?:def|class) ([A-Za-z_]\w*)[^\n]*/gm)];return Object.fromEntries(a.map((m,i)=>[m[1],s.slice(m.index,i+1<a.length?a[i+1].index:s.length)]));}
 function delta(label,before,after,edits){let cur=before;const hist=[];
 for(let i=0;i<edits.length;i++){const e=edits[i],pos=[];let at=0;while((at=cur.indexOf(e.from,at))!==-1){pos.push(at);at+=e.from.length;}test(label+":count:"+i,pos.length===e.count);hist.push({e,pos});for(let k=pos.length-1;k>=0;k--)cur=cur.slice(0,pos[k])+e.to+cur.slice(pos[k]+e.from.length);}
 test(label+":forward_whole",cur===after);
 for(let i=hist.length-1;i>=0;i--){const {e,pos}=hist[i];for(let k=pos.length-1;k>=0;k--){const at=pos[k]+k*(e.to.length-e.from.length);test(label+":inverse_fragment:"+i+":"+k,cur.slice(at,at+e.to.length)===e.to);cur=cur.slice(0,at)+e.from+cur.slice(at+e.to.length);}}
 test(label+":inverse_whole",cur===before);
 }
 const B=E.base,Q=E.join;
 for(const k of ["Adapter","ProviderFunction","Finalizer","Controller","Workflow","Preflight"])delta("base:"+k,B.files["Donor"+k].body,B.files[k].body,B.deltas[k].edits);
 for(const k of ["Adapter","Controller","Workflow","Preflight"])delta("trace_join:"+k,Q.before[k].body,Q.after[k].body,Q.edits[k]);
 test("base417_replayed",E.base_replay.passed===417&&E.base_replay.failed===0);test("join153_replayed",E.join_replay.passed===153&&E.join_replay.failed===0);
 const A=blocks(F.Adapter.body),D=blocks(B.files.DonorAdapter.body);
 for(const name of ["LocalError","need","pin","exact","safe","unique","read","encoded","new","selection","unconsumed","consume_once","consumed_receipt_source","LocalRun","main"])test("literal_operation:"+name,A[name]===D[name]);
 test("generalized_validator_literal",A.verified_local_provider_inputs===F.ProviderFunction.body);
 const C=j("Config"),P=j("CurrentPlan"),G=j("Guard"),HP=j("HostedPlan"),original=JSON.parse(B.files.HistoricalPlan.body),ready=JSON.parse(B.files.OriginalReady.body),basis=C.provider_basis.providers;
 test("exact83original85total",Object.keys(original.providers).length===83&&Object.keys(P.providers).length===85&&Object.keys(P.pending_providers||{}).length===0);
 const pin3=x=>({bytes:x.bytes,sha256:x.sha256,git_blob:x.git_blob}),readyRows=new Map(ready.restored_accepted_objects.map(r=>[r.module,r]));
 for(const [m,r]of Object.entries(original.providers)){const actual=readyRows.get(m);test("83_literal:"+m,eq(P.providers[m],r));test("83_basis_projection:"+m,eq(basis[m],{source:pin3(r.source),object:pin3(r.object)}));test("83_actual_original_READY:"+m,!!actual&&actual.source_git_blob===r.source.git_blob&&actual.source_identity.sha256===r.source.sha256&&actual.source_identity.bytes===r.source.bytes&&actual.object_git_blob===r.object.git_blob&&actual.sha256===r.object.sha256&&actual.bytes===r.object.bytes&&!actual.provider_compilation_or_replay);}
 const LP=C.local_verified_providers,mods=["P196.Direct196Overflow.BSavedSevenPathEighthObstructions","P196.Direct196Overflow.BHighCarryShortBlock"];
 test("exact_fixed_two_locals",eq(Object.keys(LP).sort(),[...mods].sort())&&eq(LP,HP.local_verified_providers));
 for(let i=0;i<mods.length;i++){const m=mods[i],d=LP[m],r=JSON.parse(E.local_reports[i]),manifest=JSON.parse(E.local_manifests[i]),rule=B.local_rules[m];
 test("local_custody:"+m,eq(d.files.report.pin,H.pin(E.local_reports[i]))&&eq(d.files.publication_manifest.pin,H.pin(E.local_manifests[i]))&&eq(d.object,manifest.selected.find(x=>x.role==="accepted_object").original));
 test("local_four_gate:"+m,r.status==="PASS_LOCAL_ALL_FOUR_GATES"&&r.modules.length===1&&r.modules[0].accepted===true&&r.modules[0].compiled_object.sha256===d.object.sha256&&r.modules[0].compiled_object.bytes===d.object.bytes);
 test("local_query_rule:"+m,eq([r.modules[0].source_query_count,r.modules[0].imported_axiom_query_count,r.modules[0].full_audit_query_count],rule.query_counts));
 test("local_dependency_scope:"+m,r[rule.report_context_key].effective_provider_count===rule.provider_count&&rule.provider_count===[3,4][i]&&rule.context_files===[9,11][i]);
 test("local_provider_no_replay:"+m,d.provider_execution_permitted===false&&r.accepted_provider_replays_started===0&&r.accepted_provider_stage_reruns_started===0);
 test("local_basis_pair:"+m,eq(basis[m],{source:pin3(d.source),object:pin3(d.object)}));
 }
 test("85pairs173files",Object.keys(basis).length===85&&HP.fresh.effective_provider_count===85&&HP.fresh.fresh_context_files===173);
 test("exact_old_source_audits",H.pin(B.files.Source.body).git_blob==="1902d4f0bf4a1e76369bb1eb001fddd6351ae3bb"&&eq(P.targets[0].source,H.pin(B.files.Source.body)));
 test("source_peer_retained",j("PeerBinding").original_packet.git_blob==="a45261ca35e24242dc582e8017dfed5e2853d7e2"&&j("PeerBinding").source_or_type_change===false);
 test("one_target",eq(HP.execution.targets,["1902d4"])&&HP.source_git_blob==="1902d4f0bf4a1e76369bb1eb001fddd6351ae3bb");
 test("known863_44",G.consumed_count===863&&G.reserved_source_ids.length===44&&G.post_basis_entries.length===8&&C.additional_actual_entries.length===5);
 test("Trace_original_receipts",eq(G.post_basis_entries[7].pin,H.pin(E.trace_consumption))&&eq(C.additional_actual_entries[4].consumption.pin,H.pin(E.trace_consumption))&&eq(C.additional_actual_entries[4].completion.pin,H.pin(E.trace_completion)));
 test("Trace_not_a_provider",!Object.hasOwn(P.providers,"P196.Direct196Overflow.EighthBoundaryTrace"));
 test("target_not_consumed",!G.consumed_source_ids.includes(HP.source_git_blob));
 test("no_auto_retry",HP.execution.automatic_retry===false&&HP.execution.automatic_target_iteration===false&&C.automatic_target_iteration===false&&G.automatic_reentry_allowed===false);
 test("original_resource_limits",eq(HP.execution.limits,JSON.parse(B.files.DonorHostedPlan.body).execution.limits)&&HP.execution.runner_budget_seconds===750&&HP.execution.finalization_reserve_seconds===30&&HP.execution.envelope_run_timeout_seconds===900);
 test("four_gates_events",eq(HP.execution.stages,["compile","default_replay","imported_axiom_audit","full_literal_audit"])&&eq(HP.execution.query_events,[2,0,4,2]));
 test("14plus8_tests_mandatory",HP.preflight.original_test_count===14&&HP.preflight.test_count===8&&HP.preflight.required_before_artifact_acquisition===true);
 test("original_archive_exact",eq(HP.original_artifact,JSON.parse(B.files.DonorHostedPlan.body).original_artifact));
 test("original_checker_runtime",C.checker_root===JSON.parse(B.files.DonorConfig.body).checker_root&&eq(C.toolchain,JSON.parse(B.files.DonorConfig.body).toolchain));
 test("read_only_workflow",F.Workflow.body.includes("contents: read")&&F.Workflow.body.includes("actions: read")&&!F.Workflow.body.includes("contents: write"));
 return {schema:"p196.actual1902.root-distinct-frozen-control-checks.v1",status:checks.every(x=>x.pass)?"PASS_SOURCE_TEXT_METADATA":"FAIL",passed:checks.filter(x=>x.pass).length,failed:checks.filter(x=>!x.pass).length,checks,native_calls:0,python_tests:"NOT_RUN_MANDATORY_HOSTED"};
}

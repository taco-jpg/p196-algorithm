function(I,H){
 const checks=[],test=(name,pass)=>checks.push({name,pass:!!pass}),norm=x=>Array.isArray(x)?x.map(norm):x&&typeof x==="object"?Object.fromEntries(Object.keys(x).sort().map(k=>[k,norm(x[k])])):x,eq=(a,b)=>JSON.stringify(norm(a))===JSON.stringify(norm(b));
 const F=I.files,j=k=>JSON.parse(F[k].body),P=j("Plan"),D=j("Delta"),C=j("Config"),T=j("Target_target"),A=F.Controller.body;
 for(const[k,v]of Object.entries(F))test("whole_input:"+k,eq(H.pin(v.body),v.pin));
 for(const[k,v]of Object.entries(I.original_diagnostics))test("whole_diagnostic:"+k,eq(H.pin(v.body),v.pin));
 let source=F.DonorController.body;
 for(const e of D.controller.edits){test("forward_offsets:"+e.label,e.from_offsets.every(p=>source.slice(p,p+e.from.length)===e.from));for(const p of [...e.from_offsets].reverse())source=source.slice(0,p)+e.to+source.slice(p+e.from.length);}
 test("complete_forward",source===A&&eq(H.pin(source),D.controller.to));
 for(const e of [...D.controller.edits].reverse()){test("inverse_offsets:"+e.label,e.to_offsets.every(p=>source.slice(p,p+e.to.length)===e.to));for(const p of [...e.to_offsets].reverse())source=source.slice(0,p)+e.from+source.slice(p+e.to.length);}
 test("complete_inverse",source===F.DonorController.body&&eq(H.pin(source),D.controller.from));
 let w=F.DonorWorkflow.body;for(const[a,b]of D.workflow.substitutions)w=w.split(a).join(b);test("workflow_exact",w===F.Workflow.body);
 const blocks=s=>{const ms=[...s.matchAll(/^def (\w+)\(/gm)];return Object.fromEntries(ms.map((m,i)=>[m[1],s.slice(m.index,i+1<ms.length?ms[i+1].index:s.indexOf("\nif __name__",m.index))]));};
 const B=blocks(A),O=blocks(F.DonorController.body);
 for(const n of ["need","serial","pin","request","api","file_at","read_blob","download","save_local","member_pin","exact_pin","unique_suffix","bind_original","verified_original","publish_one","interrupted"])test("literal_original_function:"+n,B[n]===O[n]);
 test("operational_archive_cap_only",B.validate_members===O.validate_members.replace("0<len(items)<=256","0<len(items)<=384")&&B.validate_members.includes("0<len(items)<=384"));
 const oldHelper=O.object_pin_from_original_report,expectedHelper=oldHelper.replaceAll("ActualPrefixFromTwo","BHighCarryShortBlock").replaceAll('"bytes":190392','"bytes":711704').replaceAll("39543ed9fc613f379c04521c8d00ac2a9742b76a","09f1976fafd1f3c7ad1b03e920964363f3693efc");test("exact_helper_substitution",B.object_pin_from_original_report===expectedHelper);
 test("no_old_selection_in_controller",!(/9187|ActualPrefixFromTwo|52994080384|164083689386|190392/.test(A)));
 test("original_full_report",P.original.expected_report.git_blob==="98d6ddfcaf4f4d6a0188a7cb7220e79746a17dc2"&&P.original.expected_report.bytes===130065&&P.original.expected_report.sha256==="a9887c17b4d929b129a5ea951bc38c694e59dc23b12e131d3a1490066b77b35a");
 test("fixed_object_anchor_unknown_sha",eq(P.original.expected_object,{bytes:711704,sha256:null,git_blob:"09f1976fafd1f3c7ad1b03e920964363f3693efc"}));
 test("original_tuple",P.original.run===52998579259&&P.original.job===164098760170&&P.original.head==="718a380d5eda663008b7d4b13bd90950d66a5103"&&P.original.artifact===18344195736&&P.original.archive_bytes===5332142&&P.original.archive_sha256==="6068a4e24760e724de883e4a1397977ffd4669ee392e84d2313a93c23546a5ac");
 const comp=j("Completion"),marker=j("Consumption");test("actual_acceptance",comp.accepted===true&&comp.actual_stages===4&&comp.started_stages===4&&comp.not_run_stages.length===0&&comp.provider_executions===0&&comp.source===P.original.target_source&&marker.source===comp.source);
 test("receipt_report_link",eq(comp.result,P.original.expected_report)&&eq(comp.source_consumption,F.Consumption.pin));
 test("ready_link",eq(marker.ready,P.original.expected_ready)&&eq(marker.copied_provider_ready,P.original.expected_ready));
 const known={report:P.original.expected_report,completion:F.Completion.pin,source_consumption:F.Consumption.pin,ready:P.original.expected_ready,accepted_object:P.original.expected_object,work_object:P.original.expected_object,config:F.Config.pin,adapter:F.Adapter.pin,guard:F.Guard.pin,source:F.Target_source.pin,audit:F.Target_audit.pin,imported_axiom:F.Target_imported_axiom.pin,plan:F.SourcePlan.pin,target:F.Target_target.pin};
 const direct={original_preflight_process:"pure_original_preflight/PROCESS_RESULT.json",copied_preflight_process:"pure_copied_provider_preflight/PROCESS_RESULT.json",original_preflight_stderr:"pure_original_preflight/STDERR.txt",copied_preflight_stderr:"pure_copied_provider_preflight/STDERR.txt",native_observation:"NATIVE_OBSERVATION.json",native_process:"native_entry/PROCESS_RESULT.json",preparation_observation:"PREPARATION_OBSERVATION.json",native_dispatch:"NATIVE_DISPATCH_ONCE.json"};
 for(const[k,path]of Object.entries(direct))known[k]=I.original_diagnostics[path].pin;
 for(const s of P.stages)known["stage_"+s.kind]=I.original_diagnostics["native_logs/"+s.label+".log"].pin;
 const all=[...P.selections,...P.auxiliary_verification];test("unique_roles_paths",all.length===26&&new Set(all.map(x=>x.role)).size===26&&new Set(all.map(x=>x.unique_component_suffix)).size===26);
 for(const x of all)test("exact_role_pin:"+x.role,eq(x.expected,known[x.role]));
 test("stages_and_events",eq(P.stages.map(x=>x.kind),["compile","default_replay","imported_axiom_audit","full_literal_audit"])&&eq(P.stages.map(x=>x.expected_queries),[1,0,2,1]));
 test("actual_native_context",Object.keys(C.provider_basis.providers).length===4&&Object.keys(j("SourcePlan").providers).length===4&&T.literal_declarations===1&&eq([T.source_queries.length,T.imported_axiom_queries.length,T.audit_queries.length],[1,2,1]));
 const oldP=j("DonorPlan");let newL={...P.limits};newL.archive_entries=oldP.limits.archive_entries;test("only_disclosed_archive_bound",eq(newL,oldP.limits)&&oldP.limits.archive_entries===256&&P.limits.archive_entries===384);
 test("actual_donor_248",j("DonorManifest").original_inventory.length===248&&P.archive_entry_bound_change.donor_actual_members===248);
 test("write_policy_unchanged",eq(P.write_policy,oldP.write_policy)&&P.write_policy.maximum_post_attempts_including_manifest===15);
 test("IO_policy_unchanged",eq(P.io_policy,oldP.io_policy)&&P.io_policy.other_git_writes===0);
 test("activation_disabled",j("ActivationTemplate").status==="DISABLED_NOT_ACTIVATED"&&j("ActivationTemplate").independent_peer===null&&j("ActivationTemplate").expected_parent===null);
 test("activation_pins",eq(j("ActivationTemplate").script,F.Controller.pin)&&eq(j("ActivationTemplate").plan,F.Plan.pin)&&eq(j("ActivationTemplate").workflow,F.Workflow.pin));
 test("correct_guard_contract",B.guard.includes('"PASS_HOSTED45BBB6_BOUNDED_BLOB_PUBLICATION_REVIEW"')&&B.guard.includes('"ROOT_AUTHORIZED_FIXED_45BBB6_EVIDENCE_BLOB_WRITES"'));
 test("source_context_counts",B.choose_and_bind.includes('len(ready["restored_accepted_objects"])==4')&&B.choose_and_bind.includes('len(ready["context_files"])==11')&&B.choose_and_bind.includes('report["copied_provider_context"]["effective_provider_count"]==4'));
 return {schema:"p196.high45-publisher-author-checks.v1",status:checks.every(x=>x.pass)?"PASS_SOURCE_METADATA_ONLY":"FAIL",passed:checks.filter(x=>x.pass).length,failed:checks.filter(x=>!x.pass).length,checks,python_executions:0,native_calls:0,artifact_calls:0,additional_joblog_calls:0};
}
function(I,H){
 const c=[];const norm=x=>Array.isArray(x)?x.map(norm):x&&typeof x==="object"?Object.fromEntries(Object.keys(x).sort().map(k=>[k,norm(x[k])])):x;const eq=(a,b)=>JSON.stringify(norm(a))===JSON.stringify(norm(b));const t=(name,pass)=>c.push({name,pass:!!pass});
 const f=k=>I.files[k],j=k=>JSON.parse(f(k).body),b=k=>f(k).body,P=j("Plan"),DP=j("DonorPlan"),O=j("Outcome"),C=j("Config"),S=j("SourcePlan"),T=j("Target_target"),M=j("DiagnosticMap"),A=b("Controller");
 const def=(s,name)=>{const start=s.indexOf("def "+name+"(");if(start<0)throw Error(name);const m=/\n(?:def|class) |^if __name__/gm;m.lastIndex=start+4;const n=m.exec(s);return s.slice(start,n?n.index:s.length).trimEnd();};
 for(const[k,v]of Object.entries(I.files))t("whole_text_pin:"+k,eq(H.pin(v.body),v.pin));
 for(const[k,v]of Object.entries(I.original_diagnostics))t("whole_original_diagnostic:"+k,eq(H.pin(v.body),v.pin));
 const delta=j("Delta");
 for(const[name,d]of Object.entries(delta.code)){
  let txt=name==="controller"?b("DonorController"):b("DonorWorkflow");const initial=txt;
  for(const e of d.edits){t("forward_position:"+name+":"+e.label,e.from_offsets.every(p=>txt.slice(p,p+e.from.length)===e.from));for(const p of [...e.from_offsets].reverse())txt=txt.slice(0,p)+e.to+txt.slice(p+e.from.length);}
  t("whole_forward:"+name,txt===(name==="controller"?b("Controller"):b("Workflow")));
  for(const e of [...d.edits].reverse()){t("inverse_position:"+name+":"+e.label,e.to_offsets.every(p=>txt.slice(p,p+e.to.length)===e.to));for(const p of [...e.to_offsets].reverse())txt=txt.slice(0,p)+e.from+txt.slice(p+e.to.length);}
  t("whole_inverse:"+name,txt===initial);
 }
 const d=delta.plan;t("plan_raw_forward",b("DonorPlan").slice(0,d.offset)+d.insert+b("DonorPlan").slice(d.offset+d.remove.length)===b("Plan"));t("plan_raw_inverse",b("Plan").slice(0,d.offset)+d.remove+b("Plan").slice(d.offset+d.insert.length)===b("DonorPlan"));
 for(const name of ["need","serial","pin","request","api","file_at","read_blob","download","save_local","member_pin","exact_pin","validate_members","unique_suffix","bind_original","publish_one","interrupted"])t("original_function_literal:"+name,def(A,name)===def(b("DonorController"),name));
 t("only_context_bridge_changed",def(A,"object_pin_from_original_report")===b("ObjectHelper").trimEnd());
 t("explicit_write_policy_literal",eq(P.write_policy,DP.write_policy)&&P.write_policy.maximum_post_attempts_including_manifest===15&&P.write_policy.automatic_retry===false);
 t("limits_and_io_literal",eq(P.limits,DP.limits)&&eq(P.io_policy,DP.io_policy)&&eq(P.permissions,{contents:"write",actions:"read"}));
 t("disabled_status",P.status==="DISABLED_PENDING_DISTINCT_REVIEW_AND_ROOT_ACTIVATION");
 t("exact_original_artifact",P.original_artifact.artifact===18341807080&&P.original_artifact.archive_bytes===2927453&&P.original_artifact.archive_sha256==="b50e68bcc89111486eaa4a9ab9942266d03fa9383d74976944a8b5830de24831"&&P.original_artifact.run===52994080384&&P.original_artifact.job===164083689386&&P.original_artifact.head===O.head);
 t("original_source_target",P.original.target_source===O.source&&P.original.target_module===O.module&&O.source==="9187de358d85e89f094769be886f58a236f07169");
 t("original_report_pinned",eq(P.original.expected_report,O.report)&&eq(P.original.expected_report,j("Completion").result));
 t("original_object_anchor",eq(P.original.expected_object,{bytes:190392,sha256:null,git_blob:"39543ed9fc613f379c04521c8d00ac2a9742b76a"}));
 t("unknown_sha_preserved",I.availability.original_object.sha256===null&&P.object_sha256_binding.status==="UNKNOWN_UNTIL_PINNED_COMPLETE_REPORT_READ");
 t("fullreport_required_before_derivation",b("ObjectHelper").indexOf('bind_original(report_raw,original["expected_report"]')<b("ObjectHelper").indexOf("report=json.loads(report_raw)"));
 t("exact_accepted_object_record",b("ObjectHelper").includes('row["component_accepted"] is True')&&b("ObjectHelper").includes('row["logical_git_blob"]==expected["git_blob"]')&&b("ObjectHelper").includes('row["bytes"]==expected["bytes"]')&&b("ObjectHelper").includes('re.fullmatch("[0-9a-f]{64}",row["sha256"])'));
 t("only_recorded_sha_returned",b("ObjectHelper").includes('return {"bytes":expected["bytes"],"sha256":row["sha256"],"git_blob":expected["git_blob"]}'));
 t("both_objects_bind_recovered_hash",A.includes('if role in ("accepted_object","work_object"):')&&A.includes('bind_original(raw,recovered_object_pin,role+" pinned complete-report object bytes")'));
 t("object_equality_still_required",A.includes('archived==work and raw("accepted_object")==raw("work_object")'));
 t("report_compiled_object_link_retained",A.includes('bind_original(raw("accepted_object"),modules[0]["compiled_object"],"compiled original object")'));
 t("all_verification_before_first_post",A.indexOf("verified_original(original_raw,plan)")<A.indexOf("PREWRITE_AUTHORIZED=True")&&A.indexOf("PREWRITE_AUTHORIZED=True")<A.indexOf("        publish_one(index)"));
 t("single_post_endpoint",A.includes('POST_URL="https://api.github.com/repos/taco-jpg/p196-algorithm/git/blobs"')&&(A.match(/method="POST"/g)||[]).length===1);
 t("unknown_outcome_no_retry",A.includes('"outcome_if_interrupted":"UNKNOWN_NO_RETRY"')&&A.includes('"UNKNOWN_OR_UNCONFIRMED_NO_RETRY"'));
 t("whole_remote_readback",A.includes("remote_raw=read_blob(expected)")&&A.includes('need(remote_raw==raw,"Whole Git-blob readback differs")'));
 t("artifact_and_payloads_preserved",A.includes('archive/HOSTED9187DE_VERIFIED_ORIGINAL.zip')&&A.includes('save_local("original/"+item.filename,raw)'));
 t("no_execution_imports",!/^import (?:subprocess|resource|importlib)/m.test(A)&&!A.includes("os.system(")&&!A.includes("exec("));
 t("only_original_archive_once",P.io_policy.original_artifact_download_requests===1&&P.io_policy.wrapper_artifact_download_requests===0&&P.io_policy.job_log_requests===0&&P.io_policy.compiler_calls===0&&P.io_policy.provider_calls===0&&P.io_policy.test_calls===0);
 t("fourteen_fixed_roles",P.selections.length===14&&new Set(P.selections.map(x=>x.role)).size===14&&P.auxiliary_verification.length===12);
 const all=[...P.selections,...P.auxiliary_verification];
 t("unique_fixed_suffixes",new Set(all.map(x=>x.unique_component_suffix)).size===all.length);
 for(const r of all)t("safe_fixed_suffix:"+r.role,!r.unique_component_suffix.startsWith("/")&&!r.unique_component_suffix.split("/").some(x=>["",".",".."].includes(x))&&!r.unique_component_suffix.includes("\\")&&!r.unique_component_suffix.includes(":"));
 const select=r=>P.selections.find(x=>x.role===r),aux=r=>P.auxiliary_verification.find(x=>x.role===r),diag=path=>M.complete.find(x=>x.path===path);
 for(const[role,key]of [["completion","Completion"],["source_consumption","Consumption"],["ready",null],["report",null]])if(key)t("selected_original_pin:"+role,eq(select(role).expected,f(key).pin));
 t("selected_ready_pin",eq(select("ready").expected,O.ready)&&eq(j("Consumption").clock_two_ready,O.ready));
 for(const[role,key]of [["config","Config"],["adapter","Adapter"],["guard","Guard"],["source","Target_source"],["audit","Target_audit"],["imported_axiom","Target_imported_axiom"],["plan","SourcePlan"],["target","Target_target"],["native_dispatch","NativeDispatch"],["preparation_observation","PreparationObservation"],["clock_preflight_stderr","PreflightStderr"]])t("auxiliary_original_pin:"+role,eq(aux(role).expected,f(key).pin));
 const rolePaths={original_preflight_process:"pure_original_preflight/PROCESS_RESULT.json",clock_preflight_process:"pure_clock_two_preflight/PROCESS_RESULT.json",native_observation:"NATIVE_OBSERVATION.json",native_process:"native_entry/PROCESS_RESULT.json"};
 for(const[role,path]of Object.entries(rolePaths))t("selected_complete_diagnostic:"+role,eq(select(role).expected,diag(path).pin));
 t("context_clock_keys",A.includes('marker["clock_two_ready"]')&&A.includes('report["clock_two_context"]["ready"]')&&!A.includes('report["three_provider_context"]'));
 t("original_context_counts",A.includes('ready["provider_count"]==26')&&A.includes('len(ready["context_files"])==55')&&A.includes('len(ready["runtime_records"])==1497'));
 t("original_ready_schema",A.includes('ready["schema"]=="p196.root972.clock-two-preparation.v1"')&&A.includes('ready["status"]=="PASS_COPY_ONLY_CLOCK_TWO_PREPARATION_UNENTERED"'));
 t("original_query_counts",eq(T.source_queries.length,2)&&T.imported_axiom_queries.length===4&&T.audit_queries.length===2&&T.literal_declarations===2&&eq(P.stages.map(s=>s.expected_queries),[2,0,4,2]));
 t("all_original_stages",P.stages.length===4&&eq(P.stages.map(s=>s.kind),T.required_leaf_stage_order));
 for(let i=0;i<P.stages.length;i++){
  const s=P.stages[i],r=O.stage_logs[i];t("original_log_pin:"+s.kind,eq(s.expected_log,r.pin)&&eq(select("stage_"+s.kind).expected,r.pin)&&s.log_path===r.path.replace(/^native_logs\//,"logs/"));
 }
 t("original26_context_pairs",Object.keys(S.providers).length===26&&eq(Object.keys(S.providers).sort(),Object.keys(C.provider_basis.providers).sort()));
 for(const[m,row]of Object.entries(S.providers))for(const kind of ["source","object"]){const p=C.provider_basis.providers[m][kind];t("original_provider_metadata:"+m+":"+kind,p.bytes===row[kind].bytes&&p.sha256===row[kind].sha256&&p.git_blob===row[kind].git_blob);}
 t("original_completion_four_pass",j("Completion").accepted===true&&j("Completion").actual_stages===4&&j("Completion").started_stages===4&&j("Completion").provider_executions===0&&eq(j("Completion").source_consumption,f("Consumption").pin));
 t("source_and_controls_link",j("Consumption").source===O.source&&eq(j("Consumption").adapter,f("Adapter").pin)&&eq(j("Consumption").config,f("Config").pin)&&eq(j("Consumption").fresh_authority,f("Guard").pin));
 t("original_dispatch_link",eq(j("NativeDispatch").actual_preparation_ready,O.ready)&&eq(j("NativeDispatch").config,f("Config").pin)&&eq(j("NativeDispatch").adapter,f("Adapter").pin)&&j("NativeDispatch").source===O.source);
 t("original_preparation_link",j("PreparationObservation").provider_count===26&&j("PreparationObservation").context_files===55&&j("PreparationObservation").preparation_native_actions===0&&eq(j("PreparationObservation").ready,O.ready));
 t("original_eight_test_record_only",/Ran 8 tests in /.test(b("PreflightStderr"))&&b("PreflightStderr").trimEnd().endsWith("OK")&&P.io_policy.test_calls===0);
 const ACT=j("ActivationTemplate");
 t("disabled_activation",ACT.status==="DISABLED_NOT_ACTIVATED"&&ACT.independent_peer===null&&ACT.expected_parent===null);
 t("activation_tuple",eq(ACT.script,f("Controller").pin)&&eq(ACT.workflow,f("Workflow").pin)&&eq(ACT.plan,f("Plan").pin)&&eq(ACT.original_artifact,P.original_artifact)&&eq(ACT.write_policy,P.write_policy));
 t("independent_write_review_gate",A.includes('peer["status"]=="PASS_HOSTED9187DE_BOUNDED_BLOB_PUBLICATION_REVIEW"')&&A.includes('peer["write_policy"]==WRITE_POLICY'));
 t("exact_sole_activation",A.includes('len(diff["files"])==1')&&A.includes('diff["files"][0]["status"]=="added"')&&A.includes('[p["sha"] for p in head["parents"]]==[parent]')&&A.includes('event["before"]==parent'));
 t("one_workflow_attempt",A.includes('os.environ.get("GITHUB_RUN_ATTEMPT")=="1"')&&A.includes('os.environ.get("GITHUB_RUN_NUMBER")=="1"'));
 t("fixed_workflow_bootstrap",b("Workflow").includes(f("Controller").pin.git_blob)&&b("Workflow").includes(f("Controller").pin.sha256)&&b("Workflow").includes("  contents: write\n  actions: read\n"));
 t("three_reviewed_stage_files",j("StageContract").stage_files.length===3&&j("StageContract").stage_files.every(r=>r.mode==="100644"));
 t("original_report_unavailable_not_fabricated",I.availability.full_original_report.raw_body_held===false&&I.availability.original_ready.raw_body_held===false&&I.availability.original_object.raw_body_held===false);
 return{schema:"p196.clock9187-publisher-author-check-result.v1",status:c.every(x=>x.pass)?"PASS_SOURCE_METADATA_ONLY":"FAIL_SOURCE_METADATA_CHECK",passed:c.filter(x=>x.pass).length,failed:c.filter(x=>!x.pass).length,checks:c,python_executions:0,artifact_acquisitions:0,native_provider_test_replays:0,post_attempts:0,ref_mutations:0};
}

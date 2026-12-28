function verifyComplementaryAuditOnlyPreparation(files,H){
 const out=[];const add=(name,pass)=>out.push({name,pass:!!pass});const eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b),fp=x=>H.fingerprint(x);
 const code=files["verify_literal_audit_only.py"],rd=JSON.parse(files["RUNNER_DELTA.json"]),id=JSON.parse(files["INPUT_BINDING_DELTA.json"]),text=files["INPUT_BINDINGS.json"],input=JSON.parse(text),auth=JSON.parse(files["PRELAUNCH_AUTHORITY.json"]),pub=JSON.parse(files["PRELAUNCH_PUBLICATION.json"]),history=JSON.parse(files["PRIOR_ATTEMPT_HISTORY.json"]),physical=JSON.parse(files["MATERIALIZATION_READBACK.json"]),restoration=JSON.parse(files["RESTORATION_READBACK.json"]),old=JSON.parse(files["reference/FAILED_LEAN_VERIFICATION.json"]),peer=JSON.parse(files["reference/ROOT_SOURCE_REVIEW.json"]);
 let recovered=code;
 for(const [n,x] of [...rd.operations].reverse().entries()){
  add("runner inverse occurrence "+n,recovered.split(x.after).length-1===x.count);
  recovered=recovered.split(x.after).join(x.before);
 }
 add("whole executed baseline runner inverse",recovered===files["reference/PRIOR_SUCCESSFUL_AUDIT_RUNNER.py"]&&eq(fp(recovered),{bytes:rd.baseline.bytes,sha256:rd.baseline.sha256,git_blob_sha1:rd.baseline.git_blob_sha1,mode:rd.baseline.mode}));
 add("whole current runner fingerprint",eq(fp(code),rd.current));
 add("only eighteen exact runner substitutions",rd.operations.length===18);
 let oldmap=text;const tail=id.operations[1];add("anchored exact input suffix",oldmap.endsWith(tail.after));oldmap=oldmap.slice(0,-tail.after.length)+tail.before;
 const src=id.operations[0];add("unique input source-map inverse",oldmap.split(src.after).length===2);oldmap=oldmap.replace(src.after,src.before);
 add("whole prior input byte identity",fp(oldmap).git_blob_sha1==="b6a5259295eff1eed2cf392d2ce6dc6056cbb086"&&fp(oldmap).sha256===id.baseline.sha256);
 add("current raw input byte identity",eq(fp(text),id.current));
 const baseline=JSON.parse(oldmap);
 add("all seventy imported object records exact",input.objects.length===70&&eq(input.objects,baseline.objects));
 add("all 1476 runtime and standard records exact",input.runtime_and_standard.length===1476&&eq(input.runtime_and_standard,baseline.runtime_and_standard));
 add("exact unchanged search path",eq(input.search_path,baseline.search_path));
 add("existing compiled module and explicit import",input.module==="NormalSixteenHighBoundaryComplementaryEntry"&&eq(input.explicit_imports,["NormalSixteenMatchedReturnHighBoundary"])&&eq(input.explicit_project_imports,input.explicit_imports));
 add("one component and one saved unaccepted object",eq(input.component_order,[input.module])&&input.reused_compiled_object.module===input.module);
 for(const [name,record] of Object.entries(input.sources)){
  add("complete current source body "+name,eq(fp(files["source/"+record.relative_path]),record.binding));
  add("source permission remains read-only "+name,record.permissions===292);
 }
 add("source exact compiled bytes",input.sources.source.binding.sha256==="2c87641a552a43334f43aecc0e41ade4ec5e75c3dc7c690fd97737dd699f5923"&&eq(input.sources.source.binding,old.sources.source.binding));
 add("new exact direct audit bytes",input.sources.audit.binding.sha256==="3006f5dd6aa8918fa98b7415a449922d1e5a09832a9bfd2a9ad53aba321822fa");
 add("saved complete native report exact",eq(fp(files["reference/FAILED_LEAN_VERIFICATION.json"]),input.saved_report_binding));
 add("closed old report failed only at literal stage",old.status==="FAILED"&&eq(old.stages.map(s=>s.returncode),[0,0,-9])&&eq(old.stages.map(s=>s.timed_out),[false,false,true]));
 add("same exact saved object at all three stages",old.stages.every(s=>eq(s.object,input.reused_compiled_object.binding)));
 add("exact saved object identity",input.reused_compiled_object.binding.bytes===1081720&&input.reused_compiled_object.binding.sha256==="f519af1b5877c61d3c931d38b13d1b1fc28f184f3054de607601695d21c801ed");
 add("all six saved log/resource files bound",input.saved_stage_evidence.length===6);
 for(const stage of old.stages){
  add("saved complete log "+stage.stage,eq(fp(files["reference/"+stage.log]),stage.log_binding));
  add("saved complete resource "+stage.stage,eq(fp(files["reference/"+stage.resource_file]),stage.resource_binding));
 }
 add("old empty replay and timeout logs retained",files["reference/02_official_replay.log"]===""&&files["reference/03_literal_audit.log"]==="");
 add("exact three audit namespace queries",physical.ast_query_names.length===3&&physical.ast_query_names.every(n=>code.includes(n)&&files["source/NormalSixteenHighBoundaryComplementaryEntryAudit.lean"].includes("#print axioms "+n.split(".").at(-1))));
 add("single literal stage in actual Python AST",physical.ast_single_literal_stage===true);
 add("authority disabled",auth.native_enabled===false&&auth.root_review_complete===false);
 add("precise current task tuple",auth.agent===468&&auth.fence===2&&auth.task.agentNumber===468&&auth.task.owner==="bowen"&&auth.task.fence===2&&auth.task.taskId==="p196-f86-normal-sixteen-complementary-entry-native");
 add("single-audit grant shape only",auth.new_processes_allowed===1&&auth.source_compile_processes_allowed===0&&auth.official_replay_processes_allowed===0);
 add("exact fixed limits",eq(auth.limits,{memory_bytes:8589934592,cpu_seconds:60,wall_seconds:60,stack_bytes:67108864,log_bytes:67108864,cpus:1,cpu:2}));
 add("CPU2 guard and measured single-CPU child",code.includes("assert 2 in os.sched_getaffinity(0)")&&code.includes("os.sched_setaffinity(0,{2})")&&code.includes("'affinity':[2]"));
 add("two native fence2 runtime assertions",code.includes("authority['fence']==2")&&code.includes("authority['task']['fence']==2"));
 add("closed saved report exact failure cost guard",code.includes("prior_report['prior_consumed_seconds']=='16.360649335'")&&code.includes("prior_report['current_charge_seconds']=='83.589852623'")&&code.includes("prior_report['all_component_seconds']=='99.950501958'"));
 add("full prior cost preserved without reset",history.prior_consumed_seconds==="99.950501958"&&history.cost_reset===false&&history.parent_high_boundary_seconds_separate==="155.096689046");
 add("saved report agrees on all cost strings",old.prior_consumed_seconds==="16.360649335"&&old.current_charge_seconds==="83.589852623"&&old.all_component_seconds===history.prior_consumed_seconds);
 add("physical whole checks complete",physical.all_70_inputs_and_1476_runtime_and_2_sources_verified&&physical.object_whole_body_verified&&physical.all_saved_stage_files_verified);
 add("physical map runner and object exact",eq(physical.input_bindings,fp(text))&&eq(physical.runner,fp(code))&&eq(physical.reused_object,input.reused_compiled_object.binding));
 add("Root restoration review pending",restoration.status==="PENDING_ROOT_PHYSICAL_RESTORATION"&&restoration.root_review_complete===false&&auth.restoration_readback===null);
 add("no operative prelaunch",pub.status==="DISABLED_PRELAUNCH_NOT_PUBLISHED"&&pub.commit===null);
 add("disabled publication binds exact runner map history authority",eq(pub.runner,fp(code))&&eq(pub.inputs,fp(text))&&eq(pub.authority,fp(files["PRELAUNCH_AUTHORITY.json"]))&&eq(pub.history,fp(files["PRIOR_ATTEMPT_HISTORY.json"])));
 add("genuine source-only peer bound",peer.status==="PASS_SOURCE_ONLY_AUDIT_REPAIR_REVIEW"&&eq(peer.source,input.sources.source.binding)&&eq(peer.new_audit,input.sources.audit.binding));
 add("all current native calls zero",physical.native_calls===0&&physical.source_compile_calls===0&&physical.official_replay_calls===0&&physical.literal_audit_calls===0);
 add("timeout cause unestablished and no admission",history.timeout_cause==="UNESTABLISHED"&&physical.current_object_unadmitted===true);
 return {schema:1,status:out.every(x=>x.pass)?"PASS_DISABLED_AUDIT_ONLY_CONTROLS":"FAIL",check_count:out.length,failed_count:out.filter(x=>!x.pass).length,checks:out,native_calls:0,source_compile_reruns:0,official_replay_reruns:0,old_suites_rerun:0};
}

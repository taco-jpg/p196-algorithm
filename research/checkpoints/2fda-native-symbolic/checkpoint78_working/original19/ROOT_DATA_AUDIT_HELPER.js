function auditC19Original(){
 const checks=[],complete=[],failed=[],blocked=[],groups=[];
 const eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b),pin=eval("("+load("rootTextPinsFastHelper")+")");
 function ck(label,pass){checks.push({label,passed:!!pass});if(!pass){store("c19OriginalRootAuditPartial",{checks});throw new Error(label);}}
 const registry=load("acceptedCap348Registry"),frozen=JSON.parse(load("c19OriginalTexts_corridor")["context/runtime-controls/ACCEPTED_PAIR_REGISTRY.json"]),cut=load("c19FrozenSourceCut"),cutMap=Object.fromEntries(Object.values(cut.sources).map(x=>[x.module,x]));
 ck("current348_preserves_frozen345",registry.count===348&&frozen.count===345&&eq(registry.pairs.slice(0,345),frozen.pairs));
 ck("frozen16_47_scope",Object.keys(cutMap).length===16&&cut.source_count===16&&cut.printed_endpoint_count===47);
 const run=load("c19FinalRun"),jobs=load("c19FinalJobs").jobs,chain=["c19ReportCommitFinal","c19ReportCommitMiddle","c19ReportCommitFirst","c19SourceCommitFresh"].map(k=>load(k));
 ck("canonical_original_terminal",run.id===51841491355&&run.run_attempt===1&&run.status==="completed"&&run.conclusion==="failure"&&run.head_sha==="b85958b4fcd04e863604a9afed23a9525d2e00bb"&&run.event==="push"&&run.workflow_id===468411286);
 ck("canonical_three_jobs",jobs.length===3&&jobs.every(j=>j.status==="completed")&&jobs.find(j=>j.name==="verify (corridor)")?.conclusion==="success"&&jobs.filter(j=>j.conclusion==="failure").length===2);
 ck("report_chain",chain.slice(0,3).every((x,i)=>x.parents.length===1&&x.parents[0].sha===chain[i+1].sha));
 ck("report_ancestor_siblings",load("c19OriginalReportPathChecks").length===15&&load("c19OriginalReportPathChecks").every(x=>x.siblings_unchanged));
 ck("original_report_absent_at_source",!load("c19ReportPath_source_3"));
 for(const[a,b]of[["first","middle"],["middle","final"]]){const before=load("c19ReportPath_"+a+"_4").tree,after=load("c19ReportPath_"+b+"_4").tree;ck("append_only_"+a+"_"+b,before.every(x=>after.some(y=>eq(x,y)))&&after.length===before.length+1);}
 const acceptedSet=new Set(registry.pairs.map(x=>x.module));
 for(const g of["corridor","structural","five_five"]){
  const txt=load("c19OriginalTexts_"+g),rec=load("c19OriginalReceipt_"+g),master=load("c19OriginalMaster_"+g),raw=load("c19OriginalBoundRecords_"+g),tree=load("c19OriginalGroupTree_"+g),p=JSON.parse(txt["context/runtime-plan.json"]),driver=JSON.parse(txt["context/driver-result.json"]),ppin=pin(txt["context/runtime-plan.json"]),map=Object.fromEntries(raw.map(x=>[x.path,x]));
  const runtimeBase="/home/runner/work/_temp/p196-hosted-registry-continuation19/";
  ck(g+"_raw_git_bound",load("c19OriginalAllRawBound_"+g)===true&&raw.length===(g==="structural"?7:18));
  ck(g+"_final_group_tree",load("c19ReportPath_final_4").tree.find(x=>x.path===g)?.sha===tree.sha&&!tree.truncated);
  ck(g+"_frozen_registry",pin(txt["context/runtime-controls/ACCEPTED_PAIR_REGISTRY.json"]).sha256==="76dc73a63b8f4c3cd4924648f7307c62ebc4048899a59b5db26f95df314eaea9"&&eq(JSON.parse(txt["context/runtime-controls/ACCEPTED_PAIR_REGISTRY.json"]),frozen));
  ck(g+"_runtime_plan",p.group===g&&master.source_plan_sha256===ppin.sha256&&rec.expected_plan_sha256===ppin.sha256&&driver.source_plan_sha256===ppin.sha256&&p.source_cut.sha256===load("c19FrozenSourceCutPins").sha256);
  ck(g+"_target_order",eq(p.target_order,cut.target_orders[g])&&eq(master.target_order,p.target_order)&&Object.keys(p.targets).length===p.target_order.length);
  ck(g+"_frozen_input_count",Object.keys(p.modules).length===345&&master.accepted_input_count===345&&rec.accepted_input_count_expected===345&&Object.keys(rec.data_validation.input_pairs).length===345);
  const controls={...p.control_hashes,...p.provenance_hashes};
  ck(g+"_all683_control_hashes",Object.keys(controls).length===683&&Object.keys(rec.data_validation.control_files).length===683&&Object.entries(controls).every(([path,sha])=>rec.data_validation.control_files[path]?.sha256===sha&&rec.data_validation.control_files[path]?.mode===292));
  let inputBytes=0;
  for(const pair of frozen.pairs){
   const meta=p.modules[pair.module],actual=rec.data_validation.input_pairs[pair.module];
   const valid=meta&&actual&&["source","object"].every(kind=>{const z=actual[kind],want=pair[kind+"_sha256"];inputBytes+=meta[kind+"_bytes"];return meta[kind+"_sha256"]===want&&z.expected_sha256===want&&z.original.sha256===want&&z.payload.sha256===want&&z.original.bytes===meta[kind+"_bytes"]&&z.payload.bytes===meta[kind+"_bytes"]&&z.original.mode===292&&z.payload.mode===292&&(z.original.inode!==z.payload.inode||z.original.device!==z.payload.device)&&z.input_path.endsWith("/accepted_inputs/"+meta[kind])&&z.payload_path.endsWith("/payload/"+meta[kind]);});
   ck(g+"_input_pair_"+pair.module,valid);
  }
  ck(g+"_input_bytes",inputBytes===231498533);
  ck(g+"_driver_once",driver.gate_invocation_count===1&&driver.old_native_attempt_reinvoked===false&&driver.source_commit===run.head_sha&&driver.returncode===(g==="corridor"?0:1));
  ck(g+"_collector_readonly",rec.proof_tool_invocations===0&&rec.project_helper_invocations===0&&rec.query_invocations===0&&rec.original_files_modified===false&&rec.accepted_dependency_binary_copies_in_report===0&&rec.acceptance_claimed===false&&rec.capture_errors.length===0&&rec.validation_errors.length===0&&rec.runtime_plan_hash_verified===true&&rec.captured_originals_still_match===true);
  ck(g+"_no_accepted_execution",master.existing_modules_recompiled===false&&master.existing_modules_replayed===false&&master.census_or_solver_invocations===0);
  ck(g+"_runtime_identifiers",master.compiler_sha256===p.compiler_sha256&&master.checker_sha256===p.checker_sha256&&master.checker_commit===p.checker_commit&&rec.data_validation.runtime.compiler.sha256===p.compiler_sha256&&rec.data_validation.runtime.checker.sha256===p.checker_sha256);
  ck(g+"_runtime_source_hashes",pin(txt["context/runtime-controls/strict_registry_gate.py"]).sha256===p.controller_sha256&&master.controller_sha256===p.controller_sha256&&pin(txt["context/runtime-controls/utility.py"]).sha256===p.utility_sha256&&master.strict_utility_sha256===p.utility_sha256);
  ck(g+"_preflight",master.all_preflight_inputs_verified===true&&master.all327_inputs_bound_to_root_registry===true&&master.all654_readonly_inputs_verified===true&&master.accepted_inputs_materialization==="verified_readonly_copies"&&master.accepted_input_hardlinks_claimed===false&&master.all_new_outputs_under_runner_temp===true);
  const finished=[],groupFailed=[];
  for(let i=0;i<p.target_order.length;i++){
   const name=p.target_order[i],planned=p.targets[name],c=cutMap[name],actual=master.targets[name];
   ck(g+"_target_sourcecut_"+i,["source_blob","source_sha256","source_bytes","group","namespace"].every(k=>planned[k]===c[k])&&eq(planned.imports,c.imports)&&eq(planned.endpoints,c.endpoints));
   ck(g+"_target_not_accepted_"+i,!acceptedSet.has(name));
   if(!actual){blocked.push({module:name,group:g,index:i,status:"BLOCKED_NOT_INVOKED"});continue;}
   ck(g+"_actual_source_"+i,actual.module===name&&actual.source_sha256===planned.source_sha256&&eq(actual.endpoints,planned.endpoints));
   if(actual.stage!=="complete"){ck(g+"_failed_stage_"+i,actual.status==="failed"&&actual.stage==="strict_compile"&&actual.build.exit_code!==0&&!actual.replay&&!actual.endpoint_audit);failed.push({module:name,group:g,index:i,status:"FAILED_STRICT_COMPILE",source:{blob:planned.source_blob,sha256:planned.source_sha256,bytes:planned.source_bytes},log_sha256:actual.build.log_sha256});groupFailed.push(name);continue;}
   finished.push(name);ck(g+"_complete_status_"+i,actual.status==="passed"&&eq(actual.completed_predecessors,finished.slice(0,-1)));
   const srcpath="gate/payload/"+planned.source,objpath="gate/payload/"+planned.object;
   ck(g+"_complete_raw_pair_"+i,map[srcpath]?.blob===planned.source_blob&&map[srcpath]?.sha256===planned.source_sha256&&map[srcpath]?.bytes===planned.source_bytes&&map[objpath]?.sha256===actual.object_sha256);
   ck(g+"_target_receipt_"+i,eq(actual,JSON.parse(txt["gate/target-"+i+".json"])));
   for(const[kind,stem]of[["build","strict-build"],["replay","official-same-object-replay"],["endpoint_audit","audit-imported-endpoints"]]){
    const stage=actual[kind],sn=stem+"-"+i;
    ck(g+"_"+sn+"_receipt",eq(stage,JSON.parse(txt["gate/"+sn+".json"]))&&stage.name===sn&&stage.status==="passed"&&stage.exit_code===0&&stage.wall_timeout===false);
    ck(g+"_"+sn+"_limits",stage.cpu_limit_seconds===1200&&stage.wall_limit_seconds===1210&&stage.address_space_limit_bytes===8589934592&&stage.LEAN_NUM_THREADS==="1"&&eq(stage.cpu_affinity,[0])&&stage.LEAN_PATH===rec.gate_output_path+"/payload/lib");
    ck(g+"_"+sn+"_log",pin(txt["gate/"+sn+".log"]).sha256===stage.log_sha256);
   }
   ck(g+"_build_command_"+i,eq(actual.build.command,[runtimeBase+p.compiler_path,"-j1","-DwarningAsError=true","-o",actual.object,actual.source]));
   ck(g+"_replay_command_"+i,eq(actual.replay.command,[runtimeBase+p.checker_path,name]));
   ck(g+"_audit_command_"+i,eq(actual.endpoint_audit.command,[runtimeBase+p.compiler_path,"-j1","-DwarningAsError=true",rec.gate_output_path+"/AuditTarget"+i+".lean"]));
   ck(g+"_same_object_"+i,actual.object_unchanged_after_replay===true&&actual.object_unchanged===true&&actual.source_unchanged===true&&actual.strict_object_and_replayed_object_identical===true);
   const audit=txt["gate/AuditTarget"+i+".lean"],expected="import "+name+"\n"+planned.endpoints.map(x=>"#print axioms "+x+"\n").join("");
   ck(g+"_audit_source_"+i,audit===expected&&pin(audit).sha256===actual.audit_source_sha256);
   for(const stem of["strict-build","audit-imported-endpoints"]){const log=txt["gate/"+stem+"-"+i+".log"],ms=[...log.matchAll(/'([^']+)' depends on axioms: \[([^\]]*)\]/g)],ax=Object.fromEntries(ms.map(m=>[m[1],m[2].split(",").map(x=>x.trim()).filter(Boolean)]));ck(g+"_"+stem+"_axioms_"+i,log.replace(/'[^']+' depends on axioms: \[[^\]]*\]/g,"").trim()===""&&ms.length===planned.endpoints.length&&eq(ms.map(m=>m[1]),planned.endpoints)&&Object.values(ax).every(a=>a.every(x=>["propext","Classical.choice","Quot.sound"].includes(x)))&&eq(ax,stem==="strict-build"?actual.build_axioms:actual.axioms));}
   ck(g+"_replay_log_empty_"+i,txt["gate/official-same-object-replay-"+i+".log"]==="");
   complete.push({module:name,group:g,index:i,source:map[srcpath],object:map[objpath],endpoints:planned.endpoints,imports:planned.imports,source_reviews:planned.source_reviews,source_provenances:planned.source_provenances,original_target:map["gate/target-"+i+".json"],axioms:actual.axioms});
  }
  ck(g+"_complete_prefix_lists",eq(finished,master.completed_targets)&&eq(finished,rec.exported_complete_targets)&&rec.exported_endpoint_count===finished.reduce((n,m)=>n+p.targets[m].endpoints.length,0));
  ck(g+"_blocked_lists",eq(blocked.filter(x=>x.group===g).map(x=>x.module),master.blocked_targets||[]));
  ck(g+"_exact_action_count",master.actions.length===3*finished.length+groupFailed.length);
  groups.push({group:g,targets:p.target_order.length,complete:finished.length,failed:groupFailed.length,blocked:blocked.filter(x=>x.group===g).length,prints:rec.exported_endpoint_count,raw_records:raw.length,raw_bytes:raw.reduce((n,x)=>n+x.bytes,0),compact:load("c19OriginalCompact_"+g+"Pins"),receipt:load("c19OriginalReceipt_"+g+"Pins"),plan:ppin,group_tree:tree.sha});
 }
 ck("aggregate_original_outcome",complete.length===2&&failed.length===2&&blocked.length===12&&complete.reduce((n,x)=>n+x.endpoints.length,0)===6);
 const audit={schema:"p196.c19.root-original-evidence-audit.v1",status:"PASS_DATA_ONLY_ORIGINAL_EVIDENCE_PENDING_INDEPENDENT_REVIEW",author:"root",source_commit:run.head_sha,run_id:run.id,attempt:run.run_attempt,report_commit:chain[0].sha,report_root:chain[0].tree.sha,source_cut:load("c19FrozenSourceCutPins"),frozen_registry:{blob:"4182983c1b117775a9b300293c7d85876788b108",sha256:"76dc73a63b8f4c3cd4924648f7307c62ebc4048899a59b5db26f95df314eaea9",bytes:127271},current_registry:load("acceptedCap348RegistryPins"),checks,groups,complete,failed,blocked,raw_record_count:43,raw_bytes:4768283,execution:{new_proof_invocations:0,original_attempt_reinvoked:false},acceptance:{admitted:false,pending_independent_original_evidence_review:true,prospective_pairs:2,prospective_prints:6},p196_status:"UNRESOLVED"};
 store("c19OriginalRootAudit",audit);const body=JSON.stringify(audit,null,2)+"\n";store("c19OriginalRootAuditBody",body);store("c19OriginalRootAuditPins",pin(body));return{checks:checks.length,complete:complete.length,prints:6,failed:failed.length,blocked:blocked.length,pins:pin(body)};
}

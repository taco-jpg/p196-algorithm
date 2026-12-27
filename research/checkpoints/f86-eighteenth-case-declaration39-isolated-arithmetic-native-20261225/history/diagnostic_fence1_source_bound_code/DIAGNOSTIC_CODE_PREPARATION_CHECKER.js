function verifyDiagnosticCodeFreeze(files,H){
 const checks=[];const ck=(name,pass)=>{checks.push({name,pass:!!pass});if(!pass)throw Error(name);};
 const parse=p=>JSON.parse(files[p]);
 for(const [path,base,cur]of [["DIAGNOSTIC_CONTROLLER_DELTA.json","history/scalar59_diagnostic_baseline/run_gate.py","run_gate.py"],["DIAGNOSTIC_WORKFLOW_DELTA.json","history/scalar59_diagnostic_baseline/WORKFLOW.yml","WORKFLOW.yml"]]){
  const d=parse(path);let forward=files[base];for(const g of d.groups){ck(path+":"+g.id+":before_count",forward.split(g.before).length===g.occurrences+1);forward=forward.split(g.before).join(g.after);}ck(path+":forward",forward===files[cur]);
  let inverse=files[cur];for(const g of [...d.groups].reverse()){ck(path+":"+g.id+":after_count",inverse.split(g.after).length===g.occurrences+1);inverse=inverse.split(g.after).join(g.before);}ck(path+":inverse",inverse===files[base]);
 }
 const s=parse("PREPARATION_STATUS.json"),c=parse("CURRENT_ORIGINAL_INPUT_CONTRACT.json"),b=parse("CURRENT_DIAGNOSTIC_SOURCE_BINDINGS.json"),r=parse("DIAGNOSTIC_RESOURCE_DELTA.json");
 ck("inactive",s.enabled===false&&s.complete_gate===false&&parse("gate_pins.json").enabled===false);
 ck("current_source",b.candidate.commit==="9eb31e62412a27013a7d6c1e2bf929142ac632c5"&&b.source.sha256==="83ed632e6fa53f48a5e11b026f649c44257f6c7a4c6e59e746a3372b924bf8c7");
 ck("genuine_source",b.review_commit==="f67eb39d839c802adcfcabcd2a38657a29848604"&&b.native_acceptance===null);
 ck("all_fifty_markers",b.expected_compile_marker_lines.length===50);
 ck("source_grafts",b.grafts.length===2&&b.grafts[0].rows.length===22&&b.grafts[1].rows.length===41);
 ck("narrowed_limits",r.current_limits.cpu_seconds===300&&r.current_limits.wall_seconds===300&&r.historical_limits.cpu_seconds===1200&&r.historical_limits.wall_seconds===1200);
 ck("resource_first_line",files["run_gate.py"].includes(JSON.stringify(r.exact_child_receipt_line)));
 ck("physical_append",files["run_gate.py"].includes('with log.open("ab") as stream:')&&files["run_gate.py"].includes("fcntl.F_GETFL")&&files["run_gate.py"].includes("stat.S_ISREG(os.fstat(1).st_mode)"));
 ck("receipt",c.new_route.receipt_schema==="p196-r64-eighteenth-case-declaration-progress-native-v1-receipt");
 ck("three_stages",c.scope.accepted_inputs===59&&c.scope.new_modules===1&&c.scope.new_endpoints===1&&c.scope.native_stages===3);
 ck("all_actuals_null",["actual_run","actual_head","actual_object","actual_admission"].every(k=>c.new_route[k]===null));
 return{schema:1,status:"PASS_CURRENT_CODE_PREPARATION_DATA_ONLY",check_count:checks.length,failed:0,checks,controller_execution:0,native_execution:0,original_requests:0};
}

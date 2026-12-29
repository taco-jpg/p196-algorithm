function reviewFour211Correction(input,H){
  const observations=[];
  const record=(name,pass,detail=null)=>{observations.push({name,pass:!!pass,...(detail===null?{}:{detail})});if(!pass)throw Error(name);};
  const pre=JSON.parse(input.pre_carrier),cur=JSON.parse(input.carrier),old=pre.files,now=cur.files;
  const desc=JSON.parse(input.descriptor),delta=JSON.parse(input.delta),root=JSON.parse(input.root_review),rb=JSON.parse(input.readback);
  const same=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
  const fields=["bytes","sha256","git_blob_sha1","mode"];
  const pinEqual=(a,b)=>fields.every(k=>a[k]===b[k]);
  record("current whole carrier immutable pin",H.fingerprint(input.carrier).git_blob_sha1==="e6c8b7bf42714a21301fe70da5ff6f88d08ada0e");
  record("current whole descriptor immutable pin",H.fingerprint(input.descriptor).git_blob_sha1==="801ec1f42d28619e08fd2b430f57b3e7377a1ccc");
  record("current whole readback immutable pin",H.fingerprint(input.readback).git_blob_sha1==="0d71c7b0c0abee08e3613c22d635cc94de834e61");
  record("current whole delta immutable pin",H.fingerprint(input.delta).git_blob_sha1==="0b7095efa59e8479b2e0ea3b67eaa26ca70f0181");
  record("Root historical review exact",H.fingerprint(input.root_review).git_blob_sha1==="9057f3fb02d2e9ebfb7faa56a13edba8f26378b0");
  record("Root299 unaffected coverage reused",root.independent_comparisons===299&&root.manual_assessments.length===12);
  record("exact rejected preimage carrier",pinEqual(H.fingerprint(input.pre_carrier),root.candidate_carrier));
  record("exact rejected preimage descriptor",pinEqual(H.fingerprint(input.pre_descriptor),root.candidate_descriptor));
  record("fifty current bodies",Object.keys(now).length===50&&cur.file_count===50&&desc.manifest.length===50);
  const pins=Object.fromEntries(desc.manifest.map(x=>[x.path,x]));
  for(const [path,body] of Object.entries(now)){
    record("whole current body pin "+path,pins[path]&&pinEqual(H.fingerprint(body),pins[path]));
  }
  const newPaths=Object.keys(now).filter(p=>!(p in old)),deleted=Object.keys(old).filter(p=>!(p in now));
  record("only finding body added",same(newPaths,["history/PREACTIVATION_NULL_TOKEN_FINDING.json"])&&deleted.length===0);
  const changed=Object.keys(now).filter(p=>p in old&&now[p]!==old[p]);
  record("exact seven modified bodies",same(changed,["HOSTED_RUNNER.py","HOSTED_WORKFLOW.yml.txt","ACTIVATION.TEMPLATE.json","INPUT_BINDINGS.json","EXACT_CONTROLLER_DELTA.json","AUTHOR_CONTROL_OBSERVATIONS.json","README.md"]));
  record("all forty-two other bodies unchanged",Object.keys(now).filter(p=>p in old&&now[p]===old[p]).length===42);
  record("two exact executable token operations",delta.runner_replacements.length===2);
  let fwd=old["HOSTED_RUNNER.py"],back=now["HOSTED_RUNNER.py"];
  for(const op of delta.runner_replacements){
    record("unique old token "+op.id,fwd.split(op.before).length-1===1);
    record("unique current token "+op.id,back.split(op.after).length-1===1);
    fwd=fwd.replace(op.before,op.after);
  }
  for(const op of [...delta.runner_replacements].reverse())back=back.replace(op.after,op.before);
  record("whole runner exact forward",fwd===now["HOSTED_RUNNER.py"]);
  record("whole runner exact inverse",back===old["HOSTED_RUNNER.py"]);
  function targetSpan(s){const a=s.indexOf("TARGETS = "),b=s.indexOf("\n]",a)+2;if(a<0||b<2)throw Error("TARGETS boundary");return{a,b,text:s.slice(a,b),data:s.slice(a+"TARGETS = ".length,b)};}
  const ot=targetSpan(old["HOSTED_RUNNER.py"]),nt=targetSpan(now["HOSTED_RUNNER.py"]);
  record("complete executable prefix unchanged",old["HOSTED_RUNNER.py"].slice(0,ot.a)===now["HOSTED_RUNNER.py"].slice(0,nt.a));
  record("complete executable suffix unchanged",old["HOSTED_RUNNER.py"].slice(ot.b)===now["HOSTED_RUNNER.py"].slice(nt.b));
  const converted=nt.data.replace('"source_origin_readback": None','"source_origin_readback": null').replace('"peer_readback": None','"peer_readback": null');
  const intended=JSON.parse(ot.data),current=JSON.parse(converted);
  record("intended target data exactly unchanged",converted===ot.data&&same(intended,current));
  record("two Python None constants only",nt.data.split(": None").length-1===2);
  record("no remaining JSON-only constants in literal",!/: (?:null|true|false)(?:,|\s*\n)/.test(nt.data));
  record("sole Four target remains",current.length===1&&current[0].module==="OneEightLow111FourReturn");
  record("missing readback metadata remains honestly absent",current[0].source_origin_readback===null&&current[0].peer_readback===null);
  record("source full audit and exact output list retained",current[0].source_git_sha1==="f497fa8a60e15c7340b98b018fa00ab5750b743a"&&current[0].audit_git_sha1==="3047510cdedef555447bf096aa5551faa9c06c91"&&current[0].source_queries.length===3&&current[0].audit_queries.length===12&&current[0].literal_declarations===3);
  const wo=delta.workflow_replacement;
  record("only two dependent workflow pin occurrences",old["HOSTED_WORKFLOW.yml.txt"].split(wo.before).length-1===2&&now["HOSTED_WORKFLOW.yml.txt"].split(wo.after).length-1===2&&wo.occurrences===2);
  record("whole workflow forward",old["HOSTED_WORKFLOW.yml.txt"].split(wo.before).join(wo.after)===now["HOSTED_WORKFLOW.yml.txt"]);
  record("whole workflow inverse",now["HOSTED_WORKFLOW.yml.txt"].split(wo.after).join(wo.before)===old["HOSTED_WORKFLOW.yml.txt"]);
  record("five metadata pin operations",delta.metadata_operations.length===5);
  for(const file of ["ACTIVATION.TEMPLATE.json","INPUT_BINDINGS.json"]){
    const original=JSON.parse(old[file]),candidate=JSON.parse(now[file]);
    const forward=JSON.parse(old[file]),reverse=JSON.parse(now[file]);
    for(const op of delta.metadata_operations.filter(x=>x.file===file)){
      let a=forward,b=reverse;for(const key of op.path.slice(0,-1)){a=a[key];b=b[key];}
      const key=op.path.at(-1);
      record("metadata preimage "+file+" "+op.path.join("."),same(a[key],op.before)&&same(b[key],op.after));
      a[key]=op.after;b[key]=op.before;
    }
    record("whole metadata forward "+file,JSON.stringify(forward,null,2)+"\n"===now[file]);
    record("whole metadata inverse "+file,JSON.stringify(reverse,null,2)+"\n"===old[file]);
  }
  const inp=JSON.parse(now["INPUT_BINDINGS.json"]),act=JSON.parse(now["ACTIVATION.TEMPLATE.json"]);
  const mappings={
    runner:"HOSTED_RUNNER.py",workflow:"HOSTED_WORKFLOW.yml.txt",activation_template:"ACTIVATION.TEMPLATE.json",
    source:"source/OneEightLow111FourReturn.lean.txt",literal_audit:"source/OneEightLow111FourReturnAudit.lean.txt",
    current_narrow_source_peer:"reference/source_repair/INDEPENDENT_CURRENT_SOURCE_REVIEW.json",source_repair_delta:"reference/source_repair/EXACT_TWO_DELETION_DELTA.json",
    original48_custody:"ORIGINAL_ACCEPTED_OBJECT_CUSTODY_48.json",original48_closed_manifest:"reference/ORIGINAL_CLOSED48_MANIFEST.json",
    selected44_closed_manifest:"CLOSED_ACCEPTED_OBJECT_MANIFEST.json",standard_library_pins:"STANDARD_LIBRARY_PINS.json",closure_graph:"SOURCE_IMPORT_CLOSURE.json",
    history:"PRESERVED_HISTORY.json",failed206_hook:"history/ACTUAL206_FOUR_FAILURE_HOOK.json",failed206_preserved_stdout:"history/ACTUAL206_WORKFLOW_STDOUT.log",
    actual206_admission:"history/actual206/ROOT_COMPONENT_ADMISSION.json",actual206_raw_receipt:"history/actual206/LEAN_VERIFICATION.redacted.json",
    actual206_failed_Four_log:"history/actual206/02_OneEightLow111FourReturn_compile.log",actual212_update:"ACTUAL212_ACCOUNTING_BINDING.json"
  };
  for(const [key,path] of Object.entries(mappings))record("current input pin join "+key,pinEqual(inp.pins[key],H.fingerprint(now[path])));
  record("current workflow expected runner pin",wo.after===H.fingerprint(now["HOSTED_RUNNER.py"]).sha256);
  record("current activation runner and workflow pins",act.approved_runner_sha256===H.fingerprint(now["HOSTED_RUNNER.py"]).sha256&&act.approved_workflow_sha256===H.fingerprint(now["HOSTED_WORKFLOW.yml.txt"]).sha256);
  const opFiles={runner:"HOSTED_RUNNER.py",workflow:"HOSTED_WORKFLOW.yml.txt",template:"ACTIVATION.TEMPLATE.json",inputs:"INPUT_BINDINGS.json",delta:"EXACT_CONTROLLER_DELTA.json",author_observations:"AUTHOR_CONTROL_OBSERVATIONS.json"};
  for(const [key,path] of Object.entries(opFiles))record("current descriptor operative join "+key,pinEqual(desc.operative[key],H.fingerprint(now[path])));
  record("whole current delta embedded exact",now["EXACT_CONTROLLER_DELTA.json"]===input.delta);
  record("readback binds actual carrier",pinEqual(rb.carrier,H.fingerprint(input.carrier))&&rb.file_count===50&&rb.all_embedded_bytes_equal===true);
  const rmap=Object.fromEntries(rb.files.map(x=>[x.path,x]));
  record("all fifty readback pins current",Object.entries(now).every(([p,t])=>rmap[p]&&pinEqual(rmap[p],H.fingerprint(t))));
  record("exact approved helper retained",H.fingerprint(now["PUBLIC_EVIDENCE_EXPORT.py"]).git_blob_sha1==="13b175237f43a0599a6207560144fa0b198273df"&&now["PUBLIC_EVIDENCE_EXPORT.py"]===old["PUBLIC_EVIDENCE_EXPORT.py"]);
  record("strict resource data unchanged",same(inp.resources,JSON.parse(old["INPUT_BINDINGS.json"]).resources)&&inp.resources.cpu_seconds===600&&inp.resources.wall_seconds===600&&inp.resources.memory_bytes===8589934592&&inp.resources.cpu_count===1);
  record("runner/job budgets unchanged",inp.runner_budget_seconds===750&&inp.final_reserve_seconds===30&&inp.job_minutes===14);
  record("disabled actual authority stays absent",act.enabled===false&&act.activation_id===null&&act.approved_preparation_commit===null&&act.current_control_review_pin===null&&act.approved_task_id===null&&act.task===null);
  record("fresh actual ledger stays unset",act.prior_accounting.prior_consumed_seconds===null&&act.prior_accounting.all_column50_known_lower_bound_seconds===null&&act.prior_accounting.all_column50_seconds===null);
  record("permanent historical uncertainty retained",act.prior_accounting.old70705_status==="INTERRUPTED_UNKNOWN"&&act.prior_accounting.unknown_historical_remainder==="UNQUANTIFIED");
  const finding=JSON.parse(now["history/PREACTIVATION_NULL_TOKEN_FINDING.json"]);
  record("prior rejected attempt has no native launch",finding.Root_report.pending_activation_call==="ABORTED_BEFORE_DISPATCH"&&finding.Root_report.native_started===false&&finding.Root_report.operative_workflow_or_activation_published===false);
  record("historical Root pass explicitly superseded on defect",finding.Root_report.prior_control_checks===299&&finding.Root_report.prior_review_status==="SUPERSEDED_FOR_THIS_CURRENT_FINDING");
  record("current known lower bound retained externally",root.latest_root_accounting_observation.known_lower_bound_seconds==="4452.4877086909926"&&root.latest_root_accounting_observation.exact_total===null);
  return{schema:"p196-four211-current-narrow-independent-comparisons-v1",status:"PASS_CURRENT_STATIC_CONTROLS_REQUIRES_FRESH_ROOT_AUTHORITY",count:observations.length,pass:observations.filter(x=>x.pass).length,fail:observations.filter(x=>!x.pass).length,observations,old299_rerun:false,author10_rerun:false,source_suite_rerun:false,Python_execution:false,native:false,provider_replay:false,environment_probe:false};
}

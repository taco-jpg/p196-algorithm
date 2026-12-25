function validateRecoveredMetadata(records, inputs, run, jobs, context) {
  const report=records["report.json"].data, inventory=records["member_inventory.json"].data;
  const prior=records["prior_history_pins.json"].data, current=records["current_metadata_pins.json"].data;
  const checks=[];function check(label,ok){checks.push({label,passed:!!ok});if(!ok)throw Error(label);}
  check("actual terminal status",run.id===51770106137&&run.head_sha==="9ac40fdf76d4bc3022d28d4646a4138f8776da94"&&run.conclusion==="success");
  check("actual job",jobs.jobs.length===1&&jobs.jobs[0].id===160045164895&&jobs.jobs[0].conclusion==="success");
  check("exact original archive identity",["id","bytes","sha256"].every(k=>report.original_artifact[k]===inputs.artifact[k])&&Object.keys(report.original_artifact).length===Object.keys(inputs.artifact).length);
  check("input pin",report.inputs_sha256===context.inputs_sha256);
  check("script pin",report.script_sha256===context.script_sha256);
  check("original run/head/job",report.original_run===inputs.original_run&&report.original_job===inputs.original_job&&report.original_head===inputs.original_head);
  check("recovery pass",report.status==="PASS_EXACT_ORIGINAL_ARCHIVE_METADATA_RECOVERY_ONLY");
  check("archive SHA verified",report.full_archive_sha256_verified===true);
  check("actual discovered counts",report.zip_members===inventory.length&&report.prior_history_members===Object.keys(prior).length&&report.current_metadata_members===Object.keys(current).length);
  const memberMap=new Map(inventory.map(r=>[r.path,r]));
  check("unique names",memberMap.size===inventory.length);
  for(const[key,pin]of Object.entries(prior)){check("prior inventory "+key,memberMap.has(key)&&memberMap.get(key).bytes===pin.bytes&&!/\.(olean|ilean|pyc)$/.test(key));}
  for(const[key,pin]of Object.entries(current)){check("current inventory "+key,memberMap.has(key)&&memberMap.get(key).bytes===pin.bytes&&!/\.(olean|ilean|pyc)$/.test(key));}
  for(const[key,pin]of Object.entries(inputs.expected_published_files)){check("expected published "+key,current[key]?.sha256===pin.sha256&&current[key]?.bytes===pin.bytes);}
  for(const[key,pin]of Object.entries(inputs.original_receipt_pins)){const want=typeof pin==="string"?pin:pin.sha256;check("original stdout receipt "+key,current[key]?.sha256===want);}
  for(const[key,pin]of Object.entries(inputs.recorded_member_hashes)){check("recorded original "+key,current[key]?.sha256===pin);}
  for(const key of ["compiler_calls","checker_calls","intake_calls","accepted_rows_calls","prepare_calls","read_intake_calls","numeric_queries","object_member_reads"]){check("zero "+key,report[key]===0);}
  for(const key of ["accepted_count_changed","new_mathematical_credit","original_proof_gate_reexecuted","source_statuses_modified","library_original_saved_again","original_backing_file_reused_or_replaced"]){check("unchanged "+key,report[key]===false);}
  return {schema:"p196-accepted461-metadata-terminal-framing-validation/v1",status:"PASS_EXACT_ORIGINAL_METADATA_FRAMING_AND_PINS",run:run.id,job:jobs.jobs[0].id,head:run.head_sha,checks:checks.length,failed:checks.filter(x=>!x.passed),records:Object.fromEntries(Object.entries(records).map(([n,r])=>[n,{bytes:r.bytes,sha256:r.sha256}])),original_stdout_sha256:context.original_stdout_sha256,transport_cleaning:context.transport_cleaning,counts:{zip_members:inventory.length,prior_history_members:Object.keys(prior).length,current_metadata_members:Object.keys(current).length,expected_published:Object.keys(inputs.expected_published_files).length,stdout_receipts:Object.keys(inputs.original_receipt_pins).length},native_validation:false,proof_calls:0,intake_calls:0,object_member_reads:0,original_job_log_tool_fetches:1,metadata_artifact_downloads:0,original_archive_tool_downloads:0,library_creates:0};
}

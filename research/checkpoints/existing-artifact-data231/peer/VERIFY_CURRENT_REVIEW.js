function reviewDATA231(files,custody,H){
 const rec=[],add=(name,pass,detail)=>rec.push({name,pass:!!pass,detail}),eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
 const fp=(text,pin)=>{const a=H.fingerprint(text);return ["bytes","sha256","git_blob_sha1","mode"].every(k=>a[k]===pin[k]);};
 const d=JSON.parse(custody.descriptor),rb=JSON.parse(custody.readback),m=JSON.parse(files["FILE_MANIFEST.json"]),delta=JSON.parse(files["EXACT_DATA_DELTA.json"]);
 const worker=files["DATA_EXPORTER.py"],workflow=files["WORKFLOW.yml.txt"],helper=files["PUBLIC_EVIDENCE_EXPORT.py"],template=JSON.parse(files["ACTIVATION.TEMPLATE.json"]),specs=JSON.parse(files["FIXED_ORIGINAL_ARTIFACTS.json"]);
 add("complete32_body_scope",Object.keys(files).length===32&&d.body_count===32&&rb.body_count===32,Object.keys(files).length);
 add("manifest31_plus_self",m.body_count===31&&m.files.length===31&&m.excludes_self===true,{body_count:m.body_count,excludes_self:m.excludes_self});
 for(const r of m.files)add("whole_candidate:"+r.path,typeof files[r.path]==="string"&&fp(files[r.path],r),r);
 add("manifest_self_binding",fp(files["FILE_MANIFEST.json"],d.manifest),d.manifest);
 for(const [path,text]of Object.entries(files)){
  const r=rb.whole_bodies.find(x=>x.path===path);
  add("whole_readback_binding:"+path,!!r&&fp(text,r),r||null);
 }
 for(const [key,pin]of Object.entries(d.operative))add("operative_pin:"+key,fp(files[pin.path],pin),pin);
 add("actual229_worker_equal",files["reference/baseline229/DATA_EXPORTER.py"]===custody.actual_worker&&fp(custody.actual_worker,d.baseline.exporter),H.fingerprint(custody.actual_worker));
 add("actual229_workflow_equal",files["reference/baseline229/WORKFLOW.yml.txt"]===custody.actual_workflow&&fp(custody.actual_workflow,d.baseline.workflow),H.fingerprint(custody.actual_workflow));
 add("unchanged_reviewed_helper",helper===files["reference/baseline229/PUBLIC_EVIDENCE_EXPORT.py"]&&fp(helper,d.baseline.helper)&&H.fingerprint(helper).git_blob_sha1==="fbce1bbfa86d7ac3e9d8ecc567dbfaabc72727fa",H.fingerprint(helper));
 function change(text,operations,reverse,label){
  let current=text; const sequence=reverse?[...operations].reverse():operations;
  for(const op of sequence){
   const from=reverse?op.after:op.before,to=reverse?op.before:op.after;
   const found=current.split(from).length-1;
   add(label+":"+(reverse?"inverse:":"forward:")+op.label,found===op.count,{declared_count:op.count,actual_count:found});
   current=current.split(from).join(to);
  }
  return current;
 }
 const wf=change(custody.actual_worker,delta.worker_operations,false,"worker");
 const wi=change(worker,delta.worker_operations,true,"worker");
 const yf=change(custody.actual_workflow,delta.workflow_operations,false,"workflow");
 const yi=change(workflow,delta.workflow_operations,true,"workflow");
 add("six_worker_groups",delta.worker_operations.length===6,delta.worker_operations.map(x=>x.label));
 add("four_workflow_groups",delta.workflow_operations.length===4,delta.workflow_operations.map(x=>x.label));
 add("whole_worker_forward",wf===worker,H.fingerprint(wf));
 add("whole_worker_inverse",wi===custody.actual_worker,H.fingerprint(wi));
 add("whole_workflow_forward",yf===workflow,H.fingerprint(yf));
 add("whole_workflow_inverse",yi===custody.actual_workflow,H.fingerprint(yi));
 const oldTemplate=JSON.parse(files["reference/baseline229/ACTIVATION.TEMPLATE.json"]);
 const tf=JSON.parse(JSON.stringify(oldTemplate)),ti=JSON.parse(JSON.stringify(template));
 for(const op of delta.template_operations){
  add("template_preimage:"+op.key,eq(tf[op.key],op.before)&&eq(ti[op.key],op.after),{before:op.before,after:op.after});
  tf[op.key]=op.after;ti[op.key]=op.before;
 }
 add("five_template_groups",delta.template_operations.length===5,delta.template_operations.map(x=>x.key));
 add("whole_template_forward",eq(tf,template),"Exact JSON data");
 add("whole_template_inverse",eq(ti,oldTemplate),"Exact JSON data");
 add("current_worker_workflow_pin",workflow.split(H.fingerprint(worker).sha256).length-1===2&&template.approved_controller_sha256===H.fingerprint(worker).sha256,H.fingerprint(worker));
 add("current_workflow_pin",template.approved_workflow_sha256===H.fingerprint(workflow).sha256,H.fingerprint(workflow));
 add("current_helper_pins",worker.includes('HELPER_SHA256 = "'+H.fingerprint(helper).sha256+'"')&&workflow.split(H.fingerprint(helper).sha256).length-1===2&&template.approved_helper_sha256===H.fingerprint(helper).sha256,H.fingerprint(helper));
 const specsStart=worker.indexOf("SPECS = ")+8,specsEnd=worker.indexOf("\nHELPER_SHA256",specsStart);
 const executableSpecs=JSON.parse(worker.slice(specsStart,specsEnd));
 add("same_fixed_specs_everywhere",eq(executableSpecs,specs)&&eq(specs,template.exact_original_specs)&&eq(specs,delta.actual_original_specs),specs);
 add("sole_original231",eq(Object.keys(specs),["231"])&&specs["231"].run_id===52538384018&&specs["231"].artifact_id===18151598164&&specs["231"].head==="4dc14ebd313e94c5a01eec0aac34a47b38b7ef69"&&eq(specs["231"].targets,["OneEightLow111SmallFourFiniteExit"]),specs);
 add("original_archive_pins",specs["231"].artifact_bytes===1441427&&specs["231"].artifact_sha256==="0634bfecc18d74a64920d57c0ffb9f24d82dca9894fd3d21c3392bc982be0edf"&&specs["231"].runner_sha256==="4e747616e8bf05b0ca3d77c32789b5a644299563120543f74aff37d62c4b1c6c","Root-supplied fixed original identities; no archive retrieval");
 const extra=specs["231"].extra_public_log;
 add("actual_zero_log_scope",extra.path==="logs/01_OneEightLow111SmallFourFiniteExit_compile.log"&&extra.expected_bytes===0&&extra.public_text_without_final_line_endings==="",extra);
 add("zero_log_has_no_invented_digest",!Object.hasOwn(extra,"sha256")&&!Object.hasOwn(extra,"git_blob_sha1"),extra);
 add("unique_actual_compile_minus15_guard",worker.includes('len(matching) == 1 and matching[0]["kind"] == "compile" and\n                matching[0]["returncode"] == -15'),"Actual receipt stage required");
 add("member_before_digest",worker.indexOf('extra = members[row["path"]]')<worker.indexOf('identity = digest(extra)')&&worker.indexOf('identity = digest(extra)')<worker.indexOf('matching[0]["log"][key]'),"Read actual ZIP member, then compute and compare identity");
 add("actual_receipt_digest_and_size",worker.includes('for key in ("bytes", "sha256")')&&worker.includes('identity["bytes"] == row["expected_bytes"]'),"Both actual receipt digest and zero byte count");
 add("actual_extra_base64",worker.includes('"base64": base64.b64encode(extra).decode("ascii")'),"Base64 of actual member bytes only");
 add("require_empty_accepted_prefix",worker.includes('report["accepted_modules"] == [] and report["component_verified_prefix"] == []'),"Failed scope cannot export a claimed accepted leaf");
 add("original_runner_not_executed",worker.includes("targets = ast.literal_eval(nodes[0])")&&worker.includes('require(len(nodes) == 1, "SINGLE_TARGET_LITERAL")')&&!worker.includes("exec(native_source")&&!worker.includes("compile(native_source"),"Pinned original TARGETS data only");
 add("helper_identity_before_execution",worker.indexOf('"REVIEWED_HELPER_IDENTITY"')<worker.indexOf('exec(compile(HELPER_SOURCE'),"Exact existing reviewed helper");
 add("provider_exclusion",worker.includes('require(not (set(spec["targets"]) & set(provider_modules)), "NO_PROVIDER_EXPORT")'),"Provider objects excluded");
 add("current797_guard",worker.includes('task["agentNumber"] == 797 and task["owner"] == "bowen"')&&worker.includes('time.time() * 1000 < task["expiresAt"]'),"Actual current owner identity with existing fence/status/expiry checks");
 add("nonempty_task_identity",worker.includes('bool(task["taskId"].strip())')&&worker.includes('bool(ACTIVATION["approved_task_id"].strip())')&&worker.includes('task["taskId"] == ACTIVATION["approved_task_id"]'),"Nonempty exact current task binding");
 add("read_only_workflow_permissions",workflow.includes("permissions:\n  contents: read\n  actions: read"),"No write permission");
 add("sole_owned_trigger",workflow.includes("      - p196-custody/f86-v163-recovery")&&workflow.includes("research/checkpoints/existing-artifact-data231/ACTIVATION.json")&&workflow.includes('scope: ["231"]'),"Dedicated fixed branch/path/matrix");
 add("unchanged_resources",worker.includes("resource.setrlimit(resource.RLIMIT_AS, (1024**3, 1024**3))")&&worker.includes("resource.setrlimit(resource.RLIMIT_CPU, (120, 120))")&&workflow.includes("timeout-minutes: 5")&&workflow.includes("timeout-minutes: 4"),"Existing DATA-only limits");
 add("current_review_required",workflow.includes('review=fetch(packet+"/CURRENT_DATA_REVIEW.json",100000)')&&workflow.includes('activation["current_data_review_pin"]'),"Whole current review byte/SHA binding remains mandatory");
 add("template_disabled",template.enabled===false&&template.activation_id===null&&template.task===null&&template.approved_task_id===null&&template.current_data_review_pin===null&&template.approved_preparation_commit===null&&template.deduplication===null,template);
 add("no_operative_activation_body",!Object.keys(files).some(x=>x==="ACTIVATION.json"),Object.keys(files).filter(x=>/ACTIVATION/.test(x)));
 const genuine=JSON.parse(files["reference/DATA229_GENUINE_REVIEW.json"]);
 add("genuine106_14_authority",fp(files["reference/DATA229_GENUINE_REVIEW.json"],d.baseline.genuine_peer.main)&&genuine.review.independent_comparisons===106&&genuine.review.manual_assessments===14,d.baseline.genuine_peer.main);
 add("genuine_baseline_descriptor",fp(files["reference/DATA229_PEER_COMPLETE.json"],d.baseline.genuine_peer.descriptor),d.baseline.genuine_peer.descriptor);
 add("genuine_baseline_readback",fp(files["reference/DATA229_PEER_READBACK.json"],d.baseline.genuine_peer.readback),d.baseline.genuine_peer.readback);
 const accounting=JSON.parse(files["CURRENT_ACCOUNTING_OBSERVATION.json"]);
 add("unknown231_whole_preserved",accounting.original231.whole_wrapper_seconds===null&&accounting.original231.leaf_seconds==="600.039101820"&&accounting.original231.leaf_is_not_whole===true,accounting.original231);
 add("exact_total_unknown_preserved",accounting.exact_total_seconds===null&&accounting.old70705==="INTERRUPTED_UNKNOWN"&&accounting.unknown_remainder==="UNQUANTIFIED"&&accounting.operative_ledger===null,accounting);
 add("frozen229_reconciliation_qualified",accounting.original229.whole_seconds_reported==="198.223804396"&&accounting.original229.added_by_this_preparation===false,accounting.original229);
 add("prefreeze_author_metadata_failure_retained",JSON.parse(files["AUTHOR_CONSTRUCTION_OBSERVATIONS.json"]).some(x=>x.error==="SyntaxError: Unexpected token '}'"&&x.affected_native_controller_source===false&&x.candidate_exporter_executed===false),"Original observation retained");
 return {schema:"p196-data231-independent-current-comparisons-v1",status:rec.every(x=>x.pass)?"PASS":"FAIL",comparisons:rec.length,records:rec,failed:rec.filter(x=>!x.pass),execution:{candidate_exporter:0,candidate_helper:0,python:0,artifact_download:0,native:0,provider:0,old_suites:0,author67_suite:0,probe:0,ref_mutation:0}};
}
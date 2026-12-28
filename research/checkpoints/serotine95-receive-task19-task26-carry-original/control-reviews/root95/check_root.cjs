"use strict";
function checkRoot(manifest,texts,actualCore,H){
 const checks=[],add=(name,pass)=>checks.push({name,pass:!!pass});
 function ordered(x){if(Array.isArray(x))return x.map(ordered);if(x&&typeof x==="object")return Object.fromEntries(Object.keys(x).sort().map(k=>[k,ordered(x[k])]));return x;}
 const eq=(a,b)=>JSON.stringify(ordered(a))===JSON.stringify(ordered(b)),get=n=>texts["packet:"+n],json=n=>JSON.parse(get(n));
 const p=json("RECEIVE_PLAN.json"),c=json("cases/run-52289908648/CASE.json"),b=json("binding/ACTUAL_SOURCE_BINDING.json"),contract=json("CURRENT_REVIEW_CONTRACT.json"),transport=json("TRANSPORT_EXCEPTION.json");
 const result=JSON.parse(texts.result),intake=JSON.parse(texts.intake),program=get("receive_originals.py"),validator=get("validate_originals.py"),workflow=get("workflow_candidate.yml.txt"),delta=json("CONTROL_DELTA.json");
 add("actual source commit",actualCore.sha===manifest.source_commit&&manifest.source_commit==="04b0d6cd9dc2746272772bcf128c976ad66ed8b6");
 add("actual source tree",actualCore.tree.sha===manifest.source_tree&&manifest.source_tree===b.source_tree);
 add("actual source parent",eq(actualCore.parents.map(x=>x.sha),[manifest.source_parent])&&manifest.source_parent==="ec81c7c24f5baebc7c3b05ce5781e927be9de00e");
 for(const[id,o]of Object.entries(manifest.ordinary_inputs)){const pin=H(texts[id]);add("complete ordinary input "+id,pin.bytes===o.bytes&&pin.sha256===o.sha256&&pin.git_blob===o.git_blob);}
 add("current source binding",b.source_commit===manifest.source_commit&&b.prefix===manifest.prefix&&b.source_core_file_count===22);
 for(const[n,pin]of Object.entries(p.input_pins))add("prepared input "+n,eq(H(get(n)),pin));
 for(const[key,file]of Object.entries({receiver_pin:"receive_originals.py",validator_pin:"validate_originals.py",workflow_pin:"workflow_candidate.yml.txt",stage_pin:"NativeGate.stage.py.txt",transport_exception_pin:"TRANSPORT_EXCEPTION.json",prepared_plan_pin:"RECEIVE_PLAN.json"}))add("current contract "+key,eq(contract[key],H(get(file))));
 add("exact program checkpoint prefix",program.includes('PREFIX = "'+manifest.prefix+'"\n'));
 add("four exact workflow paths",workflow.split(manifest.prefix).length-1===4);
 add("superseded packet spelling absent",!program.includes("research/checkpoints/serotine95-receive-task19-task26-original")&&!workflow.includes("research/checkpoints/serotine95-receive-task19-task26-original"));
 add("corrected failed observation preserved",json("CURRENT_SOURCE_CORRECTION.json").prior_author_reproduction.failed===1);
 add("prepared unarmed",p.status==="PREPARED_INACTIVE_CURRENT_CONTROLS_PENDING"&&["activation_base","reviewed_source_commit","root_review","independent_review","prepared_plan_sha256"].every(k=>p[k]===null));
 add("one group two modules six endpoints seventeen members",p.group_count===1&&p.selected_module_count===2&&p.full_endpoint_count===6&&p.selected_member_count===17&&p.cases.length===1);
 add("exact selected module order",eq(p.module_order,result.verified_accepted_modules)&&eq(c.providers.map(x=>x.module),p.module_order));
 add("original identity",eq(c.original,transport.original)&&c.original.run_id===52289908648&&c.original.job_id===161710630535&&c.original.run_attempt===1&&c.original.artifact_id===18048615761&&c.original.head==="a21c69eb3ff94f73a0d2d0f5f33b56c194b34487");
 add("outer archive identity",c.original.zip_bytes===9912806&&c.original.zip_sha256==="6428d34fd388f043759baf9feb1d7a01c60168a8bc6b250a674fac0e2c1e4bbc");
 add("inner archive identity",c.original.tar_bytes===9940084&&c.original.tar_sha256==="fd74060f304157a25f1f26dccaff2029d6a1ef65143e634c38c372cd35cd09d4");

 add("closed original and parser",c.original_terminal_latch==="CLOSED_SPENT1"&&c.saved_parser_latch==="CLOSED_SPENT1"&&transport.original_terminal_latch===c.original_terminal_latch&&transport.saved_parser_latch===c.saved_parser_latch);
 add("closed prior archive acquisition",transport.prior_archive_tool_acquisition.requests===1&&transport.prior_archive_tool_acquisition.state==="CLOSED_SPENT1"&&transport.prior_archive_tool_acquisition.saved_file_id==="file_0000000090009230bcb1a68cff3c14d5");
 add("separately authorized receiver transfer",transport.authorized_receiver_transfer.maximum_requests===1&&transport.authorized_receiver_transfer.initial_requests===0&&transport.authorized_receiver_transfer.automatic_retry===false&&transport.combined_archive_transfer_limit===2);
 add("case exception is exact",eq(c.prior_archive_tool_acquisition,transport.prior_archive_tool_acquisition)&&c.combined_archive_transfer_limit===2&&c.transport_exception_sha256===H(get("TRANSPORT_EXCEPTION.json")).sha256);
 add("full original scope retained",eq(c.original_scope,intake.scope)&&eq(json("cases/run-52289908648/ORIGINAL_SCOPE.json"),intake.scope));
 add("full historical124 retained",c.original_old_module_count===124&&Object.keys(c.expected_old_objects).length===124&&eq(c.expected_old_objects,result.complete_expected_old_objects));
 add("partial native acceptance retained",result.transcript_valid===true&&result.accepted_module_count===2&&result.accepted_endpoint_count===6&&eq(c.original_partition,result.partition)&&c.original_conclusion==="failure");
 add("failed Task42 excluded",!c.providers.some(x=>/OneFiveThirteenNine/.test(x.module))&&c.original_partition.failed.length===1);
 let endpointCount=0;
 for(const provider of c.providers){const auth=result.accepted_authority.find(x=>x.module===provider.module),record=result.accepted.find(x=>x.module===provider.module);const label=provider.module.split(".").pop();
  add(label+" accepted record",eq(provider.accepted_record,record));
  add(label+" object",eq(provider.object,auth.object));
  add(label+" full four type maps",eq(provider.full_type,auth.full_type_inventory));
  add(label+" complete endpoints",eq(provider.endpoints,record.endpoints));endpointCount+=provider.endpoints.length;
  add(label+" imports",eq(provider.imports,auth.imports));
  for(const role of ["source","audit"]){const file="cases/run-52289908648/"+(role==="source"?"sources":"audits")+"/"+label+".lean.txt";add(label+" "+role+" body",eq(provider[role],H(get(file))));}
  add(label+" exactly three saved receipts",provider.saved_stage_records.length===3);
  provider.saved_stage_records.forEach((stage,j)=>{const saved={...auth.original_stage_records[j]};delete saved.name;add(label+" complete original receipt "+j,eq(stage,saved));add(label+" passed original stage "+j,stage.status==="PASS"&&stage.returncode===0&&!stage.timed_out&&!stage.interrupted);});
  add(label+" seven member roles",Object.keys(provider.member_paths).length===7);
 }
 add("exact six endpoints",endpointCount===6);
 add("Task26 imports exact accepted Task19",eq(c.providers[1].direct_dependency_pins[c.providers[0].module].object,c.providers[0].object)&&eq(c.providers[1].direct_dependency_pins[c.providers[0].module].source,{bytes:c.providers[0].source.bytes,sha256:c.providers[0].source.sha256}));
 add("three shared members",Object.keys(c.shared_member_paths).length===3);
 add("fixed extraction caps",c.limits.max_object_bytes===1931536&&c.limits.max_selected_total_bytes===6971815&&c.limits.max_zip_bytes===9912806&&c.limits.max_tar_gzip_bytes===9940084);
 add("strict original runtime retained",eq(c.runtime.flags,["-j1","-DautoImplicit=false","-DElab.async=false","-DwarningAsError=true"])&&c.runtime.max_native_wall_seconds===1200&&c.runtime.checker_sha256===result.declared_checker_sha256);

 function inverse(current,frames){let out=current;for(const f of [...frames].reverse()){add("inverse frame "+f.id,out.split(f.after).length-1===f.count);out=out.split(f.after).join(f.before);}return out;}
 const baseline=inverse(program,delta.receiver_frames),oldWorkflow=inverse(workflow,delta.workflow_frames);
 add("whole receiver inverse to accepted baseline",eq(H(baseline),delta.baseline.receiver_pin));
 add("whole workflow inverse to accepted baseline",eq(H(oldWorkflow),delta.baseline.workflow_pin));
 add("twenty-one receiver frames four workflow frames",delta.receiver_frames.length===21&&delta.workflow_frames.length===4);
 add("validator literal authority",H(validator).git_blob==="a8167954ca8451bdab4cc1f75341918e0f822349");
 add("original stage literal authority",H(get("NativeGate.stage.py.txt")).git_blob==="c42ff67d89c91817eccde743721f1a97c8fcdb7d");
 add("both per-provider receipt multipliers",program.split("3 * len(verified)").length-1===2);
 for(const[label,needle]of Object.entries({
  exact_original:'ORIGINAL_IDS = ((52289908648, 18048615761),)',
  single_request:'require(STATE["original_download_requests"] <= 1, "Batch original request cap")',
  durable_request:'group_state.update({"status": "UNKNOWN_NO_RETRY", "original_download_requests": 1})',
  explicit_combined:'"prior_archive_tool_requests": 1, "combined_archive_transfers": 2',
  token_scope:'(method == "POST" and suffix in ("git/blobs", "git/trees", "git/commits"))',
  anonymous_redirect:'anonymous = urllib.request.Request(location, headers={"User-Agent": SAFE_HEADERS["User-Agent"]})',
  exact_activation_parent:'require([row["sha"] for row in commit["parents"]] == [config["activation_base"]]',
  no_replay:'require(config["native_processes"] == config["accepted_proof_replays"] == 0',
  two_controls:'require(len(reviewers) == 2, "Distinct Root and independent controls")',
  non_author_control:'require(report["reviewer"] != "Native117 /root/native117_retry"',
  current_extra_transfer_review:'report["authorized_receiver_archive_requests"] == 1',
  no_ref_mutation:'"ref_mutations": 0',
  selected_data_validation:'verified = validator.validate_original_members(case, members)',
  publish_after_validation:'members, verified, work = receive(case, validator)\n            parent = publish_group(config, case, members, verified, work, parent)',
  no_retry:'STATE["status"] = "FAILED_NO_AUTOMATIC_RETRY"'
 }))add("current receiver guard "+label,program.includes(needle));
 add("only six plan freeze fields",program.includes('changed = ("status", "activation_base", "reviewed_source_commit", "root_review", "independent_review", "prepared_plan_sha256")'));
 add("old receiver forbidden",p.forbidden_active_workflows.includes(".github/workflows/research-serotine95-receive-task33.yml"));
 add("native workflow forbidden",p.forbidden_active_workflows.includes(".github/workflows/research-serotine95-next-history.yml"));
 add("workflow one branch and attempt controlled",workflow.includes("branches: [research/serotine95-affine-nine-consumers-r1-native-20261224]")&&program.includes('os.environ.get("GITHUB_RUN_ATTEMPT") == "1"'));
 add("workflow bounded without credential persistence",workflow.includes("persist-credentials: false")&&workflow.includes("timeout-minutes: 12")&&workflow.includes("ulimit -v 1048576")&&workflow.includes("actions: read"));
 return{schema:"p196-root-task19-task26-current-receiver-checks-v1",checks,checks_passed:checks.filter(x=>x.pass).length,checks_failed:checks.filter(x=>!x.pass).length,ordinary_input_count:Object.keys(manifest.ordinary_inputs).length,original_requests:0,actual_parser_invocations:0,archive_requests:0,native_processes:0,accepted_proof_replays:0,scope:"Current source, exact accepted-evidence bindings and explicit transfer accounting; no old author/control suite rerun."};
}
module.exports={checkRoot};

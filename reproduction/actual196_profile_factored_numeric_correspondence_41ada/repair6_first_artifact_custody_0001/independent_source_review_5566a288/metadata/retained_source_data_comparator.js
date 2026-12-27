function reviewFactoredArchiveSourceData(i) {
 const checks=[],sort=x=>Array.isArray(x)?x.map(sort):x&&typeof x==="object"?Object.fromEntries(Object.keys(x).sort().map(k=>[k,sort(x[k])])):x;
 const eq=(a,b)=>JSON.stringify(sort(a))===JSON.stringify(sort(b)),c=(id,pass,detail={})=>checks.push({id,pass:pass===true,...detail});
 const f=i.files,j=k=>f[k].value??JSON.parse(f[k].raw),py=f["collect_custody.py"].raw,parser=f["parse_compact_manifest.js"].raw,wf=f["workflow.yml"].raw;
 const contract=j("contract.json"),selection=j("selection.json"),request=j("review_request.json"),manifest=j("source_manifest.json"),selectors=j("review_consumer_selectors.json"),pc=j("compact_manifest_parser_contract.json"),gate=j("execution_gate_templates.json"),plan=j("reference/original_hosted_plan.json");
 const pin=k=>f[k].pin,body=k=>f[k].raw;
 const fixed={REPOSITORY:"taco-jpg/p196-algorithm",PACKAGE:i.subject.prefix,API:"https://api.github.com",ARTIFACT_ID:17957670566,ORIGINAL_SHA:"22241135f6d0f28ab0e2fca64fe77855f890f0fcfc77e5bc7fc86258dafad667",ORIGINAL_BYTES:913163051,ORIGINAL_SOURCE:"1d31ac2bf5317daf23e19067d0810ba5138765b1",ORIGINAL_RUN:52063130207,ORIGINAL_JOB:160980553881};
 for(const[k,v]of Object.entries(fixed)){const m=py.match(new RegExp("^"+k+" = (.+)$","m")),literal=typeof v==="string"?JSON.stringify(v):String(v);c("collector/fixed/"+k,!!m&&m[1]===literal,{expected:literal,observed:m?.[1]});}
 const commit=j("publication/source_commit.json");
 c("source/commit_tree_parent",commit.sha===i.subject.commit&&commit.tree.sha===i.subject.tree&&commit.parents.length===1&&commit.parents[0].sha===i.subject.parent);
 c("source/request_manifest_pin",eq(request.source_manifest,{path:"source_manifest.json",...pin("source_manifest.json")}));
 for(const x of request.critical_sources)c("source/critical/"+x.path,eq({bytes:x.bytes,sha256:x.sha256,git_blob:x.git_blob},pin(x.path)));
 c("source/collector_consumer_span",py.includes(selectors.exact_source_span)&&eq(selectors.collector,pin("collect_custody.py")));
 const names=[...selectors.exact_source_span.matchAll(/"([a-z_]+)"\s*:/g)].map(m=>m[1]);
 c("consumer/28_exact_names",eq(names,request.all_consumed_fields)&&eq(names,selectors.consumed_field_names)&&names.length===28);
 const expected={
 status:"PASS_FACTORED_REPAIR6_DISTINCT_FIRST_ARTIFACT_CUSTODY_SOURCE",reviewed_commit:i.subject.commit,
 source_manifest_sha256:pin("source_manifest.json").sha256,collector_sha256:pin("collect_custody.py").sha256,
 contract_sha256:pin("contract.json").sha256,selection_sha256:pin("selection.json").sha256,
 workflow_sha256:pin("workflow.yml").sha256,manifest_parser_sha256:pin("parse_compact_manifest.js").sha256,
 original_source_commit:fixed.ORIGINAL_SOURCE,original_run_id:fixed.ORIGINAL_RUN,original_job_id:fixed.ORIGINAL_JOB,
 original_attempt:1,artifact_id:fixed.ARTIFACT_ID,artifact_bytes:fixed.ORIGINAL_BYTES,artifact_sha256:fixed.ORIGINAL_SHA,
 old_log_scope_closed:true,old_log_requests:1,old_raw_log_bodies:0,old_log_decoder_invocations:0,
 archive_requests_before_activation:0,archive_request_limit:1,selected_member_count:38,held_copy_before_zip:true,
 blob_only_writes:true,ref_writes:0,subject_calls:0,full_kernel_acceptance:false,source_only:true};
 for(const[k,v]of Object.entries(expected)){
  const supplied=k==="reviewed_commit"?i.subject.commit:request.required_review_fields[k];
  c("consumer/current/"+k,typeof supplied===typeof v&&eq(supplied,v),{expected:v,observed:supplied});
 }
 c("consumer/status_consistent",contract.required_review_status===expected.status&&request.required_status===expected.status);
 c("consumer/typed_not_truthy",py.includes('type(review[key]) is type(value) and review[key] == value'));
 c("consumer/dynamic_review_commit",py.includes('"reviewed_commit": dispatch["reviewed_source_commit"]')&&request.required_dynamic_fields.reviewed_commit!==null);
 c("scope/old_log_intake_unchanged",eq(contract.closed_log_scope,j("reference/preparation_scope.json").old_log_scope));
 c("scope/original_tuple",eq(contract.original,j("reference/preparation_scope.json").original_compile_actual));
 c("scope/artifact_metadata",eq(contract.artifact,j("reference/artifact_metadata_tool_response.json").structuredContent.artifacts[0]));
 c("scope/artifact_distinct_from_new_run",contract.artifact.workflow_run.id===fixed.ORIGINAL_RUN&&contract.artifact.workflow_run.head_sha===fixed.ORIGINAL_SOURCE);
 c("scope/current_zero_calls",Object.entries(contract.actual).every(([k,v])=>v===null||v===0)&&Object.values(contract.prohibited_calls).every(v=>v===0));
 c("scope/templates_not_activation",gate.current_execution_authorized===false&&Object.values(gate.future_actual).every(v=>v===null||v===0));
 c("scope/parser_actuals_null",pc.actual_result===null&&pc.actual_parser_invocations===0&&pc.actual_recovery_log_acquisitions===0);
 c("scope/original_archive_not_git",contract.held_copy.original_archive_is_not_Git_resident===true&&py.includes('"whole_original_archive_in_Git": False'));
 c("selection/exact_order_count",selection.member_count===38&&selection.rows.length===38&&eq(selection.rows.map(x=>x.role),contract.selection_roles));
 c("selection/unique_names",new Set(selection.rows.map(x=>x.member)).size===38&&new Set(selection.rows.map(x=>x.role)).size===38);
 c("selection/no_historical_payloads",selection.historical_payload_reads_permitted===false);
 const pkg=selection.original_workspace+"/"+plan.package,root="/workspace/scratch/41adaf5a294f",D=root+"/profile_factored_numeric_correspondence/lookup_key_meaning_repair6_compile",STAGING="/tmp/p196_profile_factored_numeric_correspondence_lookup_key_meaning_repair6_compile_staging/ProfileFactoredNumericCorrespondence/attempt_0001",ATTEMPT=D+"/compile_history/ProfileFactoredNumericCorrespondence/attempt_0001";
 const bases={package:pkg,ROOT:root,D,STATE:D+"/hosted_first_compile",STAGING,ATTEMPT};
 const observedProducer=[...body("reference/original_stdout_producer.py").matchAll(/\('([a-z_]+)', (package|STATE|D|STAGING|ATTEMPT) \/ '([^']+)', (?:workspace|ROOT|STAGING)\)/g)].map(m=>({role:m[1],path:bases[m[2]]+"/"+m[3]}));
 c("selection/23_legacy_owned_roles_extracted",observedProducer.length===23);
 const expectedPaths=Object.fromEntries(observedProducer.map(x=>[x.role,x.path]));
 Object.assign(expectedPaths,{
 coordinator_context:pkg+"/execution_evidence/context.json",dependency_verification:pkg+"/execution_evidence/actual_dependencies.json",
 coordinator_completion:pkg+"/execution_evidence/completion.json",hosted_started:D+"/hosted_first_compile/started.json",
 installed_target_source:root+"/anchored_successor_normalization/native/lean/"+plan.module.replaceAll(".","/")+".lean",
 installed_target_object:root+"/anchored_successor_normalization/native/lean/"+plan.module.replaceAll(".","/")+".olean",
 compiler_workspace_object:ATTEMPT+"/module.olean",compiler_workspace_source_snapshot:ATTEMPT+"/source.lean.snapshot",
 original_target_source:pkg+"/compile_source/ProfileFactoredNumericCorrespondence.lean.txt",
 original_import_inventory:pkg+"/compile_source/harness/import_inventory.json",original_endpoint_plan:pkg+"/compile_source/harness/endpoint_plan.json",
 original_execution_inputs:pkg+"/compile_source/harness/execution_inputs.json",original_compile_contract:pkg+"/compile_source/first_compile_contract.json",
 original_hosted_plan:pkg+"/plan.json",original_workflow:selection.original_workspace+"/"+contract.original.workflow_path});
 const knownRoles=["original_target_source","original_import_inventory","original_endpoint_plan","original_execution_inputs","original_compile_contract","original_hosted_plan","original_workflow"];
 for(const row of selection.rows){
  c("selection/path/"+row.role,expectedPaths[row.role]===row.original_absolute_path&&row.member===row.original_absolute_path.slice(1)&&!row.member.includes("\\")&&!row.member.split("/").some(p=>p===""||p==="."||p===".."),{expected:expectedPaths[row.role],observed:row.original_absolute_path});
  c("selection/required/"+row.role,row.required===knownRoles.includes(row.role));
 }
 const byRole=Object.fromEntries(selection.rows.map(x=>[x.role,x]));
 const sourceFile=plan.compile_source_files.find(x=>x.path==="ProfileFactoredNumericCorrespondence.lean.txt"),sourcePin={bytes:sourceFile.bytes,sha256:sourceFile.sha256,git_blob:sourceFile.git_blob};
 const expectedPins={
 compiler_stage_source_snapshot:sourcePin,installed_target_source:sourcePin,compiler_workspace_source_snapshot:sourcePin,original_target_source:sourcePin,
 original_hosted_plan:pin("reference/original_hosted_plan.json"),original_workflow:pin("reference/original_workflow.yml")};
 for(const[role,path]of [["original_import_inventory","harness/import_inventory.json"],["original_endpoint_plan","harness/endpoint_plan.json"],["original_execution_inputs","harness/execution_inputs.json"],["original_compile_contract","first_compile_contract.json"]]){
  const q=plan.compile_source_files.find(x=>x.path===path);expectedPins[role]={bytes:q.bytes,sha256:q.sha256,git_blob:q.git_blob};
 }
 for(const row of selection.rows)c("selection/current_pin/"+row.role,eq(row.expected,expectedPins[row.role]??null),{expected:expectedPins[row.role]??null,observed:row.expected});
 c("selection/seven_distinct_known_current_pins",new Set(Object.values(expectedPins).map(x=>x.git_blob)).size===7);
 c("selection/contract_pin",eq(contract.selection,pin("selection.json")));
 const bounds={archive_bytes:913163051,maximum_archive_bytes:1073741824,download_deadline_seconds:1200,socket_timeout_seconds:60,download_chunk_bytes:1048576,metadata_response_bytes:2097152,http_header_bytes:32768,central_directory_bytes:134217728,central_directory_entries:250000,member_name_utf8_bytes:1024,maximum_directory_uncompressed_total_bytes:68719476736,selected_member_bytes:16777216,selected_total_bytes:67108864,maximum_compression_ratio:2000,compact_manifest_bytes:262144,process_address_space_bytes:1073741824,free_disk_before_acquisition_bytes:4294967296,held_container_overhead_bytes:8388608,held_retention_days:30,metadata_request_limit:96,blob_create_limit:38,blob_readback_limit:38,workflow_timeout_minutes:90};
 for(const[k,v]of Object.entries(bounds))c("bounds/"+k,contract.bounds[k]===v,{expected:v,observed:contract.bounds[k]});
 c("bounds/metadata_budget_suffices",8+1+2*38<=contract.bounds.metadata_request_limit,{preflight:8,seal:1,maximum_member_post_and_get:76,total:85,budget:96});
 c("bounds/disk_custody_envelope",2*contract.bounds.archive_bytes+contract.bounds.held_container_overhead_bytes+contract.bounds.selected_total_bytes<contract.bounds.free_disk_before_acquisition_bytes);
 c("workflow/exact_branch_and_package",wf.includes("      - "+contract.branch)&&wf.includes("      PACKAGE: "+contract.package));
 c("workflow/pinned_checkout",wf.includes("actions/checkout@"+contract.actions.checkout_commit)&&wf.includes("          persist-credentials: false"));
 c("workflow/two_pinned_upload_actions",wf.split("actions/upload-artifact@"+contract.actions.upload_commit).length-1===2);
 c("workflow/retention30_compression0_no_overwrite",wf.split("          retention-days: 30").length-1===2&&wf.split("          compression-level: 0").length-1===2&&wf.split("          overwrite: false").length-1===2);
 c("workflow/held_upload_always",wf.includes("id: held\n        if: always()"));
 c("workflow/seal_after_both_success",wf.includes("if: \${{ steps.acquire.outcome == 'success' && steps.held.outcome == 'success' }}"));
 c("workflow/select_only_after_seal",wf.includes("if: \${{ steps.seal.outcome == 'success' }}"));
 c("workflow/failure_outputs_preserved",wf.includes("id: manifest\n        if: always()")&&wf.includes("Preserve selected bytes and journals on every outcome\n        if: always()"));
 c("workflow/permissions_explicit",wf.includes("  contents: write\n  actions: read")&&contract.permissions.contents==="write"&&contract.permissions.actions==="read");
 c("workflow/finite_timeout_no_cancel",wf.includes("timeout-minutes: 90")&&wf.includes("cancel-in-progress: false"));
 c("collector/no_subject_execution_primitive",!/\b(?:exec|eval|compile|__import__)\s*\(|\bsubprocess\b|\bos\.system\s*\(/.test(py));
 c("parser/no_network_or_evaluation",!/\b(?:fetch|eval|Function|require|import)\s*\(|XMLHttpRequest/.test(parser));
 c("parser/exact_source_descriptor",eq(pc.source,pin("parse_compact_manifest.js")));
 c("parser/binding_contract_and_selection",eq(pc.future_binding_template.contract,pin("contract.json"))&&eq(pc.future_binding_template.selection,pin("selection.json")));
 c("parser/whole_hash_before_strict_json",parser.indexOf("const whole = identifyUtf8(rawLog)")<parser.indexOf("const contract = strictJson(contractRaw)")&&parser.indexOf("const whole = identifyUtf8(rawLog)")<parser.indexOf("const m = strictJson(candidate)"));
 c("parser/limits_match_contract",pc.maximum_whole_log_utf8_bytes===8388608&&pc.maximum_manifest_utf8_bytes===contract.bounds.compact_manifest_bytes&&pc.maximum_json_depth===64&&pc.maximum_json_nodes===100000);
 c("parser/sorted_key_marker_compatible",parser.includes('const marker = \'"kind":"FACTORED6_FIRST_ARTIFACT_CUSTODY_MANIFEST"\';')&&py.includes('sort_keys=True, separators=(",", ":")'));
 c("collector/hold_barrier_before_ZipFile",py.indexOf('self.state["held_copy_verified"] is True and self.state["acquisition_complete"] is True')<py.indexOf('archive = zipfile.ZipFile('));
 c("collector/raw_hash_before_ZipFile",py.indexOf('need(digest.hexdigest() == ORIGINAL_SHA, "HELD_RAW_UNCHANGED_BEFORE_ZIP")')<py.indexOf('archive = zipfile.ZipFile('));
 c("collector/reservation_before_original_GET",py.indexOf('self.state["original_archive_intake_permanently_closed"] = True')<py.indexOf('response = self.http(API + API_REPO + "/actions/artifacts/"'));
 c("collector/selected_raw_before_blob_POST",py.indexOf('create_bytes(self.root / "selected" / (row["role"] + ".raw"), raw)')<py.indexOf('identity, publication = self.publish_member(raw, row["expected"], published)'));
 c("collector/no_log_endpoint",!py.includes('/logs')&&!py.includes('old_stdout_decoder('));
 return {schema:"p196.independent.factored6.artifact.current_source_data.v1",checks,passed:checks.filter(x=>x.pass).length,failed:checks.filter(x=>!x.pass).length,expected_consumed_review:expected,collector_evaluations:0,parser_evaluations:0,archive_requests:0,Root_primary_replayed:0,old_validator_replays:0};
}
return reviewFactoredArchiveSourceData;
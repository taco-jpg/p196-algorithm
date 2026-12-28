function run(input,H){
 const out=[];const add=(name,pass)=>out.push({name,pass:!!pass});
 const norm=x=>Array.isArray(x)?x.map(norm):x&&typeof x==="object"?Object.fromEntries(Object.keys(x).sort().map(k=>[k,norm(x[k])])):x;
 const eq=(a,b)=>JSON.stringify(norm(a))===JSON.stringify(norm(b));
 const pin=x=>({bytes:x.bytes,sha256:x.sha256,git_blob:x.git_blob});
 const objPin=x=>({bytes:x.bytes,sha256:x.sha256});
 const f=input.files,J=n=>JSON.parse(f[n]);
 const c=J("cases/run-52270398887/CASE.json"),plan=J("RECEIVE_PLAN.json"),delta=J("CONTROL_DELTA.json"),contract=J("binding/CONTROL_REVIEW_CONTRACT_BOUND.json"),binding=J("binding/ACTUAL_SOURCE_BINDING.json"),authority=JSON.parse(input.saved_authority_text)[0],result=JSON.parse(input.saved_result_text),union=JSON.parse(input.provider_union_text),provider=c.providers[0],stages=J("STAGE_RECORD_BINDINGS.json"),manifest=J("CURRENT_FILE_MANIFEST.json");
 add("actual_source_commit",input.source_commit.sha==="ad540eef1ea5bcb46e234195f0e766388e5df70d"&&input.source_commit.tree.sha==="b0155afe3b5a738eeabee9b6210f4cd2513a7cf7");
 add("actual_source_subtree",input.source_path.leaf.sha===contract.reviewed_source_subtree&&contract.reviewed_source_commit===input.source_commit.sha);
 add("actual_binding_parent",input.binding_commit.parents.length===1&&input.binding_commit.parents[0].sha===input.source_commit.sha);
 add("author_only_final_delta",input.final_delta.length===11&&input.final_delta.every(x=>x.before===null&&(x.path.includes("/author_checks/")||x.path.endsWith("/PUBLICATION_READBACK.json"))));
 for(const leaf of input.current_leaves){const got=H(f[leaf.path]);add("actual_current_leaf:"+leaf.path,got.git_blob===leaf.sha&&got.bytes===leaf.size);}
 for(const [name,p]of Object.entries(manifest.files))add("manifest:"+name,eq(H(f[name]),p));
 add("manifest_seventeen",manifest.file_count===17&&Object.keys(manifest.files).length===17);
 for(const [name,p]of Object.entries(plan.input_pins))add("plan_input:"+name,eq(H(f[name]),p));
 for(const [kind,file]of [["receiver","receive_originals.py"],["workflow","workflow_candidate.yml.txt"]]){
  const d=delta[kind];let back=f[file];
  add(kind+"_current_pin",eq(H(back),d.current));
  for(const row of [...d.replacements].reverse()){add(kind+"_frame:"+row.after,back.split(row.after).length-1===row.count);back=back.split(row.after).join(row.before);}
  add(kind+"_whole_inverse",eq(H(back),d.baseline)&&H(back).git_blob===input.baseline_leaves[file].sha&&H(back).bytes===input.baseline_leaves[file].size);
 }
 for(const [kind,file]of [["validator","validate_originals.py"],["original_stage","NativeGate.stage.py.txt"]])add(kind+"_literal",eq(H(f[file]),pin(delta[kind]))&&H(f[file]).git_blob===input.baseline_leaves[file].sha);
 add("contract_receiver",eq(H(f["receive_originals.py"]),contract.receiver_pin));
 add("contract_validator",eq(H(f["validate_originals.py"]),contract.validator_pin));
 add("contract_workflow",eq(H(f["workflow_candidate.yml.txt"]),contract.workflow_pin));
 add("contract_prepared_plan",eq(H(f["RECEIVE_PLAN.json"]),contract.prepared_plan_pin));
 add("two_distinct_non_author_controls",contract.two_distinct_non_author_reviewers_required===true&&f["receive_originals.py"].includes('report["reviewer"] != "V1 /root/v1_minimal_review"')&&f["receive_originals.py"].includes('len(reviewers) == 2'));
 add("six_activation_fields",eq(binding.activation_fields,["status","activation_base","reviewed_source_commit","root_review","independent_review","prepared_plan_sha256"]));
 add("prepared_unarmed",plan.status==="PREPARED_INACTIVE_CURRENT_CONTROLS_PENDING"&&binding.ready_to_activate===false);
 add("no_current_workflow_in_source",!input.current_leaves.some(x=>x.path.startsWith(".github/")));
 add("old_native_and_receiver_forbidden",plan.forbidden_active_workflows.includes(".github/workflows/research-serotine95-next-history.yml")&&plan.forbidden_active_workflows.includes(".github/workflows/research-serotine95-receive-task32.yml"));
 add("accepted_result_reused",result.status==="TRANSCRIPT_VALID_FULL_NATIVE_RESULT"&&result.checks_passed===150&&result.checks_failed===0&&result.original196_status==="UNRESOLVED; this parser does not prove or disprove P196.");
 add("original_identity",eq(result.identity,{run_id:52270398887,job_id:161645683161,run_attempt:1,head:"435c4dada5593f9a348c20cdec667121bde1ce39"}));
 add("case_original_identity",["run_id","job_id","run_attempt","head"].every(k=>c.original[k]===result.identity[k]));
 add("saved_authority_exact",eq(result.accepted_authority[0],authority));
 add("accepted_provider_record",eq(provider.accepted_record,authority.accepted_record)&&eq(c.original_accepted_records,result.accepted));
 add("accepted_object",eq(provider.object,authority.object)&&provider.object.bytes===1840280&&provider.object.sha256==="f58a871860e2836cb7a7666963fb1e87c2de64f8d743c1afbc63436b35f94909");
 add("no_invented_key",provider.accepted_key===null&&provider.accepted_record.canonical_replay_key===null);
 add("one_module_four_endpoints_ten_members",c.providers.length===1&&provider.endpoints.length===4&&c.selected_member_count===10&&plan.group_count===1&&plan.selected_module_count===1&&plan.full_endpoint_count===4&&plan.selected_member_count===10);
 add("module_order",eq(plan.module_order,[provider.module]));
 add("complete_types_literal",eq(provider.full_type,authority.full_type_inventory));
 add("complete_imports_literal",eq(provider.imports,authority.imports));
 add("complete_partition_literal",eq(c.original_partition,result.partition));
 add("full_acceptance_scope",c.full_cohort_acceptance_present===true&&result.full_cohort_native_acceptance===true&&c.original_conclusion==="success");
 const inputAuth=J("INPUT_AUTHORITY.json");
 add("saved_result_pin",eq(H(input.saved_result_text),pin(inputAuth.original_result)));
 add("saved_authority_pin",eq(H(input.saved_authority_text),pin(inputAuth.accepted_authority)));
 add("union_whole_pin",eq(H(input.provider_union_text),pin(inputAuth.existing_provider_union)));
 add("historical124_and248",union.provider_count===124&&union.ready_provider_count===124&&union.source_object_files===248&&union.providers.length===124&&c.original_old_module_count===124);
 const objects=Object.fromEntries(union.providers.map(x=>[x.module,objPin(x.object)]));
 add("historical_object_map_literal",eq(c.expected_old_objects,result.complete_expected_old_objects)&&eq(c.expected_old_objects,objects));
 for(const [name,dp]of Object.entries(provider.direct_dependency_pins)){const row=union.providers.find(x=>x.module===name);add("exact_direct_source_and_object:"+name,!!row&&eq(dp,{source:objPin(row.source),object:objPin(row.object)}));}
 add("same_original_context",c.dependency_context_sha256===authority.dependency_context_sha256&&c.dependency_context_sha256==="2c87dd89badb94d93e0681687db9198bc707eb6f6614de8dc232b08fd6fe5a4c");
 const short=provider.module.split(".").at(-1)+".lean.txt";
 for(const [role,folder]of [["source","sources"],["audit","audits"]])add("accepted_text:"+role,eq(H(f["cases/run-52270398887/"+folder+"/"+short]),provider[role])&&eq(provider[role],pin(authority[role+"_origin"])));
 add("original_scope_exact",eq(H(f["cases/run-52270398887/ORIGINAL_SCOPE.json"]),c.original_scope_pin)&&eq(J("cases/run-52270398887/ORIGINAL_SCOPE.json"),c.original_scope)&&c.original_scope_pin.git_blob==="0b50aa427ac9a4215eab8025a418d9aaac4a37b7");
 add("three_stages_only",provider.saved_stage_records.length===3&&authority.original_stage_records.length===3&&stages.serialized_record_pins.length===3&&provider.accepted_record.stage_receipts.length===3);
 for(let i=0;i<3;i++){const saved=authority.original_stage_records[i],copy={...saved};delete copy.name;const current=provider.saved_stage_records[i];add("full_stage_no_name:"+i,eq(current,copy));const raw=JSON.stringify(norm(current),null,2).replace(/[^\x00-\x7f]/g,c=>"\\u"+c.charCodeAt(0).toString(16).padStart(4,"0"))+"\n";add("python_receipt:"+i,eq(H(raw),pin(stages.serialized_record_pins[i]))&&H(raw).sha256===provider.accepted_record.stage_receipts[i].sha256);add("strict_stage:"+i,current.status==="PASS"&&current.returncode===0&&!current.timed_out&&!current.interrupted&&!current.warning_seen&&current.failure===null);add("same_context:"+i,current.dependency_context_sha256===c.dependency_context_sha256);add("same_object_after:"+i,eq(current.object_hashes_after[provider.module],provider.object));add("unchanged_source:"+i,current.source_hashes_before[provider.module]===provider.source.sha256&&current.source_hashes_after[provider.module]===provider.source.sha256);}
 add("compile_output_fresh",provider.saved_stage_records[0].object_hashes_before[provider.module]===null);
 add("replay_audit_same_object_before",provider.saved_stage_records.slice(1).every(s=>eq(s.object_hashes_before[provider.module],provider.object)));
 for(const endpoint of provider.endpoints)add("allowed_axioms:"+endpoint,eq(provider.accepted_record.observed_axioms[endpoint],["Classical.choice","Quot.sound","propext"]));
 add("three_receipt_multipliers",f["receive_originals.py"].split("3 * len(verified)").length-1===2&&delta.receipt_count_invariant.batch_literal===3);
 add("single_archive_latch",c.archive_latch.requests===0&&c.archive_latch.maximum_requests===1&&c.archive_latch.owner==="Root95"&&c.archive_latch.state==="UNREQUESTED0"&&plan.original_download_limit===1&&plan.per_original_download_limit===1&&plan.automatic_retry===false);
 add("spent_log_parser_closed",c.original_terminal_latch==="CLOSED_SPENT1"&&c.saved_parser_latch==="CLOSED_SPENT1"&&eq(input.latches,{original_requests:1,parser_invocations:1,archive_requests:0,original_closed:true,parser_closed:true}));
 add("data_only_mutations",eq(plan.allowed_api_mutations,["git/blobs","git/trees","git/commits"])&&plan.forbidden_ref_mutation===true&&plan.native_processes===0&&plan.accepted_proof_replays===0);
 const artifact=J("ARTIFACT_METADATA.json").artifacts.find(x=>x.id===c.original.artifact_id);
 add("artifact_identity",c.original.artifact_id===18038643782&&artifact.name===c.original.artifact_name&&artifact.workflow_run.id===c.original.run_id&&artifact.workflow_run.head_sha===c.original.head&&!artifact.expired);
 add("zip_pin",c.original.zip_bytes===9166778&&artifact.size_in_bytes===c.original.zip_bytes&&artifact.digest==="sha256:"+c.original.zip_sha256&&c.original.zip_sha256==="af612fe640372c059d769d31fe3a804e68a00c137ace56013ff3dc896e0477f1");
 add("inner_pin",c.original.tar_bytes===9188053&&c.original.tar_sha256==="14ff27148ea085690857ccce8f82c258ac687f5d4fb02655b103f0ebfaa44fa8");
 add("exact_caps",c.limits.max_object_bytes===1840280&&c.limits.max_selected_total_bytes===5021278&&c.limits.max_zip_bytes===c.original.zip_bytes&&c.limits.max_tar_gzip_bytes===c.original.tar_bytes);
 add("portable_pool_not_advanced",inputAuth.old_module_count===124&&inputAuth.prospective_import_provider_count===125&&input.author_report.retention_performed===false);
 return {status:out.every(x=>x.pass)?"PASS":"FAIL",checks:out,total:out.length,failed:out.filter(x=>!x.pass).length,qualification:"Current independent receiver control only; no original, archive, native process or ref action."};
}
module.exports={run};

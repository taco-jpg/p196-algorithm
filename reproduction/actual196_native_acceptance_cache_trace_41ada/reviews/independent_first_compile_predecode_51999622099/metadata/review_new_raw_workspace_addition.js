function reviewCacheTraceRawWorkspaceAddition(R,prior,contract,H){
 "use strict";
 const checks=[],J=id=>JSON.parse(R[id].raw);
 const stable=x=>Array.isArray(x)?x.map(stable):x&&typeof x==="object"?Object.fromEntries(Object.keys(x).sort().map(k=>[k,stable(x[k])])):x;
 const eq=(id,a,b)=>checks.push({id,pass:JSON.stringify(stable(a))===JSON.stringify(stable(b)),actual:a===undefined?"[UNDEFINED]":a,expected:b===undefined?"[UNDEFINED]":b});
 const Q=J("binding_request.json"),I=J("raw_identity.json"),O=J("bounded_header_observation.json"),RC=J("raw_custody_commit.json"),QC=J("binding_request_commit.json"),RD=J("raw_custody_directory.json"),QD=J("binding_request_directory.json");
 const raw={bytes:352452,sha256:"fee4df5f68e30037ee05035e0072ee0a48b7f373ca6da0aaf1a789764d8a8ea9",git_blob:"3b9c0751c4d649df358ec241e401fdfe9e5da59a"};
 const keys=["source_commit","run_id","job_id","branch","workflow_path"];
 for(const k of keys){eq("new_request.prior_accepted_tuple."+k,Q[k],prior.actual[k]);eq("raw_identity.prior_accepted_tuple."+k,I[k],prior.actual[k]);}
 eq("new_request.attempt",Q.run_attempt,prior.actual.attempt);eq("raw_identity.attempt",I.attempt,prior.actual.attempt);
 eq("new_request.event",Q.event,prior.actual.event);eq("new_request.conclusion_unchanged",Q.provider_conclusion,prior.provider_conclusion);
 eq("new_request.prior_review_commit",Q.pre_intake_review_commit,"418860c04ff5151f9409325092bc1bfa20ec83e0");
 eq("raw_identity.prior_review_commit",I.pre_intake_independent_review.commit,Q.pre_intake_review_commit);
 eq("raw_identity.prior_review_pin",{bytes:I.pre_intake_independent_review.bytes,sha256:I.pre_intake_independent_review.sha256,git_blob:I.pre_intake_independent_review.git_blob},R["prior_pre_intake_review.json"].actual_pin);
 eq("new_request.raw_pin",Q.original_log,raw);eq("raw_identity.raw_pin",I.raw_log,raw);eq("observation.raw_pin",O.original_log,raw);
 eq("new_request.root_raw_row",Q.original_raw_publication.rows.find(x=>x.path==="original_job.log"),{path:"original_job.log",...raw});
 eq("root.raw_commit",RC.sha,Q.original_raw_publication.commit);eq("root.raw_commit.exact",RC.sha,"4f6d312fb2b46fe4ed6268cd7de2afb4bbd80164");
 eq("root.raw_tree",RC.tree.sha,Q.original_raw_publication.tree);
 eq("root.raw_tree.exact",RC.tree.sha,"c311c602b1506079c8ffed738edd3ea8a436b5ab");
 eq("observation.root_raw_commit",O.raw_custody_commit,RC.sha);
 eq("new_request.commit",QC.sha,"4df63084d5c3840207bb5337badcd85cc125253a");
 eq("new_request.tree",QC.tree.sha,"5601483d50aec37891ceea51e8fdd9f22a1824c2");
 eq("new_request.parent",QC.parents.map(x=>x.sha),[RC.sha]);
 eq("raw_custody.file_set",RD.map(x=>x.name).sort(),["original_job.log","original_log_identity.json"].sort());
 for(const r of Q.original_raw_publication.rows){const d=RD.find(x=>x.name===r.path);eq("raw_custody.path."+r.path,{git_blob:d?.sha,bytes:d?.size},{git_blob:r.git_blob,bytes:r.bytes});}
 eq("raw_identity.actual_blob_pin",Q.original_raw_publication.rows.find(x=>x.path==="original_log_identity.json"),{path:"original_log_identity.json",...R["raw_identity.json"].actual_pin});
 for(const name of ["binding_request.json","bounded_header_observation.json"]){const d=QD.find(x=>x.name===name),pin=R[name].actual_pin;eq("new_request.path."+name,{git_blob:d?.sha,bytes:d?.size},{git_blob:pin.git_blob,bytes:pin.bytes});}
 eq("new_ledger.request_calls",[Q.original_log_requests,Q.decoder_invocations,Q.original_artifact_reads],[1,0,0]);
 eq("new_ledger.request_closed",Q.original_intake_closed,true);
 eq("new_ledger.identity_calls",[I.original_requests,I.decoder_invocations,I.artifact_reads],[1,0,0]);
 eq("new_ledger.identity_closed",I.intake_closed,true);
 eq("new_ledger.identity_proof_status",I.proof_status,"NOT_PARSED_OR_INFERRED");
 eq("new_ledger.observation_decoder_zero",O.decoder_invocations,0);
 eq("new_ledger.no_payload_chunks_decoded",O.file_payload_chunks_decoded,0);
 eq("new_ledger.no_proof_inference",O.proof_status,"NOT_INFERRED");
 eq("new_ledger.original_byte_bound",Q.full_original_utf8_bytes_bound,contract.maximum_original_log_utf8_bytes);
 eq("new_ledger.raw_is_bounded",Number.isSafeInteger(raw.bytes)&&raw.bytes>0&&raw.bytes<=Q.full_original_utf8_bytes_bound,true);
 eq("new_decoder_binding.pin",{bytes:Q.decoder.bytes,sha256:Q.decoder.sha,git_blob:Q.decoder.blob},contract.decoder);
 eq("new_decoder_binding.function",Q.decoder_function,contract.decoder_function);
 eq("new_decoder_binding.contract",{bytes:Q.contract.bytes,sha256:Q.contract.sha,git_blob:Q.contract.blob},R["accepted_decoder_contract.json"].actual_pin);
 eq("new_decoder_binding.decoder_no_parse",Q.decoder.parse,false);
 eq("new_decoder_binding.file_bound",Q.maximum_file_bytes,contract.maximum_file_bytes);
 eq("new_decoder_binding.total_bound",Q.maximum_total_bytes,contract.maximum_total_bytes);
 eq("new_decoder_binding.chunk",Q.chunk_bytes,contract.chunk_bytes);
 eq("new_workspace.actual_vs_request",O.observed_workspace,Q.workspace);
 eq("new_workspace.actual_vs_accepted",O.observed_workspace,prior.expected_workspace);
 eq("new_workspace.actual_vs_contract",O.observed_workspace,contract.expected_future_workspace);
 eq("bounded_observation.count",O.headers_observed,2);eq("bounded_observation.rows",O.headers.length,2);
 eq("bounded_observation.only_two",O.only_two_header_JSON_objects_parsed,true);
 eq("bounded_observation.bound",O.maximum_header_utf8_bytes,8192);
 for(let index=0;index<O.headers.length;index++){
   const h=O.headers[index],lineBytes=H.utf8Bytes(h.line).length;
   eq("bounded_observation."+index+".kind",h.kind,h.frame.kind);
   eq("bounded_observation."+index+".line_within_bound",lineBytes<=O.maximum_header_utf8_bytes,true);
   eq("bounded_observation."+index+".offsets_integral",Number.isSafeInteger(h.start)&&Number.isSafeInteger(h.end)&&0<=h.start&&h.start<h.end&&h.end<raw.bytes,true);
   eq("bounded_observation."+index+".line_offsets",h.end-h.start,h.line.length);
   eq("bounded_observation."+index+".copied_frame_fidelity",h.line.replace(/^\d{4}-\d\d-\d\dT[\d:.]+Z /,""),JSON.stringify(h.frame));
 }
 eq("bounded_observation.ordered",O.headers[0].end<O.headers[1].start,true);
 const begin=O.headers[0].frame,file=O.headers[1].frame;
 eq("bounded_begin.kind",begin.kind,"OWNED_DIAGNOSTIC_BEGIN");eq("bounded_begin.schema",begin.schema,contract.protocol);
 for(const [k,v] of Object.entries({files_planned:23,chunk_bytes:contract.chunk_bytes,maximum_file_bytes:contract.maximum_file_bytes,maximum_total_bytes:contract.maximum_total_bytes,mode:"READ_ONLY_ORIGINAL_EXISTING_FILES",no_stage_success_inferred_from_presence_or_absence:true}))eq("bounded_begin."+k,begin[k],v);
 for(const k of ["checker_calls","compiler_calls","controls","git_writes","network_calls","proof_calls","queries","restoration_calls"])eq("bounded_begin.producer_only_counter."+k,begin[k],0);
 eq("bounded_first_file.kind",file.kind,"OWNED_FILE_BEGIN");eq("bounded_first_file.role",file.role,"coordinator_failure");
 eq("bounded_first_file.canonical_path",file.path,contract.fixed_roles.find(x=>x.role==="coordinator_failure").path);
 eq("bounded_first_file.observed_workspace_path",file.path,O.observed_workspace+"/"+contract.hosted_prefix+"/execution_evidence/failure.json");
 eq("bounded_first_file.status",file.status,"EXACT_RAW_BYTES");
 eq("bounded_first_file.declared_length",file.bytes,401);eq("bounded_first_file.declared_chunks",file.chunks,Math.ceil(file.bytes/contract.chunk_bytes));
 eq("bounded_first_file.declared_sha_format",/^[0-9a-f]{64}$/.test(file.sha256),true);
 const artifact=Q.original_artifact_metadata;
 eq("unread_artifact.run",artifact.workflow_run.id,prior.actual.run_id);
 eq("unread_artifact.head",artifact.workflow_run.head_sha,prior.actual.source_commit);
 eq("unread_artifact.branch",artifact.workflow_run.head_branch,prior.actual.branch);
 eq("unread_artifact.exact_id",artifact.id,17931754499);
 eq("unread_artifact.exact_bytes",artifact.size_in_bytes,3610589);
 eq("unread_artifact.exact_digest",artifact.digest,"sha256:0c4729123cccea5ad491d2101b746f883d6f8af19fe1468a0b84e09671303a34");
 return {schema:"p196-cache-trace-new-raw-workspace-addendum-comparisons-v1",checks:checks.length,passed:checks.filter(x=>x.pass).length,failed:checks.filter(x=>!x.pass).length,all_checks_pass:checks.every(x=>x.pass),records:checks,
 raw,workspace:O.observed_workspace,actual:prior.actual,declared_first_file:file,
 prior133_checks_adopted_without_reexecution:true,whole_original_payload_read_by_reviewer:false,whole_original_sha_adopted_from_root_identity:true,
 whole_original_payload_rehashed_by_reviewer:false,original_header_payload_parses_by_reviewer:0,only_published_bounded_header_copies_compared:2,
 producer_counters_not_treated_as_stage_compiler_counters:true,original_requests_by_reviewer:0,decoder_invocations_by_reviewer:0,artifact_reads_by_reviewer:0,proof_calls:0,
 original_intake_closed:true,original_log_requests:1,decoder_invocations:0,original_artifact_reads:0,failure_cause:null,compiler_outcome:null,proof_result_inferred:false};
}

function reviewConcrete21Postcustody(inputs){
 const {subject,expected,files}=inputs;
 const get=n=>files[n].value, pin=n=>files[n].pin;
 const b=get("binding.json"),q=get("review_request.json"),run=get("actual_run.json"),job=get("actual_job.json");
 const c=get("decoder_contract.json"),d=get("independent_decoder_review.json"),o=get("independent_operations_review.json");
 const intake=get("original_intake_contract.json"),obs=get("header_observation"),custody=get("raw_custody.json");
 const rows=get("scope_directory"),rawRows=get("raw_custody_directory"),commit=get("postcustody_commit"),rawCommit=get("raw_custody_commit"),sourceCommit=get("actual_source_commit");
 const checks=[];
 const eq=(id,actual,wanted)=>checks.push({id,pass:JSON.stringify(actual)===JSON.stringify(wanted),actual,expected:wanted});
 const ok=(id,value)=>eq(id,Boolean(value),true);
 const identity=(id,a,z)=>["bytes","sha256","git_blob"].forEach(k=>eq(id+"/"+k,a[k],z[k]));
 eq("subject/commit",commit.sha,subject.commit);eq("subject/tree",commit.tree.sha,subject.root_tree);eq("subject/sole_parent",commit.parents.map(x=>x.sha),[subject.parent]);
 eq("raw_custody/commit",rawCommit.sha,b.raw_custody_commit);eq("raw_custody/tree",rawCommit.tree.sha,b.raw_custody_tree);eq("raw_custody/preintake_parent",rawCommit.parents.map(x=>x.sha),[b.metadata_preintake]);
 eq("candidate/commit",sourceCommit.sha,b.actual.source_commit);eq("candidate/tree",sourceCommit.tree.sha,b.actual.source_tree);eq("candidate/sole_parent",sourceCommit.parents.map(x=>x.sha),[q.source_ops_commit]);
 for(const [key,v]of Object.entries({id:expected.actual.run_id,head_sha:expected.actual.source_commit,run_attempt:1,event:"push",status:"completed",conclusion:"failure",head_branch:b.actual.branch,path:b.actual.workflow_path}))eq("actual_run/"+key,run[key],v);
 for(const [key,v]of Object.entries({id:expected.actual.job_id,run_id:expected.actual.run_id,head_sha:expected.actual.source_commit,run_attempt:1,status:"completed",conclusion:"failure",head_branch:b.actual.branch}))eq("actual_job/"+key,job[key],v);
 eq("actual_run/repository",run.repository.full_name,"taco-jpg/p196-algorithm");eq("actual_job/name",job.name,"first-compile");
 eq("binding/source",b.actual.source_commit,expected.actual.source_commit);eq("binding/run",b.actual.run_id,run.id);eq("binding/job",b.actual.job_id,job.id);eq("binding/attempt",b.actual.run_attempt,1);eq("binding/event",b.actual.event,run.event);eq("binding/workflow",b.actual.workflow_path,run.path);eq("binding/branch",b.actual.branch,run.head_branch);
 for(const [k,v]of Object.entries(custody.actual))eq("custody/actual/"+k,b.actual[k],v);
 identity("binding/whole_original",b.whole_original,expected.original);
 identity("custody/whole_original",custody.original,b.whole_original);
 identity("headers/whole_original",obs.original,b.whole_original);
 for(const [name,list]of [["raw_custody",rawRows],["postcustody",rows]]){const row=list.find(x=>x.name==="original_job.log");eq(name+"/raw_blob_identity",row.sha,b.whole_original.git_blob);eq(name+"/raw_bytes",row.size,b.whole_original.bytes);}
 eq("custody/before_headers_status",custody.status,"COMPLETE_RAW_BEFORE_ANY_HEADER_OR_PAYLOAD");
 for(const [k,v]of Object.entries({original_requests:1,original_scope_closed:true,headers_observed:0,decoder_calls:0,archive_reads:0,semantic_payload_parses:0,full_kernel_acceptance:false}))eq("custody/ledger/"+k,custody[k],v);
 eq("custody/invocation",get("original_invocation.json"),custody.invocation);eq("custody/invocation_ordinal",custody.invocation.ordinal,1);eq("custody/invocation_job",custody.invocation.args.job_id,b.actual.job_id);eq("custody/no_retry",custody.invocation.no_retry,true);
 identity("request/binding",q.binding,pin("binding.json"));identity("request/observer",q.observer_source,pin("observer_source"));identity("binding/headers",b.header_observation,pin("header_observation"));
 identity("binding/operations_review",b.operations_review,pin("independent_operations_review.json"));identity("binding/decoder_review",b.decoder_review,pin("independent_decoder_review.json"));identity("binding/decoder_contract",b.decoder_contract,pin("decoder_contract.json"));
 eq("adopted/operations_subject",o.reviewed_commit,q.source_ops_commit);eq("adopted/decoder_subject",d.reviewed_commit,q.source_ops_commit);
 eq("adopted/operations_status",o.status,"PASS_CANDIDATE110_CONCRETE21_CHECKPOINT_HOSTED_FIRST_COMPILE_AND_OFFICIAL_PACKET");
 eq("adopted/decoder_status",d.status,"PASS_CANDIDATE110_CONCRETE21_CHECKPOINT_OWNED_COMPILE_AND_OFFICIAL_STDOUT_DECODER_SOURCE");
 eq("adopted/Root_commit",b.Root_source_adoption,q.source_ops_root);eq("adopted/peer_commit",b.independent_source_review,"af86cd4f28026fd4669525056c7dbeaaef8aede8");
 identity("current/decoder",b.decoder,c.decoder);identity("current/producer",b.producer,c.producer);
 eq("current/decoder_review_sha",d.decoder_sha256,b.decoder.sha256);eq("current/decoder_review_blob",d.decoder_git_blob,b.decoder.git_blob);eq("current/decoder_review_bytes",d.decoder_bytes,b.decoder.bytes);
 eq("current/decoder_function",b.decoder.function_name,c.function_name);eq("current/accepted_function",d.decoder_function,c.function_name);
 eq("current/contract_sha",d.contract_sha256,pin("decoder_contract.json").sha256);eq("current/intake_sha",d.original_intake_contract_sha256,pin("original_intake_contract.json").sha256);
 identity("current/intake_decoder",intake.decoder,b.decoder);eq("current/roles",c.role_count,37);eq("current/accepted_roles",d.decoder_roles,c.role_count);eq("current/intake_roles",intake.role_count,c.role_count);
 eq("current/plan_pins",d.plan_sha256,o.plan_sha256);eq("current/manifest_pins",d.source_manifest_sha256,o.source_manifest_sha256);
 for(const [k,v]of Object.entries({maximum_original_utf8_bytes:67108864,maximum_file_bytes:4194304,maximum_total_bytes:16777216,chunk_bytes:3072})){eq("limits/contract/"+k,c[k],v);eq("limits/intake/"+k,intake[k],v);}
 eq("headers/count",obs.header_count,2);eq("headers/array_length",obs.headers.length,2);eq("headers/status",obs.status,"TWO_METADATA_HEADERS_ONLY");eq("headers/max_each",obs.maximum_header_bytes_each,8192);
 eq("headers/byte_sum",obs.headers.reduce((n,x)=>n+x.utf8_bytes,0),obs.selected_utf8_bytes);eq("headers/exact_bytes",obs.headers.map(x=>x.utf8_bytes),[487,383]);ok("headers/bounds",obs.headers.every(x=>Number.isInteger(x.utf8_bytes)&&x.utf8_bytes<=8192)&&obs.selected_utf8_bytes<=16384);
 ok("headers/line_order",obs.headers[0].line<obs.headers[1].line);eq("headers/first_kind",obs.headers[0].value.kind,"OWNED_DIAGNOSTIC_BEGIN");eq("headers/second_kind",obs.headers[1].value.kind,"OWNED_FILE_BEGIN");eq("headers/first_role",obs.headers[1].value.role,c.roles[0].role);
 const begin=obs.headers[0].value, first=obs.headers[1].value;
 eq("headers/protocol",begin.schema,c.protocol);eq("headers/planned_roles",begin.files_planned,c.role_count);eq("headers/file_bound",begin.maximum_file_bytes,c.maximum_file_bytes);eq("headers/total_bound",begin.maximum_total_bytes,c.maximum_total_bytes);eq("headers/chunk_bound",begin.chunk_bytes,c.chunk_bytes);
 eq("headers/read_only_mode",begin.mode,"READ_ONLY_ORIGINAL_EXISTING_FILES");eq("headers/no_success_inference",begin.no_stage_success_inferred_from_presence_or_absence,true);
 for(const k of ["checker_calls","compiler_calls","controls","git_writes","network_calls","proof_calls","queries","restoration_calls"])eq("headers/producer_counter/"+k,begin[k],0);
 eq("headers/workspace_path",first.path,b.actual.workspace+"/"+c.package+"/execution_evidence/failure.json");eq("headers/workspace_expected",b.actual.workspace,c.configured_expected_provider_workspace);
 eq("headers/export_status",first.status,"EXACT_RAW_BYTES");ok("headers/metadata_only_shape",obs.headers.every(x=>!Object.hasOwn(x.value,"data_base64")));
 for(const k of ["chunk_payloads_read","semantic_payload_parses","decoder_calls"])eq("headers/zero_payload/"+k,obs[k],0);
 const observer=files.observer_source.raw;
 ok("observer/hash_before_split",observer.indexOf("actual=H.describe(raw)")<observer.indexOf('raw.split("\\n")'));
 ok("observer/whole_pin_before_split",observer.indexOf('throw Error("Whole raw identity")')<observer.indexOf('raw.split("\\n")'));
 ok("observer/line_bound_before_JSON",observer.indexOf('throw Error("Per-header bound")')<observer.indexOf("JSON.parse"));
 ok("observer/combined_bound_before_JSON",observer.indexOf('throw Error("Combined header bound")')<observer.indexOf("JSON.parse"));
 ok("observer/chunk_rejection",observer.includes('line.includes("data_base64")')&&observer.includes('throw Error("Chunk payload prohibited")'));
 ok("observer/two_header_stop",observer.includes("if(out.length===2)break"));
 ok("observer/key_order_independent",observer.includes('/"kind"\\s*:\\s*"OWNED_DIAGNOSTIC_BEGIN"/'));
 for(const[k,v]of Object.entries({header_count:2,header_bytes:870,maximum_header_bytes_each:8192,chunk_payloads_read:0,original_requests:1,raw_bodies:1,original_scope_closed:true,archive_body_requests:0,decoder_invocations:0,decoder_limit:1,compiler_status:"UNKNOWN",full_kernel_acceptance:false,P196:"UNRESOLVED"}))eq("current_binding/"+k,b[k],v);
 eq("selector_history/resolved",get("prepublication_selector_incident.json").resolved,true);eq("selector_history/source_changed",get("prepublication_selector_incident.json").source_changed,false);eq("selector_history/mutations",get("prepublication_selector_incident.json").mutation_calls,0);
 const current={
 status:"PASS_CONCRETE21_FIRST_COMPILE_ACTUAL_POSTCUSTODY_BINDING",
 actual_source_commit:b.actual.source_commit,actual_run_id:b.actual.run_id,actual_job_id:b.actual.job_id,actual_attempt:b.actual.run_attempt,actual_event:b.actual.event,
 actual_workflow_path:b.actual.workflow_path,actual_workspace:b.actual.workspace,
 raw_log_bytes:b.whole_original.bytes,raw_log_sha256:b.whole_original.sha256,raw_log_git_blob:b.whole_original.git_blob,
 decoder_sha256:b.decoder.sha256,decoder_function:b.decoder.function_name,original_scope_closed:b.original_scope_closed,original_requests:b.original_requests,
 decoder_invocations:b.decoder_invocations,archive_body_requests:b.archive_body_requests,whole_raw_preserved_before_headers:true,bounded_headers_only:true,
 maximum_header_bytes_each:obs.maximum_header_bytes_each,proof_acceptance:false
 };
 eq("request/required_field_count",Object.keys(q.required_fields).length,21);
 for(const[k,v]of Object.entries(q.required_fields))eq("consumer/"+k,current[k],v);
 return {schema:"p196-independent-concrete21-current-postcustody-comparisons-v1",checks,passed:checks.filter(x=>x.pass).length,failed:checks.filter(x=>!x.pass),current_fields:current,source_comparisons_replayed:0,observer_invocations:0,decoder_invocations:0,original_requests:0,raw_payload_reads:0,whole_raw_hash_recomputed:false};
}

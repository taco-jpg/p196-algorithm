function reviewFocusedMaterialization1SavedMetadata(x) {
 const checks=[];
 const add=(name,pass,observed=null,expected=null)=>checks.push({name,pass:!!pass,observed,expected});
 const eq=(name,a,b)=>add(name,JSON.stringify(a)===JSON.stringify(b),a,b);
 const a=x.manifest.actual;
 for(const k of Object.keys(a))eq("custody_vs_preintake/"+k,a[k],x.preintake.actual[k]);
 eq("candidate/sha",x.commit.sha,a.source_commit);
 eq("candidate/tree",x.commit.tree.sha,a.source_tree);
 eq("candidate/sole_parent",x.commit.parents.map(p=>p.sha),[a.operations_parent]);
 eq("Root_source_authority/current_commit",x.ops.reviewed_commit,a.operations_parent);
 eq("Root_decoder_authority/current_commit",x.decoderPeer.reviewed_commit,a.operations_parent);
 eq("Root_source_authority/reviewer",x.ops.reviewer,"/root");
 eq("Root_source_authority/current_checks",x.ops.independent_current_checks,459);
 eq("Root_source_authority/plan",x.ops.plan_sha256,x.pins.plan.sha256);
 eq("Root_decoder_authority/plan",x.decoderPeer.plan_sha256,x.pins.plan.sha256);
 eq("Root_decoder_authority/contract",x.decoderPeer.contract_sha256,x.pins.contract.sha256);
 eq("Root_decoder_authority/intake",x.decoderPeer.original_intake_contract_sha256,x.pins.intake.sha256);
 eq("Root_decoder_authority/stdout",x.decoderPeer.stdout_export_contract_sha256,x.pins.stdout.sha256);
 for(const [field,key]of [["decoder_sha256","sha256"],["decoder_bytes","bytes"],["decoder_git_blob","git_blob"]])
   eq("Root_decoder_authority/"+field,x.decoderPeer[field],x.pins.decoder[key]);
 eq("Root_decoder_authority/function",x.decoderPeer.decoder_function_name,x.contract.function_name);
 eq("Root_source_authority/branch",x.ops.branch,a.branch);
 eq("Root_source_authority/workflow",x.ops.workflow_path,a.workflow_path);
 eq("plan/branch",x.plan.branch,a.branch);
 eq("plan/workflow",x.plan.workflow_path,a.workflow_path);
 eq("contract/module",x.contract.scope.module,x.ops.module);
 eq("contract/source_bytes",x.contract.scope.source.bytes,x.ops.source_bytes);
 eq("contract/source_sha",x.contract.scope.source.sha256,x.ops.source_sha256);
 eq("contract/source_git",x.contract.scope.source.git_blob,x.ops.source_git_blob);
 eq("contract/role_count",x.contract.role_count,37);
 eq("whole_identity/status",x.whole.status,"EXACT_WHOLE_SAVED_UTF8_VERIFIED_BEFORE_ANY_HEADER_PARSE");
 for(const k of ["bytes","sha256","git_blob"])eq("whole_identity/"+k,x.whole[k],x.manifest.original[k]);
 eq("whole_identity/observations_prior",x.whole.observer_calls_at_identity_gate,0);
 eq("whole_identity/parse_prior",x.whole.payload_or_header_parses_at_identity_gate,0);
 add("whole_identity/within_full_log_cap",x.whole.bytes<=x.contract.maximum_original_utf8_bytes);
 eq("custody/provider_requests",x.manifest.provider_original_requests,1);
 eq("custody/decoder_before_gate",x.manifest.decoder_invocations,0);
 eq("custody/archive",x.manifest.archive_requests,0);
 eq("old_actual_scope/permanently_closed",x.contract.prior_actual_scope.permanently_closed,true);
 add("old_actual_scope/distinct_run",x.contract.prior_actual_scope.actual.run_id!==a.run_id);
 eq("scope/maximum_headers",x.intake.bounded_predecoder_metadata_gate.maximum_headers,2);
 eq("scope/header_byte_cap",x.intake.bounded_predecoder_metadata_gate.maximum_header_bytes_each,8192);
 eq("scope/order_independent",x.intake.bounded_predecoder_metadata_gate.kind_key_order_independent,true);
 eq("observer/status",x.observation.status,"PASS_TWO_METADATA_HEADERS_ONLY");
 eq("observer/invocations",x.observerCalls,1);
 eq("observer/selected_headers",x.observation.observations.length,2);
 eq("observer/payload_chunks",x.observation.payload_chunks_parsed,0);
 eq("observer/remaining_headers",x.observation.remaining_headers_parsed,0);
 eq("observer/terminal_records",x.observation.terminal_records_parsed,0);
 eq("observer/original_requests",x.observation.original_requests_by_reviewer,0);
 eq("observer/decoder_calls",x.observation.decoder_calls,0);
 for(const h of x.observation.observations)add("bounded_header/"+h.ordinal,h.json_utf8_bytes<=8192);
 const first=x.observation.observations[0]?.header,second=x.observation.observations[1]?.header;
 eq("first_header/exact_keys",Object.keys(first||{}).sort(),
   [...Object.keys(x.boundary.scope.first_required_fields),"kind"].sort());
 eq("second_header/role",second?.role,"coordinator_failure");
 eq("second_header/kind",second?.kind,"OWNED_FILE_BEGIN");
 eq("second_header/exact_keys",Object.keys(second||{}).sort(),
   ["bytes","chunks","kind","path","role","sha256","status"]);
 eq("second_header/status",second?.status,"EXACT_RAW_BYTES");
 add("second_header/length_integer",Number.isSafeInteger(second?.bytes)&&second.bytes>=0&&second.bytes<=4194304);
 eq("second_header/chunk_count",second?.chunks,Math.ceil(second.bytes/3072));
 add("second_header/payload_digest_shape",/^[0-9a-f]{64}$/.test(second?.sha256));
 const suffix="/"+x.contract.package+"/execution_evidence/failure.json";
 add("second_header/owned_suffix",second.path.endsWith(suffix));
 const observedWorkspace=second.path.slice(0,-suffix.length);
 eq("observed_workspace",observedWorkspace,x.contract.configured_expected_provider_workspace);
 const failed=checks.filter(c=>!c.pass);
 return {schema:"p196.focused385.materialization_repair1.current_saved_metadata_checks.v1",
 status:failed.length?"FAIL":"PASS_CURRENT_METADATA_AND_TWO_HEADER_BINDING",
 passed:checks.length-failed.length,failed:failed.length,checks,observed_workspace:observedWorkspace,
 adopted_bounded_observer_checks:x.observation.checks.length,old_source_checks_replayed:0,
 payloads_inspected:0,original_requests:0,decoder_calls:0,subject_calls:0};
}

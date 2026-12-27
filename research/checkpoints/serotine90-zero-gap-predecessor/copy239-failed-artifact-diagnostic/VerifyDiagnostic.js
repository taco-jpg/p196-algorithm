function verifyCopy239FailureDiagnostic(input,U) {
  const checks=[];
  const eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
  const identity=x=>U.rawIdentity(U.utf8Encode(x,U.LIMITS.logical_record_bytes));
  function check(name,pass){checks.push({name,pass:!!pass});if(!pass)throw Error(name);}
  check("input_schema",input.schema==="p196-copy239-diagnostic-focused-input-v1");
  const files=input.inverse.files;
  check("five_complete_runtime_pairs",files.length===5&&input.inverse.pairs===5);
  for(const f of files){
    check("whole_pair_hashes_"+f.path.split("/").pop(),eq(identity(f.before.raw),f.before.identity)&&eq(identity(f.after.raw),f.after.identity));
    let s=f.before.raw;for(const x of f.stages){if(s.slice(x.offset,x.offset+x.before.length)!==x.before)throw Error("span");s=s.slice(0,x.offset)+x.after+s.slice(x.offset+x.before.length);}
    let r=f.after.raw;for(const x of [...f.stages].reverse()){if(r.slice(x.offset,x.offset+x.after.length)!==x.after)throw Error("reverse span");r=r.slice(0,x.offset)+x.before+r.slice(x.offset+x.after.length);}
    check("complete_inverse_"+f.path.split("/").pop(),s===f.after.raw&&r===f.before.raw);
  }
  const get=n=>files.find(f=>f.path.endsWith("/"+n)).after.raw;
  const code=get("diagnostic_exporter.py"),helper=get("helpers/copy_support.py"),workflow=get("workflow.inactive.yml");
  const spec=JSON.parse(get("diagnostic-spec.json")),activation=JSON.parse(get("activation.json"));
  check("controller_frozen",identity(code).computed_git_blob==="4c36b2bba58a5a4451591af45276fa950da2ed38");
  check("scope_frozen",identity(get("diagnostic-spec.json")).computed_git_blob==="dc5062e23e5bdeca540617211a269c0de2d4299b");
  check("helper_is_literal9edb",identity(helper).computed_git_blob==="9edbaf5fe82bc67edf26b6324fb9e1f82bb1794a");
  check("helper_never_runs_its_main",code.includes('spec_from_file_location("p196_copy239_diagnostic_support", path)')&&helper.includes('if __name__ == "__main__":'));
  check("helper_identity_before_exec",code.indexOf('if actual != HELPER:')<code.indexOf('exec(compile(raw, str(path), "exec"), module.__dict__)'));
  check("only_bounded_inherited_routes",!/\bself\.(?:primary|walk|current_job|copy_leaf|delete_owned|room)\s*\(/.test(code));
  check("no_historical_native_process_command",!/\b(?:lake|leanchecker|git push|git update-ref|download_workflow_artifact)\b/.test(code)&&!code.includes('/actions/jobs/'));
  check("two_explicit_API_calls",code.split('self.api(').length-1===2);
  check("one_explicit_storage_open",code.split('self.opener.open(').length-1===1);
  check("all_request_counters_one",eq(spec.request_policy,{original_attempt_jobs:1,failed_copy_artifact_endpoint:1,failed_copy_storage_transfer:1,retries:0,range_requests:0}));
  check("counter_before_open",helper.indexOf('self.counted(counter)')<helper.indexOf('response = self.opener.open(request')&&helper.includes('self.counts[name] == 0'));
  check("fresh_terminal_job_before_archive",code.indexOf('session.authenticate_failed_job()')<code.indexOf('archive = session.acquire_failed_artifact()'));
  check("exact_old_job_head_attempt",spec.failed_copy.run_id===52063155388&&spec.failed_copy.job_id===160980630104&&spec.failed_copy.attempt===1&&spec.failed_copy.source_commit==="09611c0f147f6101d21ac1796c6f7911b26f99ee");
  check("actual_attempt_endpoint",spec.failed_copy.attempt_jobs_endpoint==="https://api.github.com/repos/taco-jpg/p196-algorithm/actions/runs/52063155388/attempts/1/jobs?per_page=100");
  check("requires_original_terminal_failure",code.includes('job.get("status") == "completed" and job.get("conclusion") == "failure"')&&code.includes('job.get("head_sha") == p["source_commit"]'));
  check("sole_new_artifact_exact",spec.failed_copy.artifact.id===17956384046&&spec.failed_copy.artifact.bytes===85112&&spec.failed_copy.artifact.sha256==="47e25d21df18b23ca1feed1df7218913be045c7287a66c17d42b059f25a5ce71");
  check("sole_archive_endpoint",spec.failed_copy.artifact.archive_endpoint==="https://api.github.com/repos/taco-jpg/p196-algorithm/actions/artifacts/17956384046/zip");
  check("no_log_or_other_archive_endpoint",!code.includes('/logs')&&!code.includes('/17951910982/')&&!code.includes('/17955152834/'));
  check("inactive_clearance_fails_before_network",activation.active===false&&activation.artifact_intake_clearance===null&&code.indexOf('session.actual = preflight(')<code.indexOf('session.authenticate_failed_job()'));
  check("held_bytes_block_acquisition",code.includes('clearance.get("held_body_disposition") == "NO_MATERIALIZED_BYTES_AVAILABLE"'));
  check("API_auth_only_fixed_origin",helper.includes('parsed.netloc == "api.github.com"')&&helper.includes('"Authorization": "Bearer " + self.token'));
  check("redirects_not_auto_followed",helper.includes('class NoRedirect(urllib.request.HTTPRedirectHandler):')&&helper.includes('self.opener = urllib.request.build_opener(NoRedirect())'));
  const storage=code.slice(code.indexOf('request = urllib.request.Request(location'),code.indexOf('part = self.out / "original/UNVERIFIED-failed-copy.zip"'));
  check("token_free_storage_request",!storage.includes('Authorization')&&!storage.includes('self.token')&&storage.includes('"Accept-Encoding":"identity"'));
  check("HTTPS_storage_allowlist",code.includes('u.scheme == "https" and u.username is None and u.password is None')&&code.includes('u.port in (None, 443)')&&code.includes('host.endswith(".blob.core.windows.net")'));
  check("no_redirect_location_in_outputs",!/(?:record|event|console_line|print)\([^\n]*\blocation\b/.test(code));
  check("sanitized_transport_exceptions",helper.includes('raise Rejected("GitHub API transport failed; no retry") from None')&&code.includes('raise H.Rejected("Storage transfer failed; no retry") from None'));
  check("strict_whole_transfer_size_and_sha",code.includes('int(length) == original["bytes"]')&&code.includes('total == original["bytes"] and sha.hexdigest() == original["sha256"]'));
  check("partial_file_is_retained",code.includes('original/UNVERIFIED-failed-copy.zip')&&!/\.(?:unlink|rmdir)\(/.test(code)&&!code.includes("shutil.rmtree"));
  check("whole_archive_rename_only_after_auth",code.indexOf('"Failed-copy whole ZIP identity mismatch"')<code.indexOf('os.rename(part, path)'));
  check("whole_archive_readback_identity",code.includes('require(H.same_pin(self.archive_record, original), "Whole archive readback changed")'));
  check("seven_regular_members",spec.failed_copy.artifact.regular_files===7&&spec.limits.zip_entries===7&&code.includes('and all(not item.is_dir() for item in members.values())'));
  check("bounded_ZIP_sizes",spec.limits.archive_bytes===85112&&spec.limits.zip_central_bytes===16384&&spec.limits.zip_total_uncompressed_bytes===262144&&spec.limits.zip_member_bytes===131072);
  check("bounded_ZIP_expansion",spec.limits.zip_expansion_ratio===128&&helper.includes('"ZIP expansion exceeds bound"'));
  check("safe_ZIP_paths_duplicates_types",helper.includes('"Unsafe member path component"')&&helper.includes('"Duplicate or truncated ZIP member"')&&helper.includes('"Special ZIP member"'));
  check("local_central_header_and_name_checks",helper.includes('"Local/central ZIP header mismatch"')&&helper.includes('"Local/central ZIP name mismatch"'));
  check("EOCD_bounds_and_no_overlap",helper.includes('"Ambiguous or missing ZIP EOCD"')&&helper.includes('"Overlapping ZIP members"')&&helper.includes('"Multidisk ZIP"'));
  check("each_original_member_length_CRC",code.includes('total == item.file_size and crc & 0xffffffff == item.CRC')&&code.includes('self.raw_record(relative, raw)'));
  check("all_original_files_kept_before_binding_parse",code.indexOf('self.original_files[name] =')<code.indexOf('custody = H.parse_json(raw)'));
  check("no_assumed_binding_hash_or_member_names",spec.failed_copy.original_error===null&&spec.failed_copy.original_request_counts===null&&spec.failed_copy.original_member_names===null);
  check("original_actual_NULL_is_preserved",code.includes('actual = custody.get("actual")')&&code.includes('if actual is not None:'));
  check("original_error_and_counts_are_literal",code.includes('"request_counts":custody["request_counts"]')&&code.includes('"error":custody.get("error")')&&code.includes('"qualification":"LITERAL_ORIGINAL_FIELDS_NO_CAUSE_INFERRED"'));
  check("whole_archive_unchanged_during_extract",code.includes('before.st_dev,before.st_ino,before.st_size,before.st_mtime_ns,before.st_ctime_ns')&&code.includes('"Authenticated ZIP changed during recovery"'));
  check("base64_chunks_offsets_and_identity",code.includes('"COPY239_DIAGNOSTIC_RAW_BEGIN"')&&code.includes('"COPY239_DIAGNOSTIC_RAW_CHUNK"')&&code.includes('"COPY239_DIAGNOSTIC_RAW_COMPLETE"')&&code.includes('"offset":off')&&code.includes('base64.b64encode(part).decode("ascii")'));
  check("16KiB_raw_and_1MiB_console_caps",spec.limits.console_raw_chunk_bytes===16384&&spec.limits.console_total_bytes===1048576&&helper.includes('"Console budget exhausted; complete files remain retained"'));
  check("wholeZIP_all_originals_and_custody_exported",code.includes('p.startswith("original/")')&&code.includes('selected.append("output-custody.json")'));
  check("result_then_custody_before_console",code.indexOf('self.record("diagnostic-result.json", result)')<code.indexOf('self.record("output-custody.json", custody)')&&code.indexOf('self.record("output-custody.json", custody)')<code.indexOf('for relative in selected:'));
  check("unconditional_failure_finalization",code.includes('complete = session.finish_diagnostic(error)')&&code.indexOf('except BaseException as problem:')<code.indexOf('complete = session.finish_diagnostic(error)'));
  check("local_final_scan_is_bounded",spec.limits.output_total_bytes===1048576&&spec.limits.retained_files===64&&code.includes('Final custody hashes at most the fixed small local-output cap, even after TERM.'));
  check("console_completeness_not_fabricated",code.includes('COMPLETENESS_IS_ESTABLISHED_ONLY_BY_COMPLETE_CONSOLE_FRAMES')&&code.includes('Diagnostic final export incomplete; retained output must be inspected.'));
  check("work120_HTTP15_hard180",spec.limits.work_wall_seconds===120&&spec.limits.http_timeout_seconds===15&&spec.limits.os_term_seconds+spec.limits.os_kill_after_seconds===180);
  check("workflow_hard_timeout_and_always_upload",workflow.includes('timeout --signal=TERM --kill-after=10s 170s')&&workflow.includes('if: always()')&&workflow.includes('include-hidden-files: true')&&workflow.includes('timeout-minutes: 10'));
  check("read_only_workflow_permissions",workflow.includes('contents: read')&&workflow.includes('actions: read')&&!workflow.includes('contents: write')&&!workflow.includes('actions: write'));
  check("workflow_immutable_three_pins",workflow.includes(identity(code).sha256)&&workflow.includes(identity(get("diagnostic-spec.json")).sha256)&&workflow.includes(identity(helper).sha256));
  check("workflow_syntax_preflight_before_intake",workflow.indexOf("python3 -m py_compile")<workflow.indexOf("timeout --signal=TERM"));
  check("activation_exact_source_pins",eq(activation.controller,identity(code))&&eq(activation.spec,identity(get("diagnostic-spec.json")))&&eq(activation.workflow,identity(workflow)));
  check("future_authority_NULL",["base_commit","source_review_git_blob","artifact_intake_clearance","future_source_commit","future_run_id","future_job_id","future_attempt"].every(k=>activation[k]===null));
  check("exact_two_path_activation_guard",code.includes('"Activation must change exactly two paths"')&&code.includes('spec["workflow"]["packet"]+"/activation.json"'));
  const sourceSpec=JSON.parse(input.original_spec.raw),sourceActivation=JSON.parse(input.original_activation.raw);
  const d=input.static_binding_diagnosis;
  check("original_log_hash",identity(input.original_log.raw).computed_git_blob==="376da65646a14a90ddd9e4385c3cf885fbbf1b55");
  check("log_has_no_raw_failure_export",!input.original_log.raw.includes("HISTORICAL239_RAW_BEGIN")&&input.original_log.raw.includes("Historical239 copy failed; retained output is diagnostic only."));
  check("static_task_mismatch_exact",sourceSpec.task.name===d.expected_logical_task&&sourceActivation.primary_clearance.task===d.actual_activation_primary_clearance_task&&d.expected_logical_task!==d.actual_activation_primary_clearance_task);
  check("static_guard_precedes_primary_request",helper.indexOf('clearance["task"] == self.spec["task"]["name"]')<helper.indexOf('raw = self.api(original["metadata_endpoint"]'));
  check("static_diagnosis_not_observed_counters",d.observed_original_error===null&&d.observed_original_request_counts===null&&d.status==="STATIC_CONDITIONAL_DEFECT_ORIGINAL_COUNTERS_UNRECOVERED");
  check("future_logging_only_separate",input.logging_proposal.includes("This is an observability proposal, not a repair")&&input.logging_proposal.includes("ordinary work deadline")&&d.frozen_controller_changed===false&&d.frozen_spec_changed===false);
  check("no_native_provider_ref_or_old_suite_run",eq(input.actions,{provider:0,native:0,ref:0})&&input.old_suite_reexecutions===0);
  return {schema:"p196-copy239-diagnostic-focused-checks-v1",status:"PASS_SOURCE_ONLY_NO_INTAKE",
    checks_passed:checks.length,checks_failed:0,actual_original_error:null,actual_original_request_counts:null,
    native_or_python_execution:false,provider_requests:0,ref_actions:0,checks};
}

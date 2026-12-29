function verifyTransport02(files,H) {
  const observations=[];
  function check(id,ok,detail){observations.push({id,pass:!!ok,detail});}
  function parse(path){return JSON.parse(files[path]);}
  function same(a,b){return H.canon(a)===H.canon(b);}
  function once(text,old,next){if(text.split(old).length!==2)throw Error("Nonunique delta preimage");return text.replace(old,next);}
  function method(text,name){const start=text.indexOf("    def "+name+"(");if(start<0)throw Error(name);const end=text.indexOf("\n    def ",start+5);return text.slice(start,end<0?text.length:end);}
  function parent(obj,path){let p=obj;for(const k of path.slice(0,-1))p=p[k];return p;}
  function metadataPatch(obj,ops,orders,reverse=false){
    const out=JSON.parse(JSON.stringify(obj));
    for(const op of reverse?[...ops].reverse():ops){
      const p=parent(out,op.path),k=op.path.at(-1),pre=reverse?"after":"before",post=reverse?"before":"after";
      if(Object.prototype.hasOwnProperty.call(p,k)!==op[pre+"_present"]||(op[pre+"_present"]&&!same(p[k],op[pre])))throw Error("Metadata preimage "+op.path.join("."));
      if(op[post+"_present"])p[k]=JSON.parse(JSON.stringify(op[post]));else delete p[k];
    }
    for(const op of orders){let p=out;for(const k of op.path)p=p[k];const keys=op[reverse?"before_order":"after_order"];
      if([...keys].sort().join("\0")!==Object.keys(p).sort().join("\0"))throw Error("Metadata order");
      const entries=keys.map(k=>[k,p[k]]);for(const k of Object.keys(p))delete p[k];for(const [k,v]of entries)p[k]=v;
    }
    return JSON.stringify(out,null,2)+"\n";
  }
  const r=files["HOSTED_RUNNER.py"],b=files["reference/baseline231diag1/HOSTED_RUNNER.py"];
  const w=files["HOSTED_WORKFLOW.yml.txt"],bw=files["reference/baseline231diag1/HOSTED_WORKFLOW.yml.txt"];
  const d=parse("EXACT_TRANSPORT_DELTA.json"),t=parse("ACTIVATION.TEMPLATE.json"),i=parse("INPUT_BINDINGS.json");
  const bt=parse("reference/baseline231diag1/ACTIVATION.TEMPLATE.json"),bi=parse("reference/baseline231diag1/INPUT_BINDINGS.json");
  const policy=parse("DIAGNOSTIC_POLICY.json"),retry=parse("HTTP_OPENING_RETRY_POLICY.json"),failure=parse("ORIGINAL_DIAGNOSTIC_FAILURE.json");
  const account=parse("CURRENT_PREPARATION_ACCOUNTING.json"),baseAccount=parse("reference/baseline231diag1/CURRENT_PREPARATION_ACCOUNTING.json");
  let forward=b;for(const g of d.runner.groups)forward=once(forward,g.before,g.after);
  let inverse=r;for(const g of [...d.runner.groups].reverse())inverse=once(inverse,g.after,g.before);
  check("runner_two_groups",d.runner.groups.length===2);
  check("runner_complete_forward",forward===r);
  check("runner_complete_inverse",inverse===b);
  check("runner_pin",same(H.fingerprint(r),d.runner.current));
  check("runner_baseline_pin",same(H.fingerprint(b),d.runner.baseline));
  check("workflow_exact_two_runner_hashes",bw.split(d.workflow.exact_change.old_runner_sha256).length===3);
  check("workflow_forward",bw.split(d.workflow.exact_change.old_runner_sha256).join(d.workflow.exact_change.new_runner_sha256)===w);
  check("workflow_inverse",w.split(d.workflow.exact_change.new_runner_sha256).join(d.workflow.exact_change.old_runner_sha256)===bw);
  check("workflow_pin",same(H.fingerprint(w),d.workflow.after));
  for(const g of d.metadata.groups){
    const old=files["reference/baseline231diag1/"+g.path],now=files[g.path];
    check("metadata_forward:"+g.path,metadataPatch(JSON.parse(old),g.operations,g.object_order_groups)===now);
    check("metadata_inverse:"+g.path,metadataPatch(JSON.parse(now),g.operations,g.object_order_groups,true)===old);
    check("metadata_current_pin:"+g.path,same(H.fingerprint(now),g.current));
    check("metadata_baseline_pin:"+g.path,same(H.fingerprint(old),g.baseline));
  }
  for(const name of ["__init__","save","remaining","check_lease","native_environment","stop_group","stage","fetch_source","restore_providers","capture_diagnostic_marker","execute","finalize"]){
    check("protected_method:"+name,method(r,name)===method(b,name));
  }
  const dl=method(r,"download"),oldDl=method(b,"download");
  const stream='                row["resolved_url"] = response.geturl()\n';
  check("body_stream_and_terminal_save_exact",dl.slice(dl.indexOf(stream))===oldDl.slice(oldDl.indexOf(stream)));
  check("request_destination_setup_exact",dl.slice(0,dl.indexOf("        try:\n"))===oldDl.slice(0,oldDl.indexOf("        try:\n")));
  check("same_request_header",dl.includes('request = urllib.request.Request(url, headers={"User-Agent": "P196-pinned-public-verification"})'));
  check("four_opening_attempts",dl.includes("for attempt in range(1, 5):"));
  check("exact_status_allowlist",dl.includes("if error.code not in (429, 502, 503, 504) or attempt == 4:"));
  check("http_opening_catch_only",dl.includes("except urllib.error.HTTPError as error:")&&!dl.includes("except Exception")&&!dl.includes("except BaseException"));
  check("response_return_break_before_stream",dl.indexOf('with response, destination.open("xb")')>dl.indexOf('attempt_row.update({"status": "OPENED"')&&dl.includes('                    break\n            require(response is not None'));
  check("deadline_from_download_begin",dl.includes("opening_deadline = begin + 120 * 10**9"));
  check("remaining_budget_retains_reserve",dl.includes("self.remaining() - FINAL_RESERVE_NS"));
  check("lease_budget_retains_reserve",dl.includes('self.activation["task"]["expiresAt"] * 10**6 -\n                           time.time_ns() - FINAL_RESERVE_NS'));
  check("before_open_lease_check",dl.includes("for attempt in range(1, 5):\n                self.check_lease()"));
  check("socket_open_timeout_bounded",dl.includes("request, timeout=min(60, available / 10**9)"));
  check("strict_more_than_five_second_open_budget",dl.includes("require(available > 5 * 10**9"));
  check("retry_after_bounded",dl.includes('require(len(retry_after) <= 256, "Retry-After header exceeds bound")'));
  check("retry_after_numeric_or_date",dl.includes('re.fullmatch(r"[0-9]+", retry_after)')&&dl.includes("email.utils.parsedate_to_datetime(retry_after)"));
  check("date_timezone_required",dl.includes("require(parsed.tzinfo is not None"));
  check("date_delay_rounds_up",dl.includes("max(0, math.ceil(parsed.timestamp() - time.time()))"));
  check("delay_never_shortened",dl.includes("delay = max(delay, requested)")&&!dl.includes("delay = min"));
  check("fallback_ten_twenty_forty",dl.includes("delay = 10 * 2**(attempt - 1)"));
  check("unaffordable_retry_refused",dl.includes("delay * 10**9 + 5 * 10**9 >= opening_available_ns()"));
  check("response_error_closed_before_wait",dl.indexOf("error.close()")<dl.indexOf("wait_begin =")&&dl.includes("finally:\n                        error.close()"));
  check("budget_rechecked_after_save",dl.includes('self.save()\n                    self.check_lease()\n                    if delay * 10**9 + 5 * 10**9 >= opening_available_ns():'));
  check("one_second_wait_slices",dl.includes("time.sleep(min(1, left / 10**9, available / 10**9))"));
  check("lease_and_budget_each_wait_slice",dl.includes("while time.monotonic_ns() < wait_end:\n                            self.check_lease()\n                            available = opening_available_ns()"));
  check("wait_actual_elapsed_retained",dl.includes('finally:\n                        attempt_row["wait_elapsed_ns"] = time.monotonic_ns() - wait_begin'));
  check("all_download_elapsed_retained",dl.includes('row["elapsed_ns"] = time.monotonic_ns() - begin'));
  check("raw_retry_after_not_persisted",!dl.includes('row["Retry-After"]')&&!dl.includes('attempt_row["retry_after"] ='));
  check("helper_whole_unchanged",r.includes(files["PUBLIC_EVIDENCE_EXPORT.py"].trimEnd())&&b.includes(files["PUBLIC_EVIDENCE_EXPORT.py"].trimEnd()));
  check("helper_runtime_true_guard_retained",files["PUBLIC_EVIDENCE_EXPORT.py"].includes('receipt["runtime_inputs_unchanged"] is True'));
  check("runtime_empty_initialization_retained",r.includes("self.provider_paths, self.source_paths, self.runtime_records = [], [], []"));
  check("restore_precedes_runtime_population",method(r,"execute").indexOf("self.restore_providers(objects)")<method(r,"execute").indexOf("self.runtime_records"));
  check("finalize_empty_runtime_none_retained",method(r,"finalize").includes('self.report["runtime_inputs_unchanged"] = None'));
  check("permanent_zero_prefix",method(r,"finalize").includes('self.report["component_verified_prefix"] = []'));
  check("permanent_zero_accepted_modules",method(r,"finalize").includes('self.report["accepted_modules"] = []'));
  check("policy_no_admission",policy.component_admission===false&&policy.marked_object_reuse===false);
  check("policy_single_compile_only",policy.maximum_leaf_processes===1&&policy.compile_only===true&&!policy.default_replay&&!policy.full_literal_audit);
  check("policy_39_marker_records",policy.marker_records===39&&policy.marker_max_bytes===8192);
  check("input_policy_exact",same(i.diagnostic_policy,policy));
  check("template_policy_exact",same(t.diagnostic_policy,policy));
  check("target_metadata_unchanged",same(i.ordered_targets,bi.ordered_targets));
  check("provider_metadata_unchanged",same(i.provider_selection,bi.provider_selection));
  check("count_metadata_unchanged",same(i.count_joins,bi.count_joins));
  check("six_counts_52_36",same(i.count_joins,{historical:52,selected:36,carriers:36,restored:36,finalized:36,authority:36}));
  check("recorded_52_guard_retained",r.includes('require(len(recorded) == 52 and len({row["module"] for row in recorded}) == 52,'));
  check("selected_36_guard_retained",r.includes("require(len(SELECTED_PROVIDERS) == 36"));
  check("carrier_36_guard_retained",r.includes("require(len(carriers) == 36"));
  check("restored_36_guard_retained",r.includes('require(len(self.provider_paths) == 36,'));
  check("finalized_36_guard_retained",r.includes('len(self.report["restored_accepted_objects"]) == 36'));
  check("template_provider_authority_unchanged",same(t.provider_restoration,bt.provider_restoration));
  check("source_pin_matches",same(i.pins.source,H.fingerprint(files[i.pin_paths.source])));
  check("audit_pin_matches",same(i.pins.full_literal_audit,H.fingerprint(files[i.pin_paths.full_literal_audit])));
  check("runner_input_pin_matches",same(i.pins.runner,H.fingerprint(r)));
  check("workflow_input_pin_matches",same(i.pins.workflow,H.fingerprint(w)));
  check("template_input_pin_matches",same(i.pins.activation_template,H.fingerprint(files["ACTIVATION.TEMPLATE.json"])));
  check("accounting_input_pin_matches",same(i.pins.current_accounting,H.fingerprint(files["CURRENT_PREPARATION_ACCOUNTING.json"])));
  check("template_runner_sha_matches",t.approved_runner_sha256===H.fingerprint(r).sha256);
  check("template_workflow_sha_matches",t.approved_workflow_sha256===H.fingerprint(w).sha256);
  const changedPins=new Set(["runner","workflow","activation_template","current_accounting"]);
  check("all_other_input_pins_exact",Object.keys(bi.pins).every(k=>changedPins.has(k)||same(bi.pins[k],i.pins[k])));
  check("pin_paths_exact",same(i.pin_paths,bi.pin_paths));
  check("resource_limits_exact",same(i.resources,bi.resources)&&same(t.limits,bt.limits));
  check("runner_750_and_reserve_30",i.runner_budget_seconds===750&&i.final_reserve_seconds===30);
  check("outer_limits_14_13",i.job_minutes===14&&i.step_minutes===13);
  check("template_disabled",t.enabled===false&&t.task===null&&t.activation_id===null&&t.approved_task_id===null&&t.current_control_review_pin===null&&t.approved_preparation_commit===null);
  check("input_authority_all_null",Object.values(i.authority).every(v=>v===null));
  check("operative_prior_ledger_unset",t.prior_accounting.all_column50_known_lower_bound_seconds===null&&t.prior_accounting.prior_consumed_seconds===null&&t.prior_accounting.all_column50_seconds===null);
  check("original_history_prefix_exact",same(t.prior_accounting.historical_evidence.slice(0,bt.prior_accounting.historical_evidence.length),bt.prior_accounting.historical_evidence));
  check("only_two_history_additions",t.prior_accounting.historical_evidence.length===bt.prior_accounting.historical_evidence.length+2);
  check("previous_preparation_accounting_whole_preserved",same(account.previous_preparation_observation,baseAccount));
  check("known_lower_is_observation",account.known_lower_bound_seconds==="6733.5973949069926"&&account.fresh_activation_ledger===null);
  check("unknown_total_70705_retained",account.exact_total_seconds===null&&account.old70705==="INTERRUPTED_UNKNOWN"&&account.unknown_remainder==="UNQUANTIFIED");
  check("first_diag_failure_charge_unknown",failure.actual_whole_wrapper_seconds===null&&failure.cost_unknown_not_zero===true&&failure.original_process_count===null);
  check("first_diag_artifact_exact",failure.run_id===52551858366&&failure.job_id===162596002454&&failure.artifact.id===18157587057&&failure.artifact.bytes===818948&&failure.artifact.sha256==="95e120148c84e96fd870875371dd101fbd29a1bda911df2f1c644a020f995e3d");
  check("first_diag_not_native_error",failure.diagnostic_leaf==="UNRUN"&&failure.observed_http_status===429);
  check("no_actual_artifact_read_claim",failure.original_complete_receipt_read_by_this_author===false&&failure.artifact_downloaded_or_executed_in_this_task===false);
  check("retry_policy_no_hard_kill_claim",retry.hard_process_or_socket_deadline_claimed===false);
  check("no_executed_controller_or_native_claim",Object.values(i.execution).every(v=>v===0));
  check("root_actor_797_unchanged",same(i.required_actual_actor,bi.required_actual_actor)&&same(t.required_actual_actor,bt.required_actual_actor)&&r.includes('task.get("agentNumber") == 797'));
  const cases=[
    {id:"429_first_open",status:429,attempt:1,requested:0,available:120,expected:true,delay:10},
    {id:"502_second_open",status:502,attempt:2,requested:0,available:120,expected:true,delay:20},
    {id:"503_third_open",status:503,attempt:3,requested:0,available:120,expected:true,delay:40},
    {id:"504_server_delay",status:504,attempt:1,requested:45,available:120,expected:true,delay:45},
    {id:"403_no_retry",status:403,attempt:1,requested:0,available:120,expected:false},
    {id:"fourth_no_retry",status:429,attempt:4,requested:0,available:120,expected:false},
    {id:"equal_reserve_boundary",status:429,attempt:1,requested:10,available:15,expected:false},
    {id:"one_second_more_boundary",status:429,attempt:1,requested:10,available:16,expected:true,delay:10},
    {id:"long_retry_after_not_clamped",status:429,attempt:1,requested:200,available:120,expected:false},
    {id:"lease_tight",status:502,attempt:1,requested:0,available:12,expected:false},
    {id:"expired_budget",status:503,attempt:1,requested:0,available:0,expected:false},
    {id:"fallback_above_server_zero",status:504,attempt:3,requested:0,available:46,expected:true,delay:40}
  ];
  for(const c of cases){const delay=Math.max(10*2**(c.attempt-1),c.requested);const retryAllowed=[429,502,503,504].includes(c.status)&&c.attempt<4&&delay+5<c.available;check("pure_budget_projection:"+c.id,retryAllowed===c.expected&&(!c.expected||delay===c.delay),{qualification:"Pure decision projection only; Python/HTTP/wait not executed",...c});}
  return {schema:"p196-231diag1-transport02-author-data-result-v1",status:observations.every(x=>x.pass)?"PASS_CURRENT_STATIC_DELTA_ONLY":"FAILED_CURRENT_STATIC_DELTA",observations,total:observations.length,passed:observations.filter(x=>x.pass).length,failed:observations.filter(x=>!x.pass),native_execution:0,controller_execution:0,python_execution:0,network_retry_execution:0,old_suite_execution:0,independent_review:false};
}

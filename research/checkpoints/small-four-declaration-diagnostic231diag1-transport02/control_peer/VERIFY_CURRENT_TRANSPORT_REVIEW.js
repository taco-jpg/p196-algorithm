function review231Transport02(files,descriptor,carrier,H){
 const checks=[],inverses=[];const ck=(id,pass,detail=null)=>checks.push({id,pass:!!pass,...(detail===null?{}:{detail})}),eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b),J=x=>JSON.stringify(x,null,2)+"\n";
 const parse=p=>JSON.parse(files[p]),runner=files["HOSTED_RUNNER.py"],base=files["reference/baseline231diag1/HOSTED_RUNNER.py"],workflow=files["HOSTED_WORKFLOW.yml.txt"],baseWorkflow=files["reference/baseline231diag1/HOSTED_WORKFLOW.yml.txt"];
 const delta=parse("EXACT_TRANSPORT_DELTA.json"),prior=parse("reference/baseline231diag1/CURRENT_CONTROL_REVIEW.json"),policy=parse("HTTP_OPENING_RETRY_POLICY.json"),diag=parse("DIAGNOSTIC_POLICY.json");
 ck("forty_current_overlay_members",Object.keys(files).length===40&&carrier.files.length===40);
 for(const row of carrier.files)ck("whole:"+row.path,eq(H.fingerprint(files[row.path]),{bytes:row.bytes,sha256:row.sha256,git_blob_sha1:row.git_blob_sha1,mode:row.mode}));
 ck("runner_actual_pin",eq(H.fingerprint(runner),descriptor.operative.runner)&&descriptor.operative.runner.git_blob_sha1==="4cc6e3245ce80f67d853068b6a8eea98c93a7a81");
 ck("workflow_actual_pin",eq(H.fingerprint(workflow),descriptor.operative.workflow)&&descriptor.operative.workflow.git_blob_sha1==="af6a4b1a03ff8fdd7270c46d16f7309ad9e18f20");
 ck("reviewed_prior_runner",eq(H.fingerprint(base),prior.runner)&&prior.runner.git_blob_sha1==="25b986752dcb90910600a307a67d3d112f3e7b32");
 ck("reviewed_prior_workflow",eq(H.fingerprint(baseWorkflow),prior.workflow));
 ck("genuine_prior295_12_retained_with_recovery_qualification",prior.current_review_performed_before_runtime_loss.comparisons===295&&prior.current_review_performed_before_runtime_loss.assessments===12&&prior.runtime_loss.original_unpublished_detailed_check_rows_lost===true&&prior.runtime_loss.old_comparison_suite_repeated===false);
 function replaceOnce(text,a,b){const n=text.split(a).length-1;if(n!==1)throw Error("nonunique exact span "+n);return text.replace(a,b);}
 let forward=base;for(const g of delta.runner.groups)forward=replaceOnce(forward,g.before,g.after);
 let reverse=runner;for(const g of [...delta.runner.groups].reverse())reverse=replaceOnce(reverse,g.after,g.before);
 ck("only_two_runner_spans",delta.runner.groups.length===2);ck("runner_full_forward",forward===runner);ck("runner_full_inverse",reverse===base);
 inverses.push({kind:"runner",groups:2,before:H.fingerprint(base),after:H.fingerprint(runner),forward:forward===runner,inverse:reverse===base});
 const wc=delta.workflow.exact_change;ck("workflow_two_hash_occurrences",baseWorkflow.split(wc.old_runner_sha256).length-1===2&&workflow.split(wc.new_runner_sha256).length-1===2);
 ck("workflow_full_forward",baseWorkflow.split(wc.old_runner_sha256).join(wc.new_runner_sha256)===workflow);
 ck("workflow_full_inverse",workflow.split(wc.new_runner_sha256).join(wc.old_runner_sha256)===baseWorkflow);
 const funs=s=>{const ms=[...s.matchAll(/^(?:    )?def ([A-Za-z_][A-Za-z0-9_]*)\(/gm)];return Object.fromEntries(ms.map((m,i)=>[m[1],s.slice(m.index,ms[i+1]?.index??s.length)]));};
 const bf=funs(base),cf=funs(runner);ck("function_inventory_unchanged",eq(Object.keys(bf),Object.keys(cf)));
 for(const n of Object.keys(bf).filter(n=>n!=="download"))ck("unchanged_function:"+n,bf[n]===cf[n]);
 const opening=delta.runner.groups[1].after;ck("imports_only_error_date_math",delta.runner.groups[0].after==="import urllib.error\nimport urllib.request\nimport email.utils\nimport math\n");
 ck("same_single_request",opening.includes('Request(url, headers={"User-Agent": "P196-pinned-public-verification"})')&&!opening.includes("Authorization"));
 ck("only_opening_HTTPError_caught",opening.includes("except urllib.error.HTTPError as error:")&&!/except.*(?:URLError|Exception|BaseException)/.test(opening));
 ck("only_four_explicit_http_statuses",opening.includes("error.code not in (429, 502, 503, 504)")&&eq(policy.retryable_http_statuses,[429,502,503,504]));
 ck("maximum_four_openings",opening.includes("for attempt in range(1, 5):")&&opening.includes("or attempt == 4:")&&policy.maximum_opening_attempts===4);
 ck("failure_403_not_retried",!opening.includes("403")&&!policy.retryable_http_statuses.includes(403));
 ck("monotonic_120_window",opening.includes("opening_deadline = begin + 120 * 10**9")&&policy.opening_retry_window_seconds===120);
 ck("three_budget_minimum",opening.includes("return min(self.remaining() - FINAL_RESERVE_NS,")&&opening.includes("opening_deadline - time.monotonic_ns(),")&&opening.includes('self.activation["task"]["expiresAt"] * 10**6 -\n                           time.time_ns() - FINAL_RESERVE_NS'));
 ck("strict_five_seconds_before_open",opening.includes('require(available > 5 * 10**9, "No bounded HTTP opening budget remains")'));
 ck("socket_timeout_uses_available",opening.includes("request, timeout=min(60, available / 10**9)"));
 ck("actual_lease_each_attempt",opening.includes("for attempt in range(1, 5):\n                self.check_lease()"));
 ck("backoff10_20_40",opening.includes("delay = 10 * 2**(attempt - 1)")&&eq(policy.fallback_seconds,[10,20,40]));
 ck("retry_after_header_bounded",opening.includes('require(len(retry_after) <= 256, "Retry-After header exceeds bound")'));
 ck("decimal_delay_exact_integer",opening.includes('re.fullmatch(r"[0-9]+", retry_after)')&&opening.includes("requested = int(retry_after)"));
 ck("http_date_timezone_and_ceil",opening.includes("parsed.tzinfo is not None")&&opening.includes("math.ceil(parsed.timestamp() - time.time())"));
 ck("invalid_retry_after_fails",opening.includes('raise VerificationError("Invalid Retry-After header") from None'));
 ck("server_delay_never_truncated",opening.includes("delay = max(delay, requested)")&&!opening.includes("min(delay"));
 ck("two_full_delay_budget_checks",opening.split("delay * 10**9 + 5 * 10**9 >= opening_available_ns()").length-1===2);
 ck("HTTPError_closed_even_on_refusal",opening.includes("finally:\n                        error.close()"));
 ck("recheck_after_saved_receipt",opening.includes("self.save()\n                    self.check_lease()\n                    if delay * 10**9"));
 ck("wait_deadline_monotonic",opening.includes("wait_end = wait_begin + delay * 10**9"));
 ck("wait_rechecks_lease_budget",opening.includes("while time.monotonic_ns() < wait_end:\n                            self.check_lease()")&&opening.includes('require(available > 0, "HTTP retry wait reached bounded deadline")'));
 ck("wait_slices_at_most_one_second",opening.includes("time.sleep(min(1, left / 10**9, available / 10**9))"));
 ck("actual_wait_duration_preserved",opening.includes('attempt_row["wait_elapsed_ns"] = time.monotonic_ns() - wait_begin'));
 ck("successful_open_exits_loop",opening.includes('"status": "OPENED"')&&opening.includes("break\n            require(response is not None"));
 ck("streaming_outside_retry_loop",opening.endsWith('            with response, destination.open("xb") as out:\n'));
 const bt=bf.download.slice(bf.download.indexOf('                row["resolved_url"]')),ct=cf.download.slice(cf.download.indexOf('                row["resolved_url"]'));ck("body_streaming_and_final_elapsed_exact",bt===ct);
 ck("no_retry_for_hash_or_body_errors",!bt.includes("for attempt")&&!ct.includes("except urllib.error.HTTPError"));
 ck("120_is_not_hard_kill_claim",policy.hard_process_or_socket_deadline_claimed===false&&files["ROOT_ADOPTION_REQUIREMENTS.json"].includes("eligibility only"));
 const get=(o,p)=>p.reduce((a,k)=>a[k],o);
 function apply(before,operations,orders,reverse){let root=JSON.parse(JSON.stringify(before));for(const op of(reverse?[...operations].reverse():operations)){const p=op.path,parent=get(root,p.slice(0,-1)),key=p[p.length-1],want=reverse?op.after_present:op.before_present,value=reverse?op.after:op.before;if(Object.hasOwn(parent,key)!==want)throw Error("presence "+p.join("/"));if(want&&!eq(parent[key],value))throw Error("value "+p.join("/"));const present=reverse?op.before_present:op.after_present;if(present)parent[key]=JSON.parse(JSON.stringify(reverse?op.before:op.after));else delete parent[key];}
  for(const op of [...orders].sort((a,b)=>b.path.length-a.path.length)){const keys=reverse?op.before_order:op.after_order,obj=get(root,op.path);if(keys.length!==Object.keys(obj).length||!keys.every(k=>Object.hasOwn(obj,k)))throw Error("order keys "+op.path);const next=Object.fromEntries(keys.map(k=>[k,obj[k]]));if(op.path.length)get(root,op.path.slice(0,-1))[op.path.at(-1)]=next;else root=next;}
  return root;}
 ck("exact_four_metadata_groups",delta.metadata.groups.length===4);ck("149_value_operations",delta.metadata.groups.reduce((n,g)=>n+g.operations.length,0)===149);ck("12_order_groups",delta.metadata.groups.reduce((n,g)=>n+g.object_order_groups.length,0)===12);
 for(const g of delta.metadata.groups){const braw=files["reference/baseline231diag1/"+g.path],raw=files[g.path],b=JSON.parse(braw),a=JSON.parse(raw);ck("metadata_before_pin:"+g.path,eq(H.fingerprint(braw),g.baseline));ck("metadata_after_pin:"+g.path,eq(H.fingerprint(raw),g.current));const fwd=J(apply(b,g.operations,g.object_order_groups,false)),rev=J(apply(a,g.operations,g.object_order_groups,true));ck("metadata_raw_forward:"+g.path,fwd===raw);ck("metadata_raw_inverse:"+g.path,rev===braw);inverses.push({kind:"metadata",path:g.path,operations:g.operations.length,orders:g.object_order_groups.length,before:g.baseline,after:g.current,forward:fwd===raw,inverse:rev===braw});}
 const input=parse("INPUT_BINDINGS.json"),oldInput=parse("reference/baseline231diag1/INPUT_BINDINGS.json"),t=parse("ACTIVATION.TEMPLATE.json"),oldt=parse("reference/baseline231diag1/ACTIVATION.TEMPLATE.json"),a=parse("CURRENT_PREPARATION_ACCOUNTING.json"),failure=parse("ORIGINAL_DIAGNOSTIC_FAILURE.json");
 const changedPins=["runner","workflow","activation_template","current_accounting"];ck("only_four_input_pin_groups_change",Object.keys(input.pins).length===Object.keys(oldInput.pins).length&&Object.keys(input.pins).filter(k=>!changedPins.includes(k)).every(k=>eq(input.pins[k],oldInput.pins[k])));
 for(const [n,path]of [["runner","HOSTED_RUNNER.py"],["workflow","HOSTED_WORKFLOW.yml.txt"],["activation_template","ACTIVATION.TEMPLATE.json"],["current_accounting","CURRENT_PREPARATION_ACCOUNTING.json"]])ck("new_input_pin:"+n,eq(input.pins[n],H.fingerprint(files[path])));
 for(const n of ["ordered_targets","provider_selection","count_joins","resources","runtime","runner_budget_seconds","final_reserve_seconds","job_minutes","step_minutes","required_actual_actor","diagnostic_policy","authority"])ck("inherited_input_exact:"+n,eq(input[n],oldInput[n]));
 ck("same_policy_in_template_input_file",eq(input.diagnostic_policy,diag)&&eq(t.diagnostic_policy,diag)&&eq(diag,oldt.diagnostic_policy));
 ck("new_retry_policy_same_three_places",eq(t.opening_retry_policy,policy)&&eq(input.opening_retry_policy,policy)&&eq(parse("PREPARATION_SCOPE.json").opening_retry_policy,policy));
 ck("zero_admission_flags_retained",diag.compile_only===true&&diag.component_admission===false&&diag.marked_object_reuse===false&&diag.default_replay===false&&diag.full_literal_audit===false&&diag.maximum_leaf_processes===1);
 ck("same_owned_marker_scope",diag.marker_file==="P196_SMALL_FOUR_231_DECLARATION_PROGRESS.jsonl"&&diag.marker_max_bytes===8192&&diag.marker_records===39&&diag.require_fresh_source_cwd===true&&diag.marker_absent_before_compile===true);
 ck("marked_source_exact_prior",eq(H.fingerprint(files["source/OneEightLow111SmallFourFiniteExit.lean.txt"]),prior.source));
 ck("original_source_exact_prior",eq(H.fingerprint(files["reference/original_source/OneEightLow111SmallFourFiniteExit.lean.txt"]),prior.original_source));
 ck("full_audit_exact_unrun",eq(H.fingerprint(files["source/OneEightLow111SmallFourFiniteExitAudit.lean.txt"]),prior.audit_reference));
 ck("approved_helper_fbce_exact",H.fingerprint(files["PUBLIC_EVIDENCE_EXPORT.py"]).git_blob_sha1==="fbce1bbfa86d7ac3e9d8ecc567dbfaabc72727fa");
 ck("helper_runtime_true_guard_retained",files["PUBLIC_EVIDENCE_EXPORT.py"].includes('receipt["runtime_inputs_unchanged"] is True'));
 ck("runtime_none_before_population_is_qualified",cf.finalize.includes('self.report["runtime_inputs_unchanged"] = None')&&files["PRELEAF_PUBLIC_EXPORT_LIMITATION.json"].includes("source-order implication")&&files["PRELEAF_PUBLIC_EXPORT_LIMITATION.json"].includes("has not downloaded"));
 ck("original_diag_unknown_cost_not_zero",failure.actual_whole_wrapper_seconds===null&&failure.cost_unknown_not_zero===true&&failure.component_admission===false);
 ck("frozen_known_lower_exact_null_unknown",a.known_lower_bound_seconds==="6733.5973949069926"&&a.exact_total_seconds===null&&a.old70705==="INTERRUPTED_UNKNOWN"&&a.unknown_remainder==="UNQUANTIFIED");
 ck("fresh_authority_unset",t.enabled===false&&t.task===null&&t.activation_id===null&&t.current_control_review_pin===null&&t.prior_accounting.all_column50_known_lower_bound_seconds===null&&Object.values(input.authority).every(v=>v===null));
 ck("actual797_lease_fence_guards_retained",cf.validate_activation===bf.validate_activation&&cf.validate_activation.includes('task["agentNumber"] == 797')&&cf.validate_activation.includes('task["fence"] >= 1'));
 ck("old126_author_suite_not_invoked",descriptor.assessments.current_unique_static_comparisons===126&&descriptor.assessments.independent_approval===false);
 return{schema:"p196-231diag1-transport02-independent-current-review-data-v1",passed:checks.filter(x=>x.pass).length,failed:checks.filter(x=>!x.pass).length,checks,inverses,old295_or126_suites_repeated:0,Python_HTTP_controller_helper_provider_native_probe_ref_actions:0};
}

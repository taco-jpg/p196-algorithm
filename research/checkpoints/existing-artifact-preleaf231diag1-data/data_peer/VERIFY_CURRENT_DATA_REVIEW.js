function reviewPreleaf231Data(F,Descriptor,Readback,H){
 const out=[],add=(name,ok,detail)=>out.push({name,pass:!!ok,...(detail===undefined?{}:{detail})}),eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b),p=s=>H.fingerprint(s);
 const S=F["DATA_EXPORTER.py"],W=F["HOSTED_WORKFLOW.yml.txt"],A=JSON.parse(F["ACTIVATION.TEMPLATE.json"]),D=JSON.parse(F["EXACT_DATA_DELTA.json"]),I=JSON.parse(F["INPUT_BINDINGS.json"]),Reuse=JSON.parse(F["SANITIZER_REUSE.json"]),Protocol=JSON.parse(F["DATA_STREAM_PROTOCOL.json"]),Native=F["reference/original231diag1/HOSTED_RUNNER.py"],Closure=JSON.parse(F["reference/original231diag1/CLOSED_ACCEPTED_OBJECT_MANIFEST.json"]),Helper=F["PUBLIC_EVIDENCE_EXPORT.py"];
 const specText=S.slice(S.indexOf("SPECS = ")+8,S.indexOf("\nHELPER_SHA256"));
 const SPECS=JSON.parse(specText),spec=SPECS["231diag1preleaf"];
 add("fixed_spec_complete",eq(spec,Descriptor.fixed_original)&&eq(spec,I.fixed_original)&&eq(SPECS,A.exact_original_specs));
 add("sole_scope",Object.keys(SPECS).length===1&&eq(A.scopes,["231diag1preleaf"]));
 const bindings={exporter:"DATA_EXPORTER.py",workflow:"HOSTED_WORKFLOW.yml.txt",template:"ACTIVATION.TEMPLATE.json",unchanged_native_helper:"PUBLIC_EVIDENCE_EXPORT.py",original_runner:"reference/original231diag1/HOSTED_RUNNER.py",original_closed_manifest:"reference/original231diag1/CLOSED_ACCEPTED_OBJECT_MANIFEST.json",baseline_exporter:"reference/executed_DATA229/DATA_EXPORTER.py",baseline_review:"reference/executed_DATA229/INDEPENDENT_CURRENT_DATA_REVIEW.json"};
 for(const [key,path] of Object.entries(bindings))add("current_pin:"+key,eq(p(F[path]),I.pins[key]));
 for(const r of Readback.members)add("candidate_whole_member:"+r.path,p(F[r.path]).git_blob_sha1===r.git_blob_sha1&&p(F[r.path]).sha256===r.sha256&&p(F[r.path]).bytes===r.bytes);
 const spanApply=(text,groups,back,name)=>{let current=text;for(const g of back?[...groups].reverse():groups){const from=back?g.after:g.before,to=back?g.before:g.after,count=current.split(from).length-1;add(name+":"+g.name,count===g.occurrences);if(count!==g.occurrences)return null;current=current.split(from).join(to);}return current;};
 add("ten_worker_forward_inverse",D.exporter.groups.length===10&&spanApply(S,D.exporter.groups,true,"worker_inverse")===F["reference/executed_DATA229/DATA_EXPORTER.py"]&&spanApply(F["reference/executed_DATA229/DATA_EXPORTER.py"],D.exporter.groups,false,"worker_forward")===S);
 add("five_workflow_forward_inverse",D.workflow.groups.length===5&&spanApply(W,D.workflow.groups,true,"workflow_inverse")===F["reference/executed_DATA229/HOSTED_WORKFLOW.yml.txt"]&&spanApply(F["reference/executed_DATA229/HOSTED_WORKFLOW.yml.txt"],D.workflow.groups,false,"workflow_forward")===W);
 const oldA=JSON.parse(F["reference/executed_DATA229/ACTIVATION.TEMPLATE.json"]),inverse=JSON.parse(JSON.stringify(A)),forward=JSON.parse(JSON.stringify(oldA));
 for(const o of D.template.operations){add("template_field:"+o.key,(o.before_present===(o.key in oldA))&&(o.after_present===(o.key in A))&&(!o.before_present||eq(oldA[o.key],o.before))&&(!o.after_present||eq(A[o.key],o.after)));if(o.after_present)forward[o.key]=o.after;else delete forward[o.key];}
 for(const o of [...D.template.operations].reverse()){if(o.before_present)inverse[o.key]=o.before;else delete inverse[o.key];}
 function order(v,t){if(Array.isArray(t))return v.map((x,i)=>order(x,t[i]));if(t&&typeof t==="object")return Object.fromEntries(Object.keys(t).map(k=>[k,order(v[k],t[k])]));return v;}
 add("twelve_template_whole_inverse",D.template.operations.length===12&&JSON.stringify(order(inverse,oldA),null,2)+"\n"===F["reference/executed_DATA229/ACTIVATION.TEMPLATE.json"]&&JSON.stringify(order(forward,A),null,2)+"\n"===F["ACTIVATION.TEMPLATE.json"]);
 const baselinePeer=JSON.parse(F["reference/executed_DATA229/INDEPENDENT_CURRENT_DATA_REVIEW.json"]);
 add("genuine_baseline106_14_reused",baselinePeer.review.independent_comparisons===106&&baselinePeer.review.manual_assessments===14&&baselinePeer.reviewer==="/root/cap_continuation"&&eq(baselinePeer.candidate.exporter,p(F["reference/executed_DATA229/DATA_EXPORTER.py"])));
 add("baseline_execution_honest_qualification",D.baseline_execution.run_id===52542287160&&D.baseline_execution.status==="ACTUAL_SUCCESS_REPORTED_BY_ROOT"&&D.baseline_execution.original_actual_receipt_retrieved_by_this_author===false);
 add("helper_byte_exact",p(Helper).git_blob_sha1==="fbce1bbfa86d7ac3e9d8ecc567dbfaabc72727fa"&&eq(p(Helper),Descriptor.untouched_native_helper));
 add("native_helper_uninvoked",!S.includes("emit_public_admitted_evidence(")&&!S.includes("exec(")&&!/(^|[^\w.])compile\s*\(/m.test(S)&&!/^\s*(?:import|from)\s+subprocess\b/m.test(S)&&!/\bsubprocess\.(?:run|Popen|call|check_call|check_output)\s*\(/.test(S)&&S.includes('hashlib.sha256(HELPER_SOURCE).hexdigest() == HELPER_SHA256'));
 for(const r of Reuse.reused_blocks)add("exact_reused_block:"+r.name,eq(p(r.text),r.pin)&&S.includes(r.text)&&Helper.includes(r.text));
 add("exact_secret_filters",eq(p(Reuse.secret_filters.text),Reuse.secret_filters.pin)&&S.includes(Reuse.secret_filters.text)&&Helper.includes(Reuse.secret_filters.text));
 const sanitized=S.slice(S.indexOf("    def sanitize_receipt("),S.indexOf("    def write_all("));
 add("raw_receipt_not_reserialized",sanitized.includes('text = original.decode("utf-8", errors="strict")')&&sanitized.includes("public_text = public_text[:start] + replacement + public_text[end:]")&&sanitized.includes('raw = public_text.encode("utf-8")')&&!sanitized.includes("dumps(receipt")&&!sanitized.includes("dumps(public_receipt"));
 add("URL_only_token_changes",sanitized.includes('if value.startswith(("http://", "https://")) and is_signed(value):')&&sanitized.includes('urlunsplit((parsed.scheme, parsed.netloc, parsed.path, "", ""))')&&sanitized.includes("for start, end, replacement in reversed(replacements):"));
 add("redaction_identity_and_span",sanitized.includes('"original_url_sha256"')&&sanitized.includes('"public_url_sha256"')&&sanitized.includes('"original_json_character_span"')&&S.includes('"original_receipt": original_pin')&&S.includes('"public_receipt": public_pin'));
 add("duplicate_keys_and_credentials_rejected",sanitized.includes("object_pairs_hook=unique")&&sanitized.includes("reject_credentials(raw)")&&S.includes('need(parsed.username is None and parsed.password is None)'));
 const guardSpans=[
 ['original_schema','receipt["schema"] == "p196-small-four-declaration-diagnostic231diag1-result-v1"'],
 ['preleaf_failure_status','receipt["status"] == "DIAGNOSTIC_ONLY_FAILED_ZERO_ADMITTED"'],
 ['canonical_false','receipt["canonical_pool_admission"] is False'],
 ['prefix_empty','receipt["component_verified_prefix"] == []'],
 ['accepted_empty','receipt["accepted_modules"] == []'],
 ['generated_empty','receipt["generated_objects_preserved"] == []'],
 ['marked_empty','receipt.get("diagnostic_objects_preserved", []) == []'],
 ['compile_unrun','receipt["diagnostic_compile_completed"] is False'],
 ['diagnostic_unrun','receipt["diagnostic_run_completed"] is False'],
 ['runtime_none','receipt["runtime_inputs_unchanged"] is None'],
 ['integrity_errors_retained','"final_input_integrity_errors": public_receipt["final_input_integrity_errors"]'],
 ['stages_empty','receipt["stages"] == []'],
 ['zero_process_counter','need(type(receipt[key]) is int and receipt[key] == 0)'],
 ['HTTP429_only','failure["error"].startswith("HTTP Error 429:")'],
 ['download_incomplete','last["status"] == "INCOMPLETE"'],
 ['actual_failed_part_match','if last["url"] == url:'],
 ['nonnull_part_match','need(bool(matches))'],
 ['restored_prefix','[row["module"] for row in restored] == ordered[:len(restored)]'],
 ['original_provider_no_replay','all(row["provider_compile_or_replay"] is False for row in restored)'],
 ['original_provider_pins','row["git_blob_sha1"] == expected["git_blob_sha1"]'],
 ['original_runner_AST_only','targets = ast.literal_eval(nodes[0])'],
 ['closure_pin_exact','require(closure_identity == spec["closed_manifest_pin"]'],
 ['receipt_closure_link','report["closed_manifest_pin"] == [closure_identity["bytes"], closure_identity["sha256"]]'],
 ['original_runner_git','digest(native_source)["git_blob_sha1"] == spec["runner_git_blob_sha1"]']];
 for(const [name,span] of guardSpans)add("new_preleaf_guard:"+name,S.includes(span));
 add("all_six_process_counters",["controlled_subprocesses_started","p196_verification_subprocesses_started","provider_reconstruction_attempts","accepted_provider_stage_reruns_started","accepted_provider_replays_started","accepted_source_recompilations_started"].every(k=>S.includes('"'+k+'"')));
 add("original_native_finalization_matches",Native.includes('self.report["runtime_inputs_unchanged"] = None')&&Native.includes('self.report["generated_objects_preserved"] = []')&&Native.includes('component["marked_object_reuse_allowed"] = False')&&Native.includes('"DIAGNOSTIC_ONLY_FAILED_ZERO_ADMITTED"'));
 add("original_native_download_and_restoration_matches",Native.includes('"started_unix_ns": wall, "status": "INCOMPLETE"')&&Native.includes('"provider_compile_or_replay": False')&&Native.includes('row["elapsed_ns"] = time.monotonic_ns() - begin'));
 add("exact_original_native_and_closed_manifest",p(Native).git_blob_sha1===spec.runner_git_blob_sha1&&p(Native).sha256===spec.runner_sha256&&p(F["reference/original231diag1/CLOSED_ACCEPTED_OBJECT_MANIFEST.json"]).git_blob_sha1===spec.closed_manifest_pin.git_blob_sha1&&Closure.objects.length===36);
 const numbers=S.slice(S.indexOf('        ns = receipt["current_runner_charge_ns"]'),S.indexOf("        original_pin, public_pin"));
 add("integer_ns_exact_and_positive",numbers.includes("type(ns) is int and ns > 0")&&!numbers.includes("float(")&&S.includes('"current_runner_charge_ns_decimal": str(ns)'));
 add("seconds_and_prior_Decimal_exact",numbers.includes('format(Decimal(ns) / Decimal(10**9), ".9f")')&&numbers.includes('format(Decimal(prior_known) + Decimal(ns) / Decimal(10**9), "f")')&&S.includes("from decimal import Decimal"));
 add("null_totals_and70705_preserved",numbers.includes('receipt["prior_consumed_seconds"] is None')&&numbers.includes('receipt["all_column50_seconds"] is None')&&numbers.includes('receipt["unknown_historical_remainder"] == "UNQUANTIFIED"')&&numbers.includes('receipt["old70705_status"] == "INTERRUPTED_UNKNOWN"'));
 add("no_global_ledger_update",S.includes('"current_global_ledger_updated": False')&&S.includes('"original_charge_counted_by_this_exporter": False')&&S.includes('"new_native_charge": None'));
 add("distinct_three_file_stream",Protocol.files.length===3&&eq(Protocol.files.map(x=>x.path),["public/LEAN_VERIFICATION.redacted.json","data/ORIGINAL_WRAPPER_COST_EVIDENCE.json","data/FAILED_PROVIDER_DOWNLOAD_METADATA.json"])&&S.includes('PREFIX = b"P196_PRELEAF_RECEIPT_DATA_V1 "'));
 add("bounded_wire_and_record",S.includes("MAX_BUNDLE, MAX_RECORD, RAW_CHUNK = 16 * 1024 * 1024, 600000, 32768")&&S.includes("need(sum(map(len, lines)) <= MAX_BUNDLE)")&&S.includes("need(total_raw <= 10 * 1024 * 1024)"));
 add("complete_begin_chunks_end",S.includes('"event": "BEGIN"')&&S.includes('"event": "CHUNK"')&&S.includes('"event": "END"')&&S.includes('"stream_sha256_before_end": stream_hash.hexdigest()')&&S.includes('"manifest_sha256": bundle_id'));
 add("full_file_and_chunk_fingerprints",S.includes('"file_git_blob_sha1": item["identity"]["git_blob_sha1"]')&&S.includes('"raw_sha256": hh.sha256(chunk).hexdigest()')&&S.includes('"base64": b64.b64encode(chunk).decode("ascii")'));
 add("ASCII_command_safe_records",S.includes("jj.dumps(value, ensure_ascii=True, sort_keys=True")&&S.includes('.encode("ascii") + b"\\n"')&&S.includes("raw = PREFIX +"));
 add("failed_partial_stream_rejected",S.includes('"event": "FAILED"')&&S.includes('"reason": "PRELEAF_DATA_EXPORT_NOT_COMPLETED"')&&S.includes("        raise\n    finally:")&&Protocol.required_validation.some(s=>s.includes("FAILED is never successful")));
 add("bounded_emission_scope",S.includes("deadline = tt.monotonic() + 10.0")&&S.includes("ss.select([], [output_fd], [], remaining())")&&S.includes("oo.set_blocking(output_fd, old_blocking)"));
 const api=(s)=>s.slice(s.indexOf("class NoRedirect"),s.indexOf("def emit_preleaf_receipt_data")>=0?s.indexOf("def emit_preleaf_receipt_data"):s.indexOf("def main"));
 add("GET_API_and_archive_exact",api(S).split("P196-preleaf231diag1-receipt-DATA").join("P196-existing-artifact-DATA229")===api(F["reference/executed_DATA229/DATA_EXPORTER.py"]));
 const zip=s=>s.slice(s.indexOf("    members, total = {}, 0"),s.indexOf('    original = members["LEAN_VERIFICATION.json"]'));
 add("safe_ZIP_engine_exact",zip(S)===zip(F["reference/executed_DATA229/DATA_EXPORTER.py"]));
 add("no_redirect_auth_forward",S.includes("AUTH = urllib.request.build_opener(NoRedirect())")&&S.includes('redirected = urllib.request.Request(location, headers={"User-Agent": "P196-preleaf231diag1-receipt-DATA"})'));
 add("safe_error_fields_only",S.includes('"error_type": type(error).__name__')&&!S.includes('"error": str(error)')&&!S.includes("traceback.format_exc"));
 add("read_only_permissions_and_limits",W.includes("contents: read")&&W.includes("actions: read")&&!W.includes("write\n")&&W.includes("timeout-minutes: 5")&&W.includes("timeout-minutes: 4")&&S.includes("resource.setrlimit(resource.RLIMIT_AS, (1024**3, 1024**3))")&&S.includes("resource.setrlimit(resource.RLIMIT_CPU, (120, 120))"));
 add("current797_claim",S.includes('task["agentNumber"] == 797 and task["owner"] == "bowen"')&&S.includes('task["taskId"] == ACTIVATION["approved_task_id"]')&&S.includes('time.time() * 1000 < task["expiresAt"]'));
 add("current_workflow_pins",W.split(p(S).sha256).length-1===2&&W.includes(p(Helper).sha256)&&A.approved_controller_sha256===p(S).sha256&&A.approved_workflow_sha256===p(W).sha256&&A.approved_helper_sha256===p(Helper).sha256);
 add("disabled_fresh_fields",A.enabled===false&&A.activation_id===null&&A.approved_preparation_commit===null&&A.task===null&&A.approved_task_id===null&&A.current_data_review_pin===null&&A.deduplication===null&&Object.values(I.authority).every(x=>x===null));
 add("original_cost_unknown_retained",A.accounting.original_wrapper_seconds===null&&I.accounting.original_preleaf_whole_seconds===null&&I.accounting.original_cost_recovered_by_this_preparation===false&&Descriptor.accounting.actual_original_receipt_recovered===false);
 add("prefreeze_failed_observation_retained",JSON.parse(F["AUTHOR_PREFREEZE_OBSERVATIONS.json"]).observations[0].kind==="AUTHOR_EXACT_DELTA_CONSTRUCTION_FAILURE");
 return {schema:"p196-preleaf231diag1-independent-current-DATA-comparisons-v1",reviewer:"/root/audit_existing",count:out.length,passed:out.filter(x=>x.pass).length,failed:out.filter(x=>!x.pass).length,all_pass:out.every(x=>x.pass),checks:out,old_author_or_helper_suite_reexecuted:false,exporter_or_artifact_or_native_execution:0};
}

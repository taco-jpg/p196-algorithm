function verifyPreleafData(files,H) {
 const rows=[];const check=(id,pass,detail)=>rows.push({id,pass:!!pass,detail});
 const read=p=>JSON.parse(files[p]);const same=(a,b)=>H.canon(a)===H.canon(b);
 const s=files["DATA_EXPORTER.py"],old=files["reference/executed_DATA229/DATA_EXPORTER.py"],w=files["HOSTED_WORKFLOW.yml.txt"];
 const d=read("EXACT_DATA_DELTA.json"),t=read("ACTIVATION.TEMPLATE.json"),i=read("INPUT_BINDINGS.json"),reuse=read("SANITIZER_REUSE.json");
 let forward=old;for(const g of d.exporter.groups){check("source_preimage:"+g.name,forward.split(g.before).length===g.occurrences+1);forward=forward.split(g.before).join(g.after);}check("whole_source_forward",forward===s);
 let inverse=s;for(const g of [...d.exporter.groups].reverse()){check("source_inverse_preimage:"+g.name,inverse.split(g.after).length===g.occurrences+1);inverse=inverse.split(g.after).join(g.before);}check("whole_source_inverse",inverse===old);
 let wf=files["reference/executed_DATA229/HOSTED_WORKFLOW.yml.txt"];for(const g of d.workflow.groups){check("workflow_preimage:"+g.name,wf.split(g.before).length===g.occurrences+1);wf=wf.split(g.before).join(g.after);}check("whole_workflow_forward",wf===w);
 let wi=w;for(const g of [...d.workflow.groups].reverse())wi=wi.split(g.after).join(g.before);check("whole_workflow_inverse",wi===files["reference/executed_DATA229/HOSTED_WORKFLOW.yml.txt"]);
 const originalT=read("reference/executed_DATA229/ACTIVATION.TEMPLATE.json"),tf=JSON.parse(JSON.stringify(originalT));for(const o of d.template.operations)tf[o.key]=o.after;check("template_forward",JSON.stringify(tf,null,2)+"\n"===files["ACTIVATION.TEMPLATE.json"]);
 const ti=JSON.parse(JSON.stringify(t));for(const o of [...d.template.operations].reverse()){if(o.before_present)ti[o.key]=o.before;else delete ti[o.key];}check("template_inverse",JSON.stringify(ti,null,2)+"\n"===files["reference/executed_DATA229/ACTIVATION.TEMPLATE.json"]);
 for(const row of reuse.reused_blocks)check("unchanged_helper_definition:"+row.name,s.includes(row.text)&&files["PUBLIC_EVIDENCE_EXPORT.py"].includes(row.text)&&same(H.fingerprint(row.text),row.pin));
 check("unchanged_secret_filter_block",s.includes(reuse.secret_filters.text)&&files["PUBLIC_EVIDENCE_EXPORT.py"].includes(reuse.secret_filters.text));
 check("unchanged_whole_native_helper",H.fingerprint(files["PUBLIC_EVIDENCE_EXPORT.py"]).git_blob_sha1==="fbce1bbfa86d7ac3e9d8ecc567dbfaabc72727fa");
 function span(text,a,b){const p=text.indexOf(a),q=text.indexOf(b,p+a.length);if(p<0||q<0)throw Error(a);return text.slice(p,q).trimEnd();}
 const ua=x=>x.split("P196-preleaf231diag1-receipt-DATA").join("P196-existing-artifact-DATA229");
 check("unchanged_GET_engine",ua(span(s,"def get_api(path):","def archive_bytes(spec):"))===span(old,"def get_api(path):","def archive_bytes(spec):"));
 check("unchanged_archive_engine",ua(span(s,"def archive_bytes(spec):","def emit_preleaf_receipt_data("))===span(old,"def archive_bytes(spec):","def main():"));
 check("unchanged_ZIP_engine",span(s,"    members, total = {}, 0","    original = members")===span(old,"    members, total = {}, 0","    original = members"));
 check("unchanged_NoRedirect",span(s,"class NoRedirect","def get_api")===span(old,"class NoRedirect","def get_api"));
 const spec=t.exact_original_specs["231diag1preleaf"],cp=H.fingerprint(files["reference/original231diag1/CLOSED_ACCEPTED_OBJECT_MANIFEST.json"]);
 check("one_fixed_original_scope",same(t.scopes,["231diag1preleaf"])&&Object.keys(t.exact_original_specs).length===1);
 check("original_run_job_head",spec.run_id===52551858366&&spec.job_id===162596002454&&spec.head==="fa51436f305d87c809cf75b11f3c579179bc8529");
 check("original_archive_identity",spec.artifact_id===18157587057&&spec.artifact_bytes===818948&&spec.artifact_sha256==="95e120148c84e96fd870875371dd101fbd29a1bda911df2f1c644a020f995e3d");
 check("original_runner_identity",H.fingerprint(files["reference/original231diag1/HOSTED_RUNNER.py"]).sha256===spec.runner_sha256&&H.fingerprint(files["reference/original231diag1/HOSTED_RUNNER.py"]).git_blob_sha1===spec.runner_git_blob_sha1);
 check("original_closed_manifest_identity",same({bytes:cp.bytes,sha256:cp.sha256,git_blob_sha1:cp.git_blob_sha1},spec.closed_manifest_pin));
 check("original_36_provider_metadata",spec.selected_original_providers===36&&read("reference/original231diag1/CLOSED_ACCEPTED_OBJECT_MANIFEST.json").objects.length===36);
 const required=[
 ["separate_data_prefix",'PREFIX = b"P196_PRELEAF_RECEIPT_DATA_V1 "'],
 ["separate_data_schema",'"schema": "p196-preleaf-receipt-data-only-v1"'],
 ["runtime_none_scope",'receipt["runtime_inputs_unchanged"] is None'],
 ["runtime_actual_value_preserved",'"runtime_inputs_unchanged": public_receipt["runtime_inputs_unchanged"]'],
 ["integrity_errors_type_only",'isinstance(receipt["final_input_integrity_errors"], list)'],
 ["integrity_errors_preserved",'"final_input_integrity_errors": public_receipt["final_input_integrity_errors"]'],
 ["preleaf_stages_empty",'receipt["stages"] == []'],
 ["diagnostic_compile_not_completed",'receipt["diagnostic_compile_completed"] is False'],
 ["diagnostic_run_not_completed",'receipt["diagnostic_run_completed"] is False'],
 ["empty_accepted_prefix",'receipt["component_verified_prefix"] == []'],
 ["empty_accepted_modules",'receipt["accepted_modules"] == []'],
 ["empty_generated_objects",'receipt["generated_objects_preserved"] == []'],
 ["empty_diagnostic_objects",'receipt.get("diagnostic_objects_preserved", []) == []'],
 ["actual_HTTP_error_type",'failure["error_type"] == "HTTPError"'],
 ["actual_HTTP429",'failure["error"].startswith("HTTP Error 429:")'],
 ["incomplete_last_download",'last["status"] == "INCOMPLETE"'],
 ["actual_provider_part_url",'if last["url"] == url:'],
 ["failed_part_match_required","need(bool(matches))"],
 ["restored_original_prefix",'[row["module"] for row in restored] == ordered[:len(restored)]'],
 ["restored_metadata_identity",'row["git_blob_sha1"] == expected["git_blob_sha1"]'],
 ["original_receipt_pin","original_pin, public_pin = pin(original), pin(public)"],
 ["receipt_redaction_records",'"receipt_redactions": redactions'],
 ["complete_public_receipt_bytes",'"data": public, "identity": public_pin'],
 ["positive_integer_cost","type(ns) is int and ns > 0"],
 ["exact_decimal_cost",'recorded_seconds == format(Decimal(ns) / Decimal(10**9), ".9f")'],
 ["exact_original_prior_sum",'recorded_known == format(Decimal(prior_known) + Decimal(ns) / Decimal(10**9), "f")'],
 ["cost_ns_decimal_string",'"current_runner_charge_ns_decimal": str(ns)'],
 ["terminal_ns_decimal_string",'"terminal_observed_unix_ns_decimal": str(terminal)'],
 ["original_charge_scope",'"charge_scope": public_receipt["charge_scope"]'],
 ["no_current_ledger_mutation",'"current_global_ledger_updated": False'],
 ["no_charge_added",'"original_charge_counted_by_this_exporter": False'],
 ["unknown_exact_total",'receipt["all_column50_seconds"] is None'],
 ["unknown70705",'receipt["old70705_status"] == "INTERRUPTED_UNKNOWN"'],
 ["unknown_remainder",'receipt["unknown_historical_remainder"] == "UNQUANTIFIED"'],
 ["cost_output_only",'"path": "data/ORIGINAL_WRAPPER_COST_EVIDENCE.json"'],
 ["failed_provider_metadata_output",'"path": "data/FAILED_PROVIDER_DOWNLOAD_METADATA.json"'],
 ["zero_exports_admission",'"component_admission": False, "object_exports": 0, "provider_file_exports": 0'],
 ["wire_record_chunk_bounds","16 * 1024 * 1024, 600000, 32768"],
 ["receipt_bound","len(original) <= 8 * 1024 * 1024"],
 ["total_raw_bound","total_raw <= 10 * 1024 * 1024"],
 ["stream_complete_end",'"event": "END"'],
 ["stream_hash",'"stream_sha256_before_end": stream_hash.hexdigest()'],
 ["failure_reraised",'except Exception:\n            pass\n        raise\n    finally:'],
 ["separate_DATA_elapsed",'"transport_elapsed_seconds": format(time.monotonic() - START, ".9f")'],
 ["fresh797_guard",'task["agentNumber"] == 797 and task["owner"] == "bowen"'],
 ["nonempty_task",'bool(task["taskId"].strip())'],
 ["nonempty_approved_task",'bool(ACTIVATION["approved_task_id"].strip())']
 ];for(const[id,needle]of required)check(id,s.includes(needle));
 check("native_helper_never_invoked",!s.includes('helper_scope["emit_public_admitted_evidence"]')&&!s.includes("exec(compile(HELPER_SOURCE"));
 check("native_runner_never_executed",!s.includes("exec(")&&s.includes("ast.literal_eval(nodes[0])"));
 check("native_integrity_not_relaxed",!s.includes('receipt["final_input_integrity_errors"] == []'));
 check("object_export_loop_absent",!s.includes('"admitted_leaf_object"')&&!s.includes('"objects/" +'));
 check("resource_envelope_unchanged",s.includes("resource.setrlimit(resource.RLIMIT_AS, (1024**3, 1024**3))")&&s.includes("resource.setrlimit(resource.RLIMIT_CPU, (120, 120))")&&s.includes("resource.setrlimit(resource.RLIMIT_FSIZE, (64 * 1024**2, 64 * 1024**2))"));
 check("read_only_workflow_permissions",w.includes("permissions:\n  contents: read\n  actions: read")&&!w.includes("contents: write"));
 check("five_four_minute_limits",w.includes("timeout-minutes: 5")&&w.includes("timeout-minutes: 4"));
 check("fixed_owned_push_path",w.includes("p196-custody/f86-v163-recovery")&&w.includes("existing-artifact-preleaf231diag1-data/ACTIVATION.json"));
 check("exporter_workflow_hash_twice",w.split(H.fingerprint(s).sha256).length===3);
 check("template_current_pins",t.approved_controller_sha256===H.fingerprint(s).sha256&&t.approved_workflow_sha256===H.fingerprint(w).sha256&&t.approved_helper_sha256===H.fingerprint(files["PUBLIC_EVIDENCE_EXPORT.py"]).sha256);
 check("disabled_fresh_authority_null",t.enabled===false&&t.task===null&&t.approved_task_id===null&&t.activation_id===null&&t.current_data_review_pin===null&&t.approved_preparation_commit===null&&t.deduplication===null);
 check("no_original_cost_invented",t.accounting.original_wrapper_seconds===null&&i.accounting.original_preleaf_whole_seconds===null);
 check("all_author_preparation_execution_zero",Object.values(i.preparation_execution).every(v=>v===0));
 for(const[key,path]of[["exporter","DATA_EXPORTER.py"],["workflow","HOSTED_WORKFLOW.yml.txt"],["template","ACTIVATION.TEMPLATE.json"],["unchanged_native_helper","PUBLIC_EVIDENCE_EXPORT.py"]])check("current_input_pin:"+key,same(i.pins[key],H.fingerprint(files[path])));
 return {schema:"p196-preleaf231-data-current-author-observations-v1",status:rows.every(x=>x.pass)?"PASS_CURRENT_STATIC_SOURCE_ONLY":"FAILED_CURRENT_STATIC_SOURCE",total:rows.length,passed:rows.filter(x=>x.pass).length,failed:rows.filter(x=>!x.pass),observations:rows,old_suite_execution:0,python_execution:0,actions_api:0,artifact_download:0,native:0,independent_review:false};
}

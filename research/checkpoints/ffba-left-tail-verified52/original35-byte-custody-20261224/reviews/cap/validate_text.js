function reviewCustody(input,H){
 const checks=[];const ck=(name,ok)=>checks.push({name,pass:!!ok});
 const f=input.files,m=JSON.parse(f["manifest.json"]),d=JSON.parse(f["inputs.json"]),a=JSON.parse(f["activation_contract.json"]);
 const w=f["workflow.yml.txt"],b=f["byte_custody.py"],r=f["restore_original.py"],h=f["pinned_downloader.py"];
 ck("frozen15files",Object.keys(f).length===15&&m.frozen_files_including_this_manifest===15);
 ck("frozen77565bytes",Object.values(f).reduce((n,t)=>n+H.utf8(t).length,0)===77565);
 ck("fourteen_manifest_members",m.files_excluding_this_manifest.length===14);
 for(const x of m.files_excluding_this_manifest){ck("manifest_"+x.path,H.sha256(f[x.path])===x.sha256&&H.utf8(f[x.path]).length===x.bytes);}
 ck("exact_manifest58a532",H.sha256(f["manifest.json"]).startsWith("58a532db"));
 ck("sixteen_tree_rows",input.tree_entries.length===16&&m.published_files_including_root_workflow===16);
 for(const x of input.tree_entries){
   const rel=x.path===m.workflow_path?"workflow.yml.txt":x.path.slice(m.prefix.length+1);
   ck("tree_content_"+x.path,x.mode==="100644"&&x.type==="blob"&&x.content===f[rel]&&(x.path===m.workflow_path||x.path.startsWith(m.prefix+"/")));
 }
 for(const[n,p]of Object.entries(input.runtime_pins)){
  ck("runtime_pin_"+n,H.sha256(f[n])===p.sha256&&H.utf8(f[n]).length===p.bytes);
  ck("workflow_pin_"+n,w.includes("'"+n+"':('"+p.sha256+"',"+p.bytes+")"));
 }
 ck("exact_original_artifact",JSON.stringify(d.original.artifact)===JSON.stringify({bytes:541178142,id:17855232578,name:"p196-exact488-completion35-51802970569-1",sha256:"ea9295528ce3d92458a297970f12b2c38cf4d89a51083725ea66362c3deacc6a"}));
 ck("exact_original_run_job_head",d.original.run_id===51802970569&&d.original.job_id===160150227511&&d.original.head==="b46b5169afd98dd2065fe1145de7f95cf5155805"&&d.original.attempt===1&&d.original.event==="push");
 ck("accepted501_unchanged",d.accepted_count===501&&d.accepted_count_changed===false&&m.new_proof_or_intake_calls===0);
 ck("custody_fields_unobserved",["custody_run_id","custody_job_id","envelope_artifact_id","envelope_artifact_sha256"].every(k=>d[k]===null));
 ck("new_separate_branch",d.activation_branch==="research/ffba-original35-byte-custody-20261224"&&d.original.branch==="research/ffba-completion35-20261224");
 ck("root_only_activation_contract",a.activation_owner==="root"&&a.review_required===true&&a.maximum_branch_creates===1&&a.maximum_workflow_attempt===1&&a.maximum_original_archive_download_calls_in_job===1);
 ck("root_absence_gates_retained",a.fresh_branch_absence_check_required&&a.fresh_head_run_absence_check_required&&a.actual_head===null);
 ck("no_manual_or_chained_workflow_trigger",!w.includes("workflow_dispatch")&&!w.includes("workflow_run:"));
 ck("one_branch_filter",w.includes("- "+d.activation_branch)&&w.split("- "+d.activation_branch).length===2);
 ck("read_only_github_permissions",w.includes("  contents: read\n  actions: read")&&!w.includes(": write"));
 ck("checkout_credentials_not_persisted",w.includes("persist-credentials: false"));
 ck("context_guard_repository_branch_event_attempt",["GITHUB_REPOSITORY","GITHUB_REF","GITHUB_EVENT_NAME","GITHUB_RUN_ATTEMPT"].every(x=>b.includes(x))&&b.includes("=='1'")&&b.includes("=='push'"));
 ck("fresh_separate_work_output_paths",b.includes("not work.exists() and not output.exists()")&&w.includes("--work \"$RUNNER_TEMP/p196_original35_custody_inputs\" --output \"$RUNNER_TEMP/p196_original35_custody_results\""));
 ck("downloader_hash_checked_before_import",b.indexOf("pin(helper)==data['pinned_downloader']")<b.indexOf("spec.loader.exec_module(module)"));
 ck("legacy_main_guard_not_called",h.endsWith('if __name__ == "__main__":\n    raise SystemExit(main())\n')&&b.includes("spec_from_file_location('p196_original35_pinned_downloader',helper)")&&!b.includes("module.main("));
 ck("only_legacy_safe_redirect_and_download_called",(b.match(/module\.[A-Za-z_]+\(/g)||[]).join("|")==="module.SafeRedirect(|module.download_artifact(");
 ck("one_payload_acquisition_call",(b.match(/module\.download_artifact\(/g)||[]).length===1);
 ck("no_retry_loop",!/(retry|sleep\(|while True)/.test(b));
 ck("metadata_response_oneMiB_bound",b.includes("raw=response.read(1024*1024+1)")&&b.includes("require(len(raw)<=1024*1024"));
 ck("actual_metadata_all_identity_checks",["actual['id']==artifact['id']","actual['name']==artifact['name']","actual['expired'] is False","actual['size_in_bytes']==artifact['bytes']","actual['digest']=='sha256:'+artifact['sha256']","actual['workflow_run']['id']==original['run_id']","actual['workflow_run']['head_sha']==original['head']","actual['workflow_run']['head_branch']==original['branch']"].every(x=>b.includes(x)));
 ck("exact_downloader_body904ed9",H.sha256(h)==="904ed9a93afd0451d2ce4c894a4738cce52cabbc2d9759cbac70f492dd384fbb"&&H.utf8(h).length===19237);
 ck("redirect_strips_auth_off_api_host",h.includes('urllib.parse.urlsplit(newurl).hostname != "api.github.com"')&&h.includes('new.remove_header("Authorization")'));
 ck("download_stream_pinned_size_and_hash",h.includes('if size > artifact["size_in_bytes"]:')&&h.includes('size != artifact["size_in_bytes"] or h.hexdigest() != artifact["sha256"]'));
 ck("download_atomic_replace_and_partial_cleanup",h.includes("os.replace(tmp, destination)")&&h.includes("if tmp.exists():\n            tmp.unlink()"));
 ck("fresh_downloader_result_required",b.includes("status=='DOWNLOADED_EXACT_ZIP'"));
 ck("gzip_opaque_deterministic_header",b.includes("gzip.GzipFile(filename='',mode='wb',fileobj=target,compresslevel=9,mtime=0)"));
 ck("stream_chunks_oneMiB",b.includes("CHUNK=1024*1024")&&b.includes("source.read(CHUNK)")&&b.includes("restored.read(CHUNK)"));
 ck("source_rehashed_during_compression",b.includes("size<=artifact['bytes']")&&b.includes("size==artifact['bytes'] and h.hexdigest()==artifact['sha256']"));
 ck("gzip_finish_flush_fsync_before_hash",b.indexOf("os.fsync(target.fileno())")<b.indexOf("envelope=pin(partial)"));
 ck("smaller_and_500MiB_final_envelope",b.includes("envelope['bytes']<artifact['bytes']")&&b.includes("envelope['bytes']<=data['envelope_max_bytes']")&&d.envelope_max_bytes===524288000);
 ck("complete_gzip_roundtrip_before_publish",b.indexOf("phase='verify_lossless_roundtrip'")<b.indexOf("partial.replace(final)")&&b.includes("Gzip roundtrip differs"));
 ck("restored_byte_count_bounded_before_hash",b.includes("Gzip expands beyond the pinned original")&&b.includes("roundtrip={'bytes':size,'sha256':h.hexdigest(),'gzip_crc_checked':True}"));
 ck("new_programs_no_zip_parser",![b,r].some(t=>/import zipfile|ZipFile\(|scan_zip\(|verify_sources\(/.test(t)));
 ck("new_programs_no_subprocess_or_proof_calls",![b,r,w].some(t=>/subprocess|Popen\(|lake build|lean4checker|intake_reuse|gate_targets\(/.test(t)));
 ck("upload_opaque_envelope_output_only",w.includes("path: ${{ runner.temp }}/p196_original35_custody_results")&&!w.includes("path: ${{ runner.temp }}/p196_original35_custody_inputs"));
 ck("no_credential_value_serialized",!b.includes("print(token")&&!b.includes("repr(token")&&!b.includes("report['token']")&&!b.includes("traceback"));
 ck("token_scope_only_custody_step",(w.match(/P196_GITHUB_TOKEN:/g)||[]).length===1&&w.includes("P196_GITHUB_TOKEN: ${{ github.token }}"));
 ck("failure_sanitized_class_status",b.includes("error_class=type(exc).__name__")&&b.includes("if isinstance(exc,urllib.error.HTTPError):report['http_status']=exc.code")&&b.includes("raise SystemExit(1)"));
 ck("final_report_always_written",b.includes("finally:\n        report['elapsed_seconds']")&&b.includes("save_json(output/'report.json',report)"));
 ck("pre_download_incomplete_receipt",b.indexOf("save_json(output/'report.json',report)")<b.indexOf("module.download_artifact("));
 ck("blocking_preflight_first",w.indexOf("id: controls")<w.indexOf("id: custody")&&!w.includes("continue-on-error"));
 ck("complete_failure_evidence_always",(w.match(/if: always\(\)/g)||[]).length===2&&w.includes("BEGIN_FULL_RECEIPT ")&&w.includes("observed_steps.json")&&w.includes("execution.log"));
 ck("no_failure_acceptance_promotion",b.includes("accepted_count_changed':False")&&b.includes("original_proof_run_reexecuted':False")&&w.includes("NO_NEW_ACCEPTANCE"));
 ck("fixed_resource_bounds",["timeout-minutes: 20","timeout-minutes: 15","ulimit -v 1048576","ulimit -t 900","set -euo pipefail"].every(x=>w.includes(x)));
 ck("outer_artifact_no_second_compression",w.includes("compression-level: 0")&&w.includes("retention-days: 90")&&w.includes("if-no-files-found: error"));
 ck("restore_native_not_invoked_in_workflow",!w.includes('python3 "$P196_PACKET/restore_original.py"'));
 ck("restore_literal_original_hash_size",r.includes("original['id']==17855232578 and original['bytes']==541178142")&&r.includes(d.original.artifact.sha256));
 ck("restore_gzip_envelope_and_report_pins",r.includes("pin(source)=={k:report['envelope'][k] for k in ('bytes','sha256')}")&&r.includes("'custody_report':pin(report_path)"));
 ck("restore_fresh_paths_exclusive_partial",r.includes("not out.exists() and not partial.exists() and not receipt.exists()")&&r.includes("partial.open('xb')"));
 ck("restore_bounded_stream_and_atomic_final",r.includes("size<=original['bytes']")&&r.includes("h.hexdigest()==original['sha256']")&&r.includes("partial.replace(out)"));
 ck("restore_no_network_or_zip_members",!/^import urllib|^from urllib|ZipFile\(|scan_zip\(/m.test(r)&&r.includes("'network_calls':0")&&r.includes("'zip_member_reads':0"));
 ck("historical_unknown_transfers_retained",["history/first_unknown_transfer.json","history/second_unknown_transfer.json","history/availability_before_recovery.json","history/supported_transfer_diagnosis.json"].every(x=>f[x]&&JSON.parse(f[x])));
 ck("conservative_size_limit_not_documentation_claim",d.envelope_bound_note.includes("not a claimed documented connector size limit"));
 ck("author_AST_and_text_checks_only",JSON.parse(f["source_validation.json"]).status==="PASS_SOURCE_CHECKS_ONLY"&&JSON.parse(f["source_validation.json"]).program_executions===0);
 return {schema:"p196-original35-byte-carrier-independent-text-validation/v1",status:checks.every(x=>x.pass)?"PASS_TEXT_AND_MECHANISM_REVIEW":"FAIL",checks,check_count:checks.length,reviewer_execution:{python_imports:0,python_executions:0,network:0,artifact_downloads:0,gzip:0,zip_member_reads:0,intake:0,compiler:0,proof:0,ref_actions:0}};
}

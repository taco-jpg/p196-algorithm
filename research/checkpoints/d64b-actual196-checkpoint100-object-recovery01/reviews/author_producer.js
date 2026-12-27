return function(I,H){
const rows=[],c=(name,ok)=>rows.push({name,pass:!!ok}),eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b),pe=(a,b)=>a&&b&&["bytes","sha256","git_blob"].every(k=>a[k]===b[k]);
const C="d64b-actual196-checkpoint100-object-recovery01",R="research/checkpoints/"+C,F=I.files;
const get=n=>F[R+"/"+n].body,js=n=>JSON.parse(get(n));
c("input_schema",I.schema==="d64b-checkpoint100-object-recovery-runtime-author-input-v1");c("case_root",I.case_id===C&&I.root===R);c("base_files",Object.keys(F).length===11);
for(const [p,f]of Object.entries(F)){c(p+".identity",pe(H.hashes(f.body),f.pin));c(p+".mode",f.mode==="100644");c(p+".path",p.startsWith(R+"/")||p===".github/workflows/"+C+".yml");}
c("old_plan_identity",pe(H.hashes(I.prior_plan.body),I.prior_plan.pin));c("old_result_identity",pe(H.hashes(I.prior_plan_result.body),I.prior_plan_result.pin));
const old=JSON.parse(I.prior_plan.body),result=JSON.parse(I.prior_plan_result.body),P=js("input.json"),M=js("runtime_manifest.json"),K=js("root_release_contract.json"),E=get("extract.py"),B=get("publish.py"),W=F[".github/workflows/"+C+".yml"].body;
c("reuse_322",result.passes===322&&result.failures===0&&result.status==="PASS_INERT_METADATA_PLAN");
c("exact_old_member_input",pe(F[R+"/input.json"].pin,old.plan));c("input_inert",P.actions.execution_authorized===false);
c("manifest_schema",M.schema==="d64b-checkpoint100-object-recovery-runtime-manifest-v1");c("manifest_case",M.case_id===C&&M.repository==="taco-jpg/p196-algorithm");
c("manifest_parent",M.sole_parent.commit==="0ae6850990d02357db94db86282372b9fbede8d1"&&M.sole_parent.tree==="b2f177e74a311223e198be860f4b916ae8a360cd");c("manifest_branch",M.branch==="research/"+C);
for(const [k,n]of Object.entries({extractor:"extract.py",publisher:"publish.py"}))c("manifest_program_"+k,pe(M.programs[k],F[R+"/"+n].pin));
c("manifest_workflow",pe(M.programs.workflow,F[".github/workflows/"+C+".yml"].pin));c("manifest_input",pe(M.input,F[R+"/input.json"].pin));c("manifest_no_authority",M.execution_authorized===false&&M.physical_status==="OFFLINE_NO_PROBE");
c("manifest_scope",eq(M.scope,{required_parent_modules:51,existing_durable_pack_modules:1,recovery_candidates:25,remaining_unlocated:25,max_total_available_after_success:26,archives:4,required_members:80,max_members:89,git_blobs_max:160,full_readbacks_max:160,compiler:0,solver:0,ref_mutations:0,job_log_requests:0}));
c("manifest_budget",eq(M.budgets,{extractor:{address_space_bytes:2147483648,cpu_seconds:600,wall_seconds:600,cpu_affinity_count:1},publisher:{address_space_bytes:2147483648,cpu_seconds:600,wall_seconds:900,cpu_affinity_count:1},workflow_job_minutes:35,extract_step_minutes:12,publish_step_minutes:17}));
c("manifest_control_count",Object.keys(M.control_files).length===9);for(const [p,v]of Object.entries(M.control_files))c("manifest."+p,pe(v.pin,F[p].pin)&&v.mode===F[p].mode&&v.role===F[p].role);
c("contract_schema",K.schema==="d64b-checkpoint100-object-recovery-root-contract-v1"&&K.required_release_schema==="d64b-checkpoint100-object-recovery-root-release-v1");c("contract_not_release",K.grants_authority===false);
for(const n of ["extract.py","publish.py","input.json"])c("contract_control_"+n,pe(K.expected_fields.controls[n],F[R+"/"+n].pin));
c("contract_workflow",pe(K.expected_fields.workflow,M.programs.workflow));c("contract_manifest",pe(K.runtime_manifest,F[R+"/runtime_manifest.json"].pin));
c("contract_future_files",eq(K.candidate_rules.root_additions,M.future_root_files)&&eq(M.future_root_files,[R+"/reviews/independent_runtime_review.json",R+"/root_release.json"]));
c("contract_activation",K.candidate_rules.activation_limit===1&&K.candidate_rules.force===false&&K.candidate_rules.main_mutation===false&&K.candidate_rules.all_modes==="100644");
c("contract_budgets",K.expected_fields.original_archive_requests===4&&K.expected_fields.credential_free_storage_gets===4&&K.expected_fields.automatic_retries===0&&K.expected_fields.git_blob_posts_max===160&&K.expected_fields.git_blob_readbacks_max===160);
c("contract_fresh_guards",eq(K.expected_fields.fresh_artifact_guards,P.archives.map(a=>({id:a.id,bytes:a.bytes,sha256:a.sha256,run_id:a.run_id,job_id:a.job_id,attempt:a.attempt,head:a.head,expired:false,run_conclusion:"success",job_conclusion:"success"}))));
for(const [name,code]of [["extractor",E],["publisher",B]]){c(name+".no_execution_primitives",!/\b(?:exec|eval)\s*\(|\bsubprocess\b|\bos\.system\s*\(|\bos\.exec/.test(code));c(name+".no_solver_or_compiler_import",!/\b(?:pysat|cadical|lake)\b|\bimport\s+lean\b/.test(code));c(name+".literal_case_or_import",name==="extractor"?code.includes('CASE = "'+C+'"'):code.includes("from extract import CASE, REPO, ROOT, OUT"));c(name+".entrypoint_guard",code.includes('if __name__ == "__main__":'));c(name+".limits",code.includes("resource.RLIMIT_AS, (2 * 1024**3, 2 * 1024**3)")&&code.includes("resource.RLIMIT_CPU, (600, 600)")&&code.includes('os.sched_setaffinity(0, {min(os.sched_getaffinity(0))})'));}
const section=(code,name)=>{let s=code.indexOf("\ndef "+name+"(");if(s<0)s=code.indexOf("def "+name+"(")-1;const end=code.indexOf("\ndef ",s+2);return code.slice(s+1,end<0?code.length:end);};

const api=section(E,"api_redirect"),down=section(E,"download"),z=section(E,"safe_zip"),read=section(E,"read_selected"),xa=section(E,"extract_archive"),obj=section(E,"preserve_object"),rg=section(E,"release_guard"),em=section(E,"main");
const checks={
 "api.counter_guard":api.includes('STATE["artifact_api_gets"] < 4'),
 "api.intent_before_request":api.indexOf('STATE["artifact_api_gets"] += 1')<api.indexOf("urllib.request.Request(")&&api.indexOf("write_state()")<api.indexOf(".open(req"),
 "api.endpoint_literal":api.includes('"/actions/artifacts/" + str(spec["id"]) + "/zip"')&&api.includes('spec["download_endpoint"] == endpoint'),
 "api.auth_host":api.includes('"https://api.github.com/repos/" + REPO'),
 "api.no_redirect":api.includes("build_opener(NoRedirect)")&&E.includes("def redirect_request")&&E.includes("return None"),
 "api.exact302":api.includes("if exc.code != 302:"),
 "api.https":api.includes('u.scheme == "https"')&&api.includes("not u.username and not u.password")&&api.includes("u.port in (None, 443)"),
 "api.storage_allowlist":api.includes('".blob.core.windows.net"')&&api.includes('".actions.githubusercontent.com"')&&api.includes('".githubusercontent.com"')&&api.includes('".amazonaws.com"'),
 "api.no_signed_url_log":api.includes('"location_sha256"')&&api.includes('"authorization_forwarded": False')&&!api.includes('print(location)'),
 "download.counter_guard":down.includes('STATE["credential_free_storage_gets"] < 4'),
 "download.intent_before_request":down.indexOf('STATE["credential_free_storage_gets"] += 1')<down.indexOf("urllib.request.Request("),
 "download.fresh_no_auth_request":down.includes('urllib.request.Request(location, headers={"User-Agent": CASE})'),
 "download.no_redirect":down.includes("build_opener(NoRedirect)")&&down.includes("response.status == 200"),
 "download.exact_size_sha":down.includes('count <= spec["bytes"]')&&down.includes('count == spec["bytes"] and digest.hexdigest() == spec["sha256"]'),
 "download.raw_zip":down.includes('OUT / "raw_archives"')&&down.includes('path.open("xb")'),
 "http.error_saved":E.includes("def retain_http_error")&&E.includes('retain_http_error(exc, "artifact_api")')&&E.includes('retain_http_error(exc, "storage_get")'),
 "zip.entry_bound":z.includes("len(infos) <= 10000"),
 "zip.duplicates":z.includes("name not in seen"),
 "zip.no_symlink":z.includes("stat.S_IFMT(i.external_attr >> 16) in (0, stat.S_IFREG, stat.S_IFDIR)"),
 "zip.no_traversal":z.includes('".." not in p.parts')&&z.includes('not name.startswith("/")'),
 "zip.no_encryption":z.includes("not (i.flag_bits & 1)"),
 "zip.compression":z.includes("zipfile.ZIP_STORED, zipfile.ZIP_DEFLATED"),
 "zip.no_extractall":!E.includes(".extractall(")&&!E.includes(".extract("),
 "member.exact_lookup":read.includes("name in infos and not infos[name].is_dir()"),
 "member.size_bound":read.includes('info.file_size <= limits["per_member_bytes"]'),
 "member.total_bound":read.includes('STATE["selected_bytes"] + info.file_size <= limits["total_selected_bytes"]'),
 "member.metadata_bound":read.includes('STATE["metadata_bytes"] + info.file_size <= limits["total_metadata_bytes"]'),
 "member.actual_length":read.includes("len(raw) == info.file_size and not f.read(1)"),
 "metadata.selected_only":xa.includes('for name in spec["metadata_members"]:'),
 "metadata.full_publication":xa.includes('publish_file("metadata/" + str(spec["id"]) + "/" + name, raw'),
 "a6.original_run_head":xa.includes('manifest["source_commit"] == spec["head"]')&&xa.includes('str(manifest["run_id"]) == str(spec["run_id"])')&&xa.includes('str(manifest["run_attempt"]) == str(spec["attempt"])'),
 "a6.report_sha":xa.includes('manifest["report_sha256"] == pins(report_raw)["sha256"]'),
 "a6.ledger_sha":xa.includes('binding["ledger_sha256"] == pins(ledger_raw)["sha256"]'),
 "a6.original_acceptance":xa.includes('rec["computed_kernel_key"] == row["accepted_key"]')&&xa.includes('rec["reported_kernel_key"] == row["accepted_key"]')&&xa.includes('ledger.get(module) == row["accepted_key"]'),

 "export.schema":xa.includes('manifest["schema"] == spec["receipt_schema"]'),
 "export.source_commit":xa.includes('manifest["source_commit"] == spec["report_source_commit"]'),
 "export.module_set":xa.includes('set(exported) == {r["module"] for r in spec["modules"]}'),
 "export.full_toolchain":xa.includes('report.get("toolchain") == toolchain_text'),
 "report.passed":section(E,"report_guard").includes('report.get("status") == "passed"'),
 "report.accepted_key":xa.includes('accepted.get(module) == row["accepted_key"]'),
 "source.exact":xa.includes('matches(source, row["source"])'),
 "object.exact_when_known":xa.includes('matches(obj, row["object"])'),
 "trace.required":xa.includes('not row["trace_required"] or trace is not None'),
 "trace.original_exact":xa.includes('matches(trace, row["trace"])'),
 "trace.accepted_presence":xa.includes('("module.trace" in files) == (trace is not None)'),
 "accepted.key_formula":xa.includes('hashlib.sha256(toolchain_text.encode())')&&xa.includes("key.update(obj)")&&xa.includes("key.update(trace)")&&xa.includes('key.hexdigest() == row["accepted_key"]'),
 "object.no_replay":obj.includes('"kernel_replay": False, "mathematical_credit": 0'),
 "object.full_identity":obj.includes("object_pin = pins(obj)")&&obj.includes('"object": object_pin'),
 "object.deterministic_gzip":obj.includes("gzip.compress(obj, compresslevel=6, mtime=0)"),
 "object.compressed_budget":obj.includes('STATE["compressed_object_bytes"] <= 67108864'),
 "object.part_bound":obj.includes("compressed[i:i + 786432]"),
 "object.full_parts":obj.includes('base64.b64encode(chunk).decode("ascii")')&&obj.includes('"part_count": len(chunks)')&&obj.includes('"compressed": compressed_pin')&&obj.includes('"part_raw": pins(chunk)'),
 "root.repository":rg.includes('os.environ.get("GITHUB_REPOSITORY") == REPO'),
 "root.literal_branch":rg.includes('"refs/heads/research/" + CASE'),
 "root.no_rerun":rg.includes('os.environ.get("GITHUB_RUN_ATTEMPT") == "1"'),
 "root.release":rg.includes('release["execution_authorized"] is True')&&rg.includes('release["independent_review_passed"] is True'),
 "root.control_hashes":rg.includes('matches((ROOT / name).read_bytes(), pin)'),
 "root.workflow_hash":rg.includes('matches(workflow.read_bytes(), release["workflow"])'),
 "root.peer_hash":rg.includes('matches(peer_raw, release["runtime_peer"])'),
 "root.fresh_guards":rg.includes('g["expired"] is False')&&rg.includes('g["run_conclusion"] == "success"')&&rg.includes('g["job_conclusion"] == "success"'),
 "root.complete_identity_guard":rg.includes('("bytes", "sha256", "run_id", "job_id", "attempt", "head")'),
 "extract.no_existing_root":em.includes('need(not OUT.exists()'),
 "extract.unique_intent":em.includes('write_new(OUT / "intent.json"'),
 "extract.wall600":em.includes("signal.alarm(600)"),
 "extract.sequential":em.includes('for spec in data["archives"]:')&&em.indexOf("path = download(spec, location)")<em.indexOf("extract_archive(spec, path"),
 "extract.stop_on_first_failure":em.includes('STATE["status"] = "FAILED_STOPPED_NO_RETRY"'),
 "extract.full25":em.includes('len(STATE["modules"]) == 25')&&em.includes('STATE["artifact_api_gets"] == 4 and STATE["credential_free_storage_gets"] == 4'),
 "extract.partial26of51":em.includes('["maximum_available_parent_count_after_durable_preservation"] = 26')&&em.includes('["required_parent_count"] = 51')&&em.includes('["compile_authorized"] = False'),
 "extract.publication_max":em.includes("len(PUBLIC) + 2 <= 160"),
 "extract.result_before_index":em.indexOf('result_raw = (OUT / "result.json").read_bytes()')<em.indexOf('write_new(OUT / "publication_index.json"')
};for(const [n,v]of Object.entries(checks))c(n,v);

const rq=section(B,"request"),pb=section(B,"publish"),sf=section(B,"safe_file"),bm=section(B,"main");
const bc={
 "publisher.only_git_base":rq.includes('"https://api.github.com/repos/" + REPO + "/git/blobs"'),
 "publisher.post_only_literal":rq.includes('endpoint == base and JOURNAL["blob_posts"] < MAX_FILES'),
 "publisher.get_only_sha":rq.includes('endpoint.startswith(base + "/")')&&rq.includes('all(c in "0123456789abcdef"')&&rq.includes('== 40'),
 "publisher.no_auth_redirect":rq.includes("build_opener(NoRedirect)"),
 "publisher.intent_before_dispatch":rq.indexOf('"state": "DISPATCH_INTENT_RECORDED"')<rq.indexOf(".open(req"),
 "publisher.raw_before_parse":rq.indexOf('exclusive(PUB / ("%03d_%s.json"')<rq.indexOf("parsed = json.loads(raw)"),
 "publisher.raw_http_failure":rq.includes('"state": "RAW_HTTP_ERROR_SAVED"')&&rq.includes("no retry"),
 "publisher.max_constants":B.includes("MAX_FILES = 160")&&B.includes("MAX_BYTES = 2 * 1024 * 1024"),
 "publisher.post_sha":pb.includes('response.get("sha") == expected["git_blob"]'),
 "publisher.get_full":pb.includes('request("GET", base + "/" + expected["git_blob"]'),
 "publisher.size_encoding_sha":pb.includes('readback.get("encoding") == "base64"')&&pb.includes('readback.get("size") == len(raw)'),
 "publisher.full_readback":pb.includes('decoded == raw and pins(decoded) == expected'),
 "publisher.safe_file":sf.includes('not path.is_symlink()')&&sf.includes('path.resolve().is_relative_to(OUT.resolve())'),
 "publisher.same_release_guard":bm.includes("data, input_raw, release_raw, peer_raw = release_guard()"),
 "publisher.explicit_publication_release":bm.includes('release["publish_verified_bytes"] is True'),
 "publisher.no_existing_directory":bm.includes("need(not PUB.exists()"),
 "publisher.precompute_file_budget":bm.includes("len(files) + 2 <= MAX_FILES"),
 "publisher.all_files_before_mutation":bm.indexOf('for row in files:')<bm.indexOf('PUB.mkdir()')&&bm.indexOf('matches(raw, row["pin"])')<bm.indexOf('PUB.mkdir()'),
 "publisher.exact_raw_result":bm.includes('result["status"] == index["status"]'),
 "publisher.observed_original_limits":bm.includes('result["artifact_api_gets"] <= 4')&&bm.includes('result["credential_free_storage_gets"] <= 4'),
 "publisher.no_action_receipts":bm.includes('all(result[k] == 0 for k in ("compiler_invocations", "solver_invocations"'),
 "publisher.recovered_subset":bm.includes('allowed = {m["module"]: m for a in data["archives"] for m in a["modules"]}')&&bm.includes('row["source"] == expected["source"]'),
 "publisher.keys_and_no_credit":bm.includes('row["accepted_key"] == expected["accepted_key"]')&&bm.includes('row["mathematical_credit"] == 0 and row["kernel_replay"] is False'),
 "publisher.partial26of51":bm.includes('result["maximum_available_parent_count_after_durable_preservation"] == 26')&&bm.includes('result["required_parent_count"] == 51')&&bm.includes('result["compile_authorized"] is False'),
 "publisher.failed_partial_preserved":bm.includes('result["status"] == "FAILED_STOPPED_NO_RETRY"'),
 "publisher.unique_intent":bm.includes('exclusive(PUB / "intent.json"'),
 "publisher.wall900":bm.includes("signal.alarm(900)"),
 "publisher.final_manifest_readback":bm.includes('publish(manifest_raw, "publication/manifest.json", token)'),
 "publisher.actual_final_counts":bm.includes('JOURNAL["blob_posts"] == len(files) + 2')&&bm.includes('JOURNAL["blob_readbacks"] == len(files) + 2'),
 "publisher.small_completion":bm.includes('exclusive(PUB / "completion.json", jb(completion))'),
 "publisher.stop_no_retry":bm.includes('JOURNAL["status"] = "PUBLICATION_STOPPED_NO_RETRY"'),
 "publisher.no_download_call":!B.includes("api_redirect(")&&!B.includes("download(")&&!B.includes("extract_archive(")
};for(const [n,v]of Object.entries(bc))c(n,v);
for(const [n,v]of Object.entries({
 "workflow.literal_branch":W.includes("      - research/"+C),
 "workflow.job35":W.includes("    timeout-minutes: 35"),
 "workflow.extract12":W.includes("        timeout-minutes: 12"),
 "workflow.publish17":W.includes("        timeout-minutes: 17"),
 "workflow.checkout_no_credentials":W.includes("persist-credentials: false")&&W.includes("fetch-depth: 1"),
 "workflow.python312":W.includes("python-version: '3.12'"),
 "workflow.extract_once":W.split("run: python3 -B "+R+"/extract.py").length===2,
 "workflow.publish_once":W.split("run: python3 -B "+R+"/publish.py").length===2,
 "workflow.artifact_always":W.includes("      - name: Retain exact raw recovery evidence\n        if: always()"),
 "workflow.artifact_full":W.includes("path: "+R+"/recovery01/"),
 "workflow.artifact_error":W.includes("if-no-files-found: error"),
 "workflow.retention30":W.includes("retention-days: 30"),
 "workflow.token_limited_steps":W.split("GH_TOKEN: $").length===3,
 "workflow.no_dispatch_schedule":!W.includes("workflow_dispatch")&&!W.includes("schedule:"),
 "workflow.no_source_or_tool_install":!W.includes("lake ")&&!W.includes("lean ")&&!W.includes("pip install")&&!W.includes("git push"),
 "workflow.one_thread_env":W.includes("OMP_NUM_THREADS: '1'")&&W.includes("OPENBLAS_NUM_THREADS: '1'"),
 "readme.partial_explicit":get("README.md").includes("at most 26 of 51")&&get("README.md").includes("The other 25 remain held."),
 "readme.not_authorized":get("README.md").includes("All current files are inert."),
 "current_scope.no_actions":I.scope.metadata_comparison_only===true&&I.scope.python_programs_executed===false&&Object.entries(I.scope).filter(([k])=>!["metadata_comparison_only","python_programs_executed"].includes(k)).every(([,v])=>v===0),
 "reused_counts":eq(I.reuse,{plan_metadata_checks:322,prior_recovery_inventory:304,additional_archive_binding:213,checkpoint100_source:334})
}))c(n,v);
const passes=rows.filter(r=>r.pass).length;
return {schema:"d64b-checkpoint100-object-recovery-runtime-author-result-v1",status:passes===rows.length?"PASS_OWNER_STATIC_REQUIRES_INDEPENDENT_RUNTIME":"HOLD",checks:rows.length,passes,failures:rows.length-passes,rows,prior_plan_322_reused:true,prior_comparison_replay:false,python_execution:false,archive_downloads:0,original_log_requests:0,host_probes:0,compiler_invocations:0,solver_invocations:0,ref_operations:0};};
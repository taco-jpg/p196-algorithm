function validateCarrierSource(input) {
 const checks=[];
 function check(name,condition){checks.push({name,pass:Boolean(condition)});if(!condition)throw Error(name);}
 const {script,workflow,plan,run,jobs,artifacts,log,observation}=input;
 const job=jobs.jobs[0],artifact=artifacts.artifacts[0];
 check("exact diagnostic run",run.id===51771289274&&run.head_sha==="1941c2d67428e19b198246e1ccfb7292b106afa9"&&run.run_attempt===1&&run.conclusion==="failure");
 check("exact single diagnostic job",jobs.total_count===1&&jobs.jobs.length===1&&job.id===160049008678&&job.run_id===run.id&&job.head_sha===run.head_sha&&job.run_attempt===1&&job.conclusion==="failure");
 check("exact carrier artifact",artifacts.total_count===1&&artifacts.artifacts.length===1&&artifact.id===17843017738&&artifact.size_in_bytes===11962464&&artifact.digest==="sha256:2aca62fc88a9bebc28e263686a2b4510aa9e2b1f76448d8de58d11a591251092"&&artifact.workflow_run.id===run.id&&artifact.workflow_run.head_sha===run.head_sha&&artifact.expired===false);
 check("carrier upload count from original job log",/\b207 files\b/.test(log));
 check("actual HTTP403 publication error retained",log.includes("HTTP Error 403: Forbidden")&&log.includes("publish_small")&&log.includes("git/blobs"));
 check("original stage status remains unknown",observation.original_helper_dispatch==="UNKNOWN_PENDING_RETAINED_ORIGINAL_RECORDS"&&observation.original_official_acceptance===false);
 check("artifact bindings in plan",plan.carrier_run===run.id&&plan.carrier_job===job.id&&plan.carrier_source===run.head_sha&&plan.carrier_artifact===artifact.id&&plan.carrier_bytes===artifact.size_in_bytes&&"sha256:"+plan.carrier_sha256===artifact.digest);
 check("script reads carrier only",script.includes("RUN, JOB, ARTIFACT, SIZE, FILES = 51771289274, 160049008678, 17843017738, 11962464, 207")&&script.includes("need(ARTIFACT != ORIGINAL_ARTIFACT"));
 check("GET-only explicit HTTP methods",(script.match(/method='GET'/g)||[]).length===3&&!script.includes("method='POST'")&&!script.includes("method='PUT'")&&!script.includes("method='DELETE'"));
 check("no Git mutation endpoints",!script.includes("'/git/blobs'")&&!script.includes("'/git/trees'")&&!script.includes("'/git/refs'"));
 check("one outer ZipFile construction",(script.match(/zipfile\.ZipFile\(/g)||[]).length===1&&script.includes("with zipfile.ZipFile(archive) as carrier:"));
 check("one selected member read site",(script.match(/carrier\.read\(/g)||[]).length===1&&script.includes("need(not info.filename.endswith('.zip')"));
 check("no nested ZIP extraction or execution",!script.includes("extractall")&&!script.includes("subprocess")&&!script.includes("importlib")&&!script.includes("os.system")&&!script.includes("eval(")&&!script.includes("exec("));
 check("fixed current checkout anchors",script.includes("'home/runner/work/p196-algorithm/p196-algorithm/' + ORIGINAL_PACKAGE + '/execution_evidence/'")&&script.includes("'/' not in relative[len(prefix):]"));
 check("bounded directory and bytes",script.includes("len(files) == FILES")&&script.includes("sum(x.file_size for x in files) <= 128 * 1024**2")&&script.includes("0 <= info.file_size <= 16 * 1024**2")&&script.includes("sum(x.file_size for x in chosen) <= MAX_SELECTED"));
 check("exact carrier download pin",script.includes("count == SIZE and digest.hexdigest() == SHA")&&script.includes("count <= SIZE"));
 check("chunked exact base64 stdout",script.includes("PREFIX = 'P196_CARRIER_EXPORT '")&&script.includes("CHUNK = 3072")&&script.includes("base64.b64encode(raw[index * CHUNK:(index + 1) * CHUNK])"));
 check("per-file begin and end hashes",script.includes("'type': 'FILE_BEGIN'")&&script.includes("'type': 'FILE_END'")&&script.includes("'bytes': len(raw), 'sha256': sha(raw)"));
 check("raw byte preservation before export",script.indexOf("immutable(out / 'selected' / info.filename, raw)")<script.indexOf("record['exported_files'].append(export_bytes"));
 check("required retained diagnostic receipt",script.includes("need('original_official_intake_receipt.json' in {x.filename for x in chosen}"));
 check("partial-carrier absences not original absence",script.includes("'missing_does_not_prove_absence_from_original_artifact': True"));
 check("no proof acceptance arm",script.includes("'original_proof_acceptance': False")&&!script.includes("'original_proof_acceptance': True")&&script.includes("'original_stage_status': 'NOT_INTERPRETED'"));
 check("strict nonoptimized first activation",script.includes("__debug__ and sys.flags.optimize == 0")&&script.includes("os.environ.get('GITHUB_RUN_ATTEMPT') == '1'")&&script.includes("len(matches) == 1"));
 check("independent source review and dispatch",script.includes("fields(review, {**identity, **source_pins, 'status': REVIEW_STATUS}")&&script.includes("'independent_review_sha256': sha(review_raw)")&&script.includes("[p['sha'] for p in current['parents']] == [review['reviewed_commit']]"));
 check("fresh output only",script.includes("need(not out.exists() and not out.is_symlink()")&&script.includes("path.open('xb')"));
 check("GET authorization not forwarded to storage",script.includes("urllib.request.Request(location, method='GET')")&&!script.includes("urllib.request.Request(location, headers="));
 check("read-only workflow permissions",workflow.includes("permissions:\n  contents: read\n  actions: read\n")&&!workflow.includes("contents: write"));
 check("single reviewed workflow command",workflow.includes("run: python -B -E "+plan.package+"/export_saved_diagnostic.py")&&!workflow.includes("workflow_dispatch"));
 check("preserve failure output",workflow.includes("if: always()")&&workflow.includes("include-hidden-files: true")&&workflow.includes("retention-days: 30"));
 check("no original download or scan scope",plan.original_artifact_downloads===0&&plan.nested_original_archive_scans===0&&plan.retained_original_artifact.download_permitted===false&&plan.retained_original_artifact.scan_permitted===false&&plan.git_write_calls===0&&plan.proof_calls===0);
 return {schema:"p196-joint-carrier-export-static-source-validation-v1",status:"PASS_STATIC_SOURCE_AND_EXISTING_PROVIDER_BINDINGS_ONLY",check_count:checks.length,checks,python_or_reader_execution:0,carrier_downloads:0,archive_scans:0,proof_calls:0,original_stage_status:"UNKNOWN",P196:"UNRESOLVED"};
}

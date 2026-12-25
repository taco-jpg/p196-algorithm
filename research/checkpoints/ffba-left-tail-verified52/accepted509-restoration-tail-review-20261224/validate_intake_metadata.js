function validateAdapter(inputs,H){
const checks=[],J=JSON.parse,canonical=v=>Array.isArray(v)?v.map(canonical):v!==null&&typeof v==="object"?Object.fromEntries(Object.keys(v).sort().map(k=>[k,canonical(v[k])])):v,eq=(a,b)=>JSON.stringify(canonical(a))===JSON.stringify(canonical(b));
function check(name,ok){checks.push({name,passed:!!ok});}
const s=inputs.adapter,c=J(inputs.config),contract=J(inputs.evidence["recovery_contract.json"]),core=J(inputs.evidence["accepted509_core.json"]),authority=J(inputs.evidence["original_authority.json"]),manifest=J(inputs.evidence["original37_source_manifest.json"]);
check("Config exact digest embedded",s.includes('CONFIG_SHA="'+H.sha256(inputs.config)+'"'));
check("All19 evidence files present",Object.keys(c.evidence_files).length===19&&eq(Object.keys(c.evidence_files).sort(),Object.keys(inputs.evidence).sort()));
for(const[p,pin]of Object.entries(c.evidence_files))check("Evidence exact "+p,H.sha256(inputs.evidence[p])===pin.sha256&&H.utf8(inputs.evidence[p]).length===pin.bytes);
check("Config accepted509 identity",c.schema==="p196-exact509-restored-directory-bindings/v1"&&c.accepted_count===509&&c.previous_count===506);
check("Exact authority/core bindings",c.core509_sha256===contract.core509_sha256&&c.core506_sha256===contract.core506_sha256&&c.authority_sha256===H.sha256(inputs.evidence["original_authority.json"]));
check("Recovery prerequisite pins",c.recovery_contract_sha256===H.sha256(inputs.evidence["recovery_contract.json"])&&c.restoration_helper_sha256===H.sha256(inputs.evidence["restore_native37_objects.py"]));
check("New metadata rows pinned",c.restored_rows_sha256===H.sha256(inputs.evidence["restored509_rows.json"]));
check("No false original artifact compatibility fields",c.checkpoint.compatibility_artifact_id===null&&c.checkpoint.compatibility_artifact_bytes===null&&c.checkpoint.compatibility_artifact_sha256===c.recovery_contract_sha256&&c.checkpoint.compatibility_artifact_sha_meaning==="FROZEN_RECOVERY_CONTRACT_NOT_ARCHIVE_OR_ORIGINAL_CHECKPOINT");
check("Original actual paths retained",c.checkpoint.original_work_path===contract.original_work_path&&c.checkpoint.original_runtime_path===contract.original_runtime_path);
check("Dynamic actual restoration manifest is explicit",c.checkpoint.actual_payload_manifest_pinned_by_actual_restoration_receipt===true&&c.checkpoint.expected_payload_files===1018);
check("Prepare executes no proof/archive",c.accepted_proofs_to_compile_in_prepare===0&&c.accepted_objects_to_replay===0&&c.archive_reads_in_prepare===0&&c.new_mathematical_acceptance===false);
check("Three prerequisite compilations separately declared",c.prior_restoration_accepted_source_compilations===3&&c.prior_restoration_official_replays===0);
check("No premature current runtime claim",c.current_adapter_runtime_metadata_validated===false&&c.resource_limits_changed===false&&c.unavailable_native_metadata_is_not_reconstructed===true);
check("Original37 source totals",c.original37.selected_modules===manifest.targets.length&&c.original37.selected_endpoints===manifest.endpoint_audit_count&&c.original37.selected_modules===36&&c.original37.selected_endpoints===83);
check("Original37 exact passed modules",eq(c.original37.passed,core.pairs.slice(506).map(r=>r.module))&&c.original37.passed_endpoints===6);
check("Original37 failed/blocked retained",c.original37.failed_count===3&&c.original37.blocked_count===30&&c.original37.whole_gate_passed===false&&c.original37.gate_body_available===false);
check("Unaccepted original37 names exact",eq(c.original37.unaccepted_modules,authority.unaccepted_original37_modules)&&c.original37.unaccepted_modules.length===33);
check("Original gate/plan/intake identities",c.original37.gate_sha256===core.original_gate_receipt_sha256&&c.original37.plan_sha256===core.original_plan_sha256&&c.original37.intake_sha256===core.original_intake_sha256);
for(const row of inputs.original506_helper_rows){check("Unchanged original506 helper "+row.path,H.gitBlobOfText(inputs.evidence[row.path],H.utf8)===row.sha&&H.utf8(inputs.evidence[row.path]).length===row.size);}
const api={"prepare":"def prepare(args):","read_intake":"def read_intake(work,intake_sha256):","accepted_rows":"def accepted_rows(work=None):","check_context":"def check_context(root,rows,parser):","evidence_pins":"def evidence_pins():","json_pin":"def json_pin(path,wanted):","main":"def main():"};
for(const[n,line]of Object.entries(api))check("Preserved public API "+n,H.extract(s,n).split("\n")[0]===line);
check("Parser/builder materialization paths",s.includes('PARSER_RELATIVE="helpers/lean_source.py"')&&s.includes('BUILDER_RELATIVE="helpers/build.py"')&&s.includes('"parser_relative_path":"evidence/"+PARSER_RELATIVE'));
check("Helper export aliases present",s.includes("helpers=history_helpers.helpers")&&s.includes("prior=helpers")&&s.includes("original=helpers.original")&&s.includes("BUILD_SHA,PARSER_SHA,LIMITS=helpers.BUILD_SHA,helpers.PARSER_SHA,helpers.LIMITS"));
check("All frozen evidence pinned before helper import",s.indexOf('for _relative,_pin in CONFIG["evidence_files"].items():')<s.indexOf("_spec.loader.exec_module(history_helpers)"));
check("Original helper import guards prevent CLI entrypoints",["helpers/reuse235_runner.py","helpers/previous_reuse224.py","helpers/original_runner.py"].every(p=>inputs.evidence[p].includes('if __name__ == "__main__":\n    main()')));
check("Inherited parser loader clears argv",H.extract(inputs.evidence["helpers/original_runner.py"],"load_python").includes("sys.argv = [str(path)]"));
check("No compiler/archive/replay site in adapter",!/\bsubprocess\b|ZipFile\s*\(|\bzipfile\b|\.build\(|run_process\(|gate_targets\(|exact_zip_bytes\(|copy_cohort_history\(/.test(s));
check("Only parser loaded dynamically inside prepare/read_intake",(s.match(/prior\.load_python\(/g)||[]).length===2&&s.includes('prior.load_python(HERE/PARSER_RELATIVE,PARSER_SHA,"p196_accepted509_parser")')&&s.includes('prior.load_python(HERE/PARSER_RELATIVE,PARSER_SHA,"p196_accepted509_recheck_parser")'));

const markers=[
['Original authority, no full-gate reconstruction','and authority["original_gate"]["body_available"] is False'],
['Ordered accepted509 projection','and projection(rows)==core["pairs"] and projection(rows[:506])==prior_core["pairs"]'],
['Exact canonical paths','row["source_relative"]==rel+".lean" and row["object_relative"]==rel+".olean"'],
['Exact per-row provenance','require(row["acceptance_authority"]==expected,"Accepted-row provenance differs")'],
['Parent traversal rejected','require(".." not in path.parts,"Parent traversal is not allowed")'],
['Input ancestry rejects symlinks','require(not p.is_symlink(),"Symlink in input/output ancestry")'],
['Local copy stays within source root','require(path.is_file() and root in path.resolve().parents,'],
['Each copied file exact size','require(path.stat().st_size==pin["bytes"],"Restored member size differs")'],
['Each copied file exact hash','return pinned(path,pin["sha256"])'],
['Metadata bounded','path.stat().st_size<=4*1024*1024'],
['Receipt requires exact restoration status','and receipt["status"]=="RESTORED_EXACT_ORIGINAL_NATIVE37_OBJECTS"'],
['Receipt helper hash','and receipt["helper_sha256"]==CONFIG["restoration_helper_sha256"]'],
['Receipt contract','and receipt["contract_sha256"]==RECOVERY_CONTRACT_SHA'],
['Receipt exact core','and receipt["core509_sha256"]==CORE509_SHA'],
['Receipt preserved acceptance report','and receipt["acceptance_report_sha256"]==CONFIG["acceptance_report_sha256"]'],
['Missing gate disclosed in receipt','and receipt["original_gate_body_available"] is False'],
['No original acceptance revalidation','and receipt["original_acceptance_revalidated_by_this_run"] is False'],
['Exactly three actual attempts','and receipt["accepted_source_compilations"]==receipt["accepted_source_compilation_attempts"]==3'],
['No prerequisite replay/credit','and receipt["official_replays"]==receipt["new_acceptances"]=='],
['Prior506 unchanged','and receipt["prior506_unchanged"] is True'],
['Historical metadata not reprocessed','and receipt["historical_metadata_not_reprocessed"] is True'],
['Stop/no-retry receipt','and receipt["failure_policy"]=="STOP_ON_FIRST_ERROR_OR_HASH_MISMATCH_NO_RETRY"'],
['Exact previous archive extraction scope','and receipt["prior506"]=={"files":1012,"pairs":506,"bytes":285454177,"archive_reads":1}'],
['Runtime manifest receipt pin','"manifest_sha256":"5e815ff6e9cc0103b0e54cd251810aadae9780b7f70d43b2b2f9b0bbe40c96b0"'],
['Runtime entries and implicit dirs','"entries":5116,"implicit_directories":["checker","checker/.lake"]'],
['Exact restoration target order','require(len(targets)==3 and [x["module"] for x in targets]==COHORT["passed"],'],
['Only successful objects consumed','require(rec["status"]=="MATCHED_ORIGINAL_OBJECT" and rec["exit_code"]==0'],
['Both observed and expected object hashes exact','and rec["expected_object_sha256"]==rec["observed_object_sha256"]==row["object_sha256"]'],
['Unchanged source and no process error','and rec["source_unchanged"] is True and rec["error_class"] is None'],
['Exact original command','and rec["command"]==[str(lean),"-j1","-o",str(obj),str(source)]'],
['Exact cwd/log path','and rec["cwd"]==str(root) and rec["log"]==name'],
['No checker/audit/acceptance per target','and rec["official_replays"]==rec["new_endpoint_audit_processes"]==rec["new_acceptance"]==0'],
['All three log hashes checked','require(sha(path)==rec["log_sha256"],"Restoration log hash differs")'],
['Manifest digest required by actual receipt','require(digest(raw_manifest)==wanted and (manifest_sha is None or wanted==manifest_sha),'],
['Distinct new payload schema','require(manifest["schema"]=="p196-recovered509-original-byte-payload/v1"'],
['Payload no new acceptance','and manifest["kind"]=="RECOVERED_EXISTING_OBJECT_BYTES_NOT_NEW_ACCEPTANCE"'],
['Exact1018 payload member/hash set','require(set(files)==set(expected) and len(files)==1018'],
['Every original source/object hash pinned','and all(files[n]["sha256"]==v for n,v in expected.items())'],
['Manifest total checked','and manifest["total_bytes"]==sum(p["bytes"] for p in files.values())'],
['Prior506 exact member sizes','require(files[member["path"]]["bytes"]==member["bytes"],"Prior506 size differs")'],
['Three source sizes exact','CONFIG["evidence_files"][source_name]["bytes"]'],
['Three object sizes tied to actual receipt','and files["lean/"+row["object_relative"]]["bytes"]==rec["object_bytes"]'],
['Complete restored directory inventory','require(actual==set(manifest["files"])|set(metadata),'],
['New work nonoverlap','require(work!=frozen and work not in frozen.parents and frozen not in work.parents,'],
['New work fresh','require(not work.exists(),"Intake work must be fresh")'],
['Incomplete before copy','atomic_json(work/"prepare_status.json",{"status":"INCOMPLETE",'],
['Source imports checked before copy','validate_imports(parser,raw,row["imports"])'],
['Unaccepted objects rejected','require(name not in names and not (root/(name.replace(".","/")+".olean")).exists(),'],
['All context object members exact','=={r["object_relative"] for r in rows},"Unexpected object in accepted509 context")'],
['Proof context symlink rejection','require(not path.is_symlink(),"Symlink in accepted context")'],
['Full static evidence preserved','put(work/"evidence"/relative,pinned(HERE/relative,wanted))'],
['Actual restoration evidence copied','put(work/"evidence/restoration"/relative,local_bytes(checkpoint,relative,pin))'],
['Exact new core-derived rows saved','put(work/"accepted509.json",pinned(HERE/"restored509_rows.json",CONFIG["restored_rows_sha256"]))'],
['Prepare failure evidence retained','atomic_json(work/"prepare_status.json",{"status":"FAILED_INTAKE_EVIDENCE_PRESERVED",'],
['Full intake keyset and current fields checked','require(set(intake)==set(expected)|{"created_utc","accepted_manifest_sha256"}'],
['Restoration evidence rechecked on read_intake','receipt,manifest,metadata=restoration_records(work/"evidence/restoration",'],
['Accepted manifest exact frozen rows','and json_pin(work/"accepted509.json",intake["accepted_manifest_sha256"])==rows,'],
['All copied static evidence rechecked','pinned(work/"evidence"/relative,wanted)'],
['Context rechecked on read_intake','check_context(work/"lean",rows,parser)'],
['Prior three compilations remain distinct','"prior_restoration_accepted_source_compilations":3,'],
['No invented artifact ID','ARTIFACT_ID=None'],
['No invented artifact bytes','ARTIFACT_BYTES=None'],
['Compatibility SHA is contract','ARTIFACT_SHA=RECOVERY_CONTRACT_SHA'],
['No missing-rich-manifest reconstruction','"new_manifest_reconstructs_missing_original_rich_manifest":False']
];
for(const[name,lit]of markers)check(name,s.includes(lit));
const prep=H.extract(s,"prepare"),read=H.extract(s,"read_intake");
check("Restoration validated before output creation",prep.indexOf("restoration_records(checkpoint)")<prep.indexOf("work.mkdir("));
check("Incomplete marker before first payload write",prep.indexOf('"status":"INCOMPLETE"')<prep.indexOf('put(root/row["source_relative"],raw)'));
check("Success marker after context/evidence checks",prep.indexOf('"status":"PREPARED_NO_PROOF_EXECUTION"')>prep.indexOf('put(work/"accepted509.json"'));
check("read_intake returns only checked rows",read.indexOf("return rows")>read.indexOf('check_context(work/"lean",rows,parser)'));
const failed=checks.filter(r=>!r.passed);
return{schema:"p196-restored509-adapter-independent-static-validation/v1",status:failed.length?"FAIL":"PASS",execution_context:"CLOUD_V8_TEXT_AND_JSON_ONLY",check_count:checks.length,checks,failed,python_ast_or_import:false,adapter_execution:false,helper_execution:false,compiler_calls:0,checker_calls:0,archive_or_object_reads:0};
}
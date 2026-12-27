"use strict";
function reviewTwentiethBootstrapFailure(I,H){
 const F=I.files,J=k=>JSON.parse(F[k]),R=I.reference,A=JSON.parse(R.admission),K=J("reference/CASE59_ADMISSION_BINDING.json"),M=J("failure/r64-fourteen-three-nine-seven-twentieth-native-export-manifest.json"),P=J("failure/ORIGINAL_PROJECTION_RECEIPT.json"),Intake=J("failure/ROOT_ORIGINAL_FAILURE_INTAKE.json"),Acq=J("log/ORIGINAL_LOG_ACQUISITION_RECEIPT.json"),Run=J("failure/ACTUAL_TERMINAL_RUN_METADATA.json"),Jobs=J("failure/ACTUAL_TERMINAL_JOB_METADATA.json"),Boundary=J("failure/ROOT_FAILURE_BOUNDARY.json"),Projection=JSON.parse(R.projection_contract);
 const checks=[],add=(check,passed)=>checks.push({check,passed:!!passed}),same=(a,b)=>H.canon(a)===H.canon(b),fp=H.fingerprint;
 const head="22ff53f6992dae33eda88b7e3ac0d47267895346",job=Jobs.jobs[0],prefix="r64-fourteen-three-nine-seven-twentieth-bootstrap/";
 add("actual.run_identity",Run.id===52139994827&&Run.head_sha===head&&Run.run_attempt===1&&Run.workflow_id===470547075);
 add("actual.job_identity",Jobs.total_count===1&&Jobs.jobs.length===1&&job.id===161226459283&&job.run_id===Run.id&&job.head_sha===head&&job.run_attempt===1);
 add("actual.terminal_failure",Run.status==="completed"&&Run.conclusion==="failure"&&job.status==="completed"&&job.conclusion==="failure");
 add("actual.failed_bootstrap",job.steps.find(s=>s.number===3)?.name==="Preserve and verify exact sixty-input bootstrap"&&job.steps.find(s=>s.number===3)?.conclusion==="failure");
 add("actual.runtime_skipped",job.steps.find(s=>s.number===4)?.name==="Restore the exact previously exported runtime"&&job.steps.find(s=>s.number===4)?.conclusion==="skipped");
 add("actual.Lean_skipped",job.steps.find(s=>s.number===5)?.name==="Verify SevenTwentieth: one complete original17/14/five endpoint"&&job.steps.find(s=>s.number===5)?.conclusion==="skipped");
 add("actual.preservation_steps_pass",job.steps.find(s=>s.number===6)?.conclusion==="success"&&job.steps.find(s=>s.number===7)?.conclusion==="success");
 add("actual.route",Run.head_branch==="research/f86-fourteen-three-nine-seven-twentieth-native-20261225"&&job.head_branch===Run.head_branch);
 add("raw_log.whole_identity",fp(F["log/ORIGINAL_JOB_LOG.txt"]).bytes===314260&&fp(F["log/ORIGINAL_JOB_LOG.txt"]).sha256==="d1ee37f610765a39d2c1de38d887bc04b368148fad7241a7b1c3e4c86251e633");
 add("raw_log.binding",["bytes","sha256","git_blob_sha1","mode"].every(k=>fp(F["log/ORIGINAL_JOB_LOG.txt"])[k]===Intake.original_log_binding[k]&&Acq.binding[k]===Intake.original_log_binding[k]));
 add("raw_log.acquisition",Acq.owner==="Root64"&&Acq.original_request_attempts===1&&Acq.successful_original_acquisitions===1&&Intake.original_log_binding.acquisition_owner==="root"&&Intake.original_log_binding.original_acquisitions===1);
 add("raw_log.exit_one",F["log/ORIGINAL_JOB_LOG.txt"].includes("Process completed with exit code 1."));
 const trace=F["failure/r64-fourteen-three-nine-seven-twentieth-bootstrap.log"];
 add("diagnostic.exact",trace.includes("RuntimeError: Genuine actual Root Case admission differs")&&trace.includes("line 135, in validate_original_authority")&&trace.includes("line 623, in preflight")&&trace.includes("line 705, in main"));
 add("diagnostic.boundary",Boundary.status==="ACTUAL_BOOTSTRAP_FAILURE_BEFORE_NATIVE_STAGE"&&Boundary.controller_location==="run_gate.py:135 validate_original_authority"&&Boundary.native_run_json===null&&Boundary.compiled_new_object===null&&Boundary.native_process_counter===null&&Boundary.native_acceptance===false);
 const memberMatches=(p,s)=>M.members[p]?.bytes===fp(s).bytes&&M.members[p]?.sha256===fp(s).sha256;
 add("export.current_schema",M.schema==="p196-r64-fourteen-three-nine-seven-twentieth-evidence-export-v1"&&M.job_status==="failure");
 add("export.actual_controller",memberMatches(prefix+"run_gate.py",R.controller)&&fp(R.controller).sha256==="9f754d25b2023fb7d5afb00efd7c402bcc44eb04f7bda0d3a0fd3477926f867d");
 add("export.actual_Case_binding",memberMatches(prefix+"CASE59_ADMISSION_BINDING.json",F["reference/CASE59_ADMISSION_BINDING.json"]));
 add("export.actual_admission",memberMatches(prefix+"case_admission/ROOT_NATIVE_ACCEPTANCE.json",R.admission));
 add("export.actual60_manifest",memberMatches(prefix+"accepted_imports.json",R.manifest60)&&JSON.parse(R.manifest60).imports.length===60);
 add("guard.literal_owner_mismatch",R.controller.includes('acceptance["admission_owner"] == {"agent":64,"owner":"bowen"}')&&A.admission_owner==="Root64 / bowen"&&typeof A.admission_owner==="string");
 const atoms=[
 {atom:"previous59_bytes_equal",passed:memberMatches(prefix+"case_admission/ACCEPTED_PREVIOUS59_IMPORTS.json",R.previous59)&&memberMatches(prefix+"original59/accepted_imports.json",R.previous59)},
 {atom:"admission_exact_sha",passed:fp(R.admission).sha256==="c95b5c26ec4a60f55789b892617f6e1d104bd40e0f888f9f9a54d020bb539f8f"},
 {atom:"schema",passed:A.schema===1},
 {atom:"status",passed:A.status==="ROOT_ACCEPTED_EXACT_EIGHTEENTH_CASE_DECLARATION38_LOW_CARRY_NATIVE_ORIGINAL"},
 {atom:"native_acceptance",passed:A.native_acceptance===true},
 {atom:"admission_owner_dictionary",passed:same(A.admission_owner,{agent:64,owner:"bowen"})},
 {atom:"scope",passed:same(A.scope,{accepted_inputs_before:59,newly_admitted_modules:1,newly_admitted_full_endpoints:1,admitted_source_context_after:60,native_stages:3})},
 {atom:"supplier_limits",passed:same(A.limits,K.supplier_limits)},
 {atom:"source_control_authorities",passed:same(A.source_authority,K.source_control_authorities)},
 {atom:"actual_supplier_run",passed:same(A.actual,K.original_run)},
 {atom:"prior_compilations_zero",passed:A.prior_accepted_source_compilations===0},
 {atom:"prior_replays_zero",passed:A.prior_accepted_replays===0},
 {atom:"canonical_key_updates_zero",passed:A.canonical_key_updates===0},
 {atom:"main_or_canonical_ref_unchanged",passed:A.main_or_canonical_ref_changed===false}];
 add("guard.exactly_owner_fails",atoms.length===14&&same(atoms.filter(x=>!x.passed).map(x=>x.atom),["admission_owner_dictionary"]));
 add("guard.statement_scope",R.controller.split("\n")[134].includes("need(previous.read_bytes()")&&R.controller.split("\n")[149].includes("Genuine actual Root Case admission differs"));
 add("admitted_pool_unchanged_qualification",Boundary.accepted_pool===60&&Boundary.P196==="UNDECIDED"&&Boundary.source_change_requested===false);
 add("projection.two_saved_members",P.status==="PASS_COMPLETE_COMPACT_ORIGINAL_PROJECTION_DATA"&&P.file_count===2&&P.files.length===2&&P.recorded_job_status==="failure");
 function crc32(s){let c=0xffffffff;for(const byte of H.utf8(s)){c^=byte;for(let k=0;k<8;k++)c=(c>>>1)^((c&1)?0xedb88320:0);}return ((c^0xffffffff)>>>0).toString(16).padStart(8,"0");}
 for(const r of P.files){const body=F["failure/"+r.path],b=fp(body);add("member.whole:"+r.path,["bytes","sha256","git_blob_sha1"].every(k=>b[k]===r[k]));add("member.CRC:"+r.path,crc32(body)===r.crc32);add("member.modes:"+r.path,r.original_zip_mode===420&&r.original_permission_mode===420&&r.original_zip_mode_raw===33188);}
 add("projection.total_bytes",P.raw_bytes===P.files.reduce((n,r)=>n+r.bytes,0)&&P.raw_bytes===1205049);
 const missing=P.missing_files.map(x=>x.path),saved=P.files.map(x=>x.path);
 add("projection.exact_nine_partition",missing.length===7&&new Set(saved.concat(missing)).size===9&&same([...saved,...missing].sort(),[...Projection.expected_paths].sort())&&P.missing_files.every(x=>x.reason==="absent_from_preserved_original"));
 add("projection.native_absent",missing.every(p=>!Object.hasOwn(M.members,p))&&missing.some(p=>p.endsWith(".olean"))&&missing.some(p=>p.endsWith("/run.json"))&&missing.filter(p=>p.endsWith(".log")).length===3);
 add("projection.bootstrap_member_join",M.members[saved.find(p=>p.endsWith("bootstrap.log"))]?.sha256===P.files.find(r=>r.path.endsWith("bootstrap.log"))?.sha256);
 add("projection.receipt_exactly_retained",same(P,Intake.ledger.original_projection));
 add("archive.reported_only",Intake.full_archive_verification_claimed===false&&same(Intake.inner_archive_identity_reported_only,P.original_inner_archive)&&M.runtime_binary_archive_exported===false&&M.old_import_roots_exported===false);
 const L=Intake.ledger;
 add("ledger.same_actual",L.head===head&&L.run_id===Run.id&&L.job_id===job.id&&L.attempt===1&&L.workflow_id===Run.workflow_id);
 add("ledger.original_LOG1_closed",L.original_log.limit===1&&L.original_log.used===1&&L.original_log.status==="ACQUIRED_ONCE_CLOSED"&&L.original_log.request_attempts===1&&L.original_log.successful_acquisitions===1);
 add("ledger.ART0",L.original_artifact.used===0&&L.original_artifact.status==="UNREQUESTED"&&Intake.artifact_acquisitions===0);
 add("ledger.decoder1_verifier0",L.decoder_invocations===1&&L.decoder_completed===1&&L.success_verifier_invocations===0&&Intake.decoder_attempts===1&&Intake.decoder_completed===1&&Intake.success_verifier_invocations===0);
 add("ledger.initial_predecode_snapshot_preserved",Acq.compact_decoder_invocations===0&&Acq.success_verifier_invocations===0&&Acq.original_artifact_acquisitions===0);
 add("ledger.prior_Case_closed",L.prior_Case_originals_closed===true);
 add("acceptance.none",P.native_acceptance===false&&Acq.native_acceptance===false&&Boundary.native_acceptance===false&&Boundary.compiled_new_object===null);
 for(const [k,b]of Object.entries(I.bindings)){add("saved_identity:"+k,["bytes","sha256","git_blob_sha1","mode"].every(n=>fp(F[k])[n]===b[n]));}
 return {schema:1,status:checks.every(x=>x.passed)?"PASS_INDEPENDENT_TWENTIETH60_FIRST_BOOTSTRAP_FAILURE_DATA":"FAIL_INDEPENDENT_TWENTIETH60_FIRST_BOOTSTRAP_FAILURE_DATA",check_count:checks.length,checks,failed:checks.filter(x=>!x.passed),guard_atoms:atoms,guard_atoms_passed:atoms.filter(x=>x.passed).length,guard_atoms_failed:atoms.filter(x=>!x.passed).length,review_execution:{original_requests:0,decoder_invocations:0,success_verifier_invocations:0,controller_execution:0,native_execution:0},actual_outcome:"BOOTSTRAP_FAILURE_NO_TARGET_STAGE_OR_OBJECT",full_original_archive_verified:false};
}

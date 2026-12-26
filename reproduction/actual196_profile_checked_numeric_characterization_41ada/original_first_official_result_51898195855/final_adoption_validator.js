function validateFinalAdoption(input){
const checks=[];const C=x=>Array.isArray(x)?x.map(C):(x&&typeof x==="object")?Object.fromEntries(Object.keys(x).sort().map(k=>[k,C(x[k])])):x;const eq=(a,b)=>JSON.stringify(C(a))===JSON.stringify(C(b));const ck=(name,value)=>checks.push({name,pass:!!value});
const p=input.primary,r=input.peer;
ck("independent required status",r.status==="PASS_PROFILE_CHECKED_NUMERIC_CHARACTERIZATION_ORIGINAL_FULL_ACCEPTANCE");
ck("independent all checks",r.all_checks_pass===true&&r.findings.length===0);
ck("independent original full evidence",r.full_original_verification_supported===true&&r.root_curated_primary_reviewed===true);
ck("independent review counters",r.independent_metadata_checks===10415&&r.original_evidence_checks===10360&&r.primary_correspondence_checks===55);
ck("exact primary commit",r.reviewed_commit===input.primary_commit);ck("exact primary tree",r.reviewed_tree===input.primary_tree);
ck("exact primary descriptor",eq(r.primary,input.primary_descriptor));
for(const k of ["module","module_count","endpoint_count","source_sha256","source_bytes","object_git_blob","object_sha256","object_bytes","endpoints","accepted_dependency_modules","original_compile_run","original_compile_job","compiler_sha256","checker_sha256","helper_sha256","fresh_endpoint_audits","original_intake_closed","original_log_acquisitions","original_decoder_invocations","invariant_existence_asserted","full_native_cnf_equivalence_claimed","native_enablement_bound","P196"])ck("primary peer "+k,eq(p[k],r[k]));
for(const [pk,rk] of [["source_commit","original_source_commit"],["run_id","original_run_id"],["job_id","original_job_id"],["attempt","original_attempt"],["closure_modules","complete_target_closure"],["protected_raw_entries","official_protected_entries"],["official_plan_files","normalized_official_protected_entries"],["same_object_official_replays","fresh_kernel_replays"],["original_compile_protection_entries","original_compile_protection_entries"],["original_protected_paths","original_protected_paths"],["original_compile_source","original_compiled_source"]])ck("renamed primary peer "+pk,eq(p[pk],r[rk]));
const proj=x=>({path:x.path,git_blob:x.git_blob,sha256:x.sha256,bytes:x.bytes});ck("original receipt identity",eq(proj(p.official_receipt),r.official_receipt));ck("original invocation identity",eq(proj(p.official_invocation),r.invocation_receipt));
ck("strict review commit",p.original_strict_acceptance_commit===r.independent_original_strict_review.commit);ck("strict review SHA",p.original_strict_acceptance_sha256===r.independent_original_strict_review.sha256);ck("strict receipt SHA",p.original_compile_receipt_sha256===r.original_compile_receipt.sha256);
ck("same custody",p.custody_commit===r.custody_commit&&p.custody_manifest_sha256===r.custody_manifest.sha256);
for(const [pk,rprefix] of [["kernel_replay","kernel"],["axiom_audit","audit"]]){ck(pk+" exit",p[pk].returncode===0&&p[pk].returncode===r[rprefix+"_returncode"]);ck(pk+" duration",p[pk].seconds===r[rprefix+"_seconds"]);}
ck("kernel log identity",p.kernel_replay.log_sha256===r.original_kernel_log.sha256);ck("audit log identity",p.axiom_audit.log_sha256===r.original_imported_audit_log.sha256);
ck("ordered audit",eq(p.endpoints.map(endpoint=>({endpoint,axioms:p.ordered_axiom_audit[endpoint]})),r.original_ordered_axiom_audit));
ck("no disallowed axioms",r.original_ordered_axiom_audit.length===1&&eq(r.original_ordered_axiom_audit[0].axioms,["propext","Classical.choice","Quot.sound"]));
ck("same object",r.object_sha256==="4767f618250ec3a03c0869ed3c57f1f834467805f87ea08c4de92080c2c35c90"&&r.object_bytes===59320&&r.object_git_blob==="21b46964594998adf891ccb13a25a62d2fca7df8");
ck("closure exact",r.accepted_import_module_count===87&&r.complete_target_closure===88);
ck("protections exact",r.exact_protected_before_after===true&&r.all_old_inputs_unchanged===true&&r.official_protected_entries===3243&&r.normalized_official_protected_entries===3069&&r.original_compile_protection_entries===2761);
ck("original once-only closed",r.original_intake_closed===true&&r.original_log_acquisitions===1&&r.original_decoder_invocations===1&&r.original_artifact_unread===true&&r.original_compilation_intake_closed===true&&r.original_compilation_artifact_unread===true);
for(const k of ["original_log_reads","original_archive_reads","original_provider_calls","original_stdout_decoder_calls","original_artifact_downloads","activation_calls","checker_calls","compiler_calls","proof_calls","subject_calls","source_recompiles","accepted_dependency_compiles","accepted_dependency_replays","stage0_official_replays","stage0_original_intake_calls","stage0_source_recompiles"])ck("peer zero "+k,r[k]===0);
ck("original root primary complete",p.all_original_bytes_verified===true&&p.metadata_validation_checks===6149&&p.source_recompile===false&&p.new_target_compilations===0&&p.old_import_compiles===0&&p.old_proof_replays===0);
ck("scope remains conditional",p.conditional_same_assignment_characterization===true&&r.concrete_dimacs_map_claimed===false&&r.invariant_existence_asserted===false&&r.full_native_cnf_equivalence_claimed===false&&r.native_enablement_bound===false&&r.P196==="UNRESOLVED");
return {schema:"p196-root-final-adoption-comparison-v1",all_checks_pass:checks.every(x=>x.pass),check_count:checks.length,checks,subject_calls:0,original_calls:0,decoder_calls:0};
}

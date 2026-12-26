function acceptEight18(o,r,n,p,reads) {
const c=[];const ck=(name,v)=>c.push({name,pass:v===true});const eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
ck("complete independent original custody",o.status==="PASS_EIGHT18_COMPLETE_ORIGINAL_CUSTODY"&&r.status==="PASS_COMPLETE_ORIGINAL_CUSTODY_PUBLICATION_READBACK");
ck("original run job attempt head",o.original.run_id===51891982051&&o.original.job_id===160435301881&&o.original.attempt===1&&o.original.bootstrap==="21598f8ea77ab253b94ebc6cbda191037057faeb"&&n.source_commit===o.original.bootstrap);
ck("original source",o.endpoint.source.bytes===30052&&o.endpoint.source.sha256==="20aab6b2f3c064eb0cd3c6c5a3cc799b6caa8c8131d64ea4b735d834820ae0df");
ck("full literal 17 binder 14 premise audit",o.endpoint.audit.bytes===3070&&o.endpoint.audit.sha256==="96e05ca88e33941d585dcb5b0e4cfe64a48e2b8a0bf62c9920621a21043e61cf"&&o.endpoint.original_binders===17&&o.endpoint.original_premises===14&&o.endpoint.source_type===o.endpoint.full_literal_type);
ck("exact original object and mode",o.endpoint.object.bytes===2148728&&o.endpoint.object.sha256==="2ccac2caa70194fe8229f9dec0eb4431c165759d9cd925aecc268f395ac446e3"&&o.endpoint.object.git_blob_sha1==="64535552f784bcaa02bab727b9fbb90aeb344a53"&&o.endpoint.object.original_zip_mode===420&&o.endpoint.object.publication_git_mode==="100644");
ck("root original target matches independent original custody",n.targets.length===1&&n.targets[0].source_sha256===o.endpoint.source.sha256&&n.targets[0].audit_sha256===o.endpoint.audit.sha256&&n.targets[0].object_sha256===o.endpoint.object.sha256);
ck("three original successful stages",n.status==="passed"&&n.stages.length===3&&eq(n.stages.map(x=>x.stage),["compile","official_replay","imported_audit"])&&n.stages.every(x=>x.status==="passed"&&x.returncode===0));
for(const [i,s] of n.stages.entries()){
 const v=o.native_stages[i];
 ck(s.stage+" actual original identity",v.stage===s.stage&&v.seconds===s.seconds&&v.log_sha256===s.log_sha256&&v.returncode===s.returncode);
 ck(s.stage+" same object postcheck",s.postcheck.status==="passed"&&Object.values(s.postcheck.new_object_hashes).length===1&&Object.values(s.postcheck.new_object_hashes)[0]===o.endpoint.object.sha256&&v.same_object_sha256===o.endpoint.object.sha256);
 ck(s.stage+" 43 inputs frozen",s.postcheck.accepted_import_count===43&&s.postcheck.actual_link_count===43&&s.postcheck.restored_objects.count===43&&s.postcheck.restored_objects.status==="passed"&&s.postcheck.failures.length===0&&s.postcheck.mode_failures.length===0);
 ck(s.stage+" exact original runtime",s.postcheck.runtime.status==="passed"&&s.postcheck.runtime.actual_entries===5151&&s.postcheck.runtime.missing.length===0&&s.postcheck.runtime.extra.length===0&&s.postcheck.runtime.changed.length===0);
}
ck("only allowed standard axioms",eq(n.targets[0].endpoint_axioms[o.endpoint.name],["propext","Classical.choice","Quot.sound"])&&eq(o.endpoint.endpoint_axioms,n.targets[0].endpoint_axioms));
ck("original actions exactly one new module three stages",n.native_processes_started===3&&n.old_source_compilations===0&&n.old_replays===0&&n.canonical_key_updates===0&&n.canonical_activation===false&&eq(n.scope,{accepted_inputs:43,new_modules:1,new_endpoints:1,native_stages:3}));
ck("original log and artifact each acquired once",o.custody.root_original_log_acquisitions===1&&o.custody.root_original_artifact_acquisitions===1&&o.custody.reviewer_original_provider_requests===0);
ck("complete original archive census",o.verification.archive_members===1235&&o.verification.export_payloads===1234&&o.verification.bootstrap_complete_bodies===1143&&o.verification.complete_original_sources===43);
ck("root original console and archive custody agree",p.file_count===9&&p.chunk_count===108&&p.complete.transport_complete===true&&p.complete.missing_files.length===0&&p.complete.original_inner_archive.sha256===o.original.inner.sha256&&o.verification.console_files===9&&o.verification.console_chunks===108);
ck("independent original checks",o.verification.all_pass===true&&o.verification.checks===10120&&r.independent_data_verification.passed===10120&&r.independent_data_verification.failed===0);
ck("121 complete publication readbacks",r.publication.complete_files===121&&r.publication.all_complete_remote_body_reads.length===121&&r.publication.all_complete_remote_body_reads.every(x=>x.complete_body_read===true&&x.pass===true&&x.mode==="100644")&&r.publication.readback_errors.length===0);
ck("exact121 additions and unchanged original head",r.publication.exact_addition_set.length===121&&r.publication.exact_addition_set.every(x=>x.status==="added"&&x.path.startsWith(o.publication.root+"/"))&&r.publication.all_original_parent_bodies_unchanged===true&&r.candidate.sole_parent===n.source_commit);
ck("exact actual custody tree",r.candidate.commit==="b3d7057aaddc200b66a3c6e5ee5824640ff9df38"&&r.candidate.tree==="41e5f8ccbf8f71b2b35fbe8e7c7dd419d5d0e521"&&r.publication.whole_tree_recomputed.root_tree===r.candidate.tree);
ck("root whole outcome and readback identities",reads.length===2&&reads.every(x=>x.pass===true));
ck("saved original Library v0",o.custody.library.library_file_id==="libfile_53c31255f69881919797b276607252a9"&&o.custody.library.current_version_number===0&&o.custody.library.file_size_bytes===11968196&&o.custody.verified_local_xattrs["user.library-file-id"]===o.custody.library.library_file_id);
ck("unknown trace and key remain null",n.targets[0].trace_sha256===null&&n.targets[0].canonical_replay_key===null&&o.endpoint.trace_sha256===null&&o.endpoint.canonical_replay_key===null);
ck("old physical roots are not represented as newly rehashed",o.authority_preservation.physical_import_roots_and_runtime_rehashed_now===false);
ck("review correction history preserved",r.data_verifier_history.variant01_two_data_assumptions_retained===true&&r.data_verifier_history.variant02_all_checks_passed===true&&r.data_verifier_history.materialization_extra_LF_caught_and_corrected_before_execution===true);
return {schema:1,status:c.every(x=>x.pass)?"ACCEPTED_ORIGINAL_NATIVE_THEOREM":"BLOCKED",check_count:c.length,checks:c,failed:c.filter(x=>!x.pass),new_Lean_runs:0,new_checker_runs:0,original_content_reacquisitions:0};
}

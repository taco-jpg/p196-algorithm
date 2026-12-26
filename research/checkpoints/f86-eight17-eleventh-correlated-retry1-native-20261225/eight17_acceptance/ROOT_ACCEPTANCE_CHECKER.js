function acceptEight17(o,h,r,n,library,reads){
const c=[];const ck=(name,p)=>c.push({name,pass:p===true});const eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
ck("full independent original custody",o.status==="PASS_COMPLETE_ORIGINAL_NATIVE_CUSTODY"&&h.status==="COMPLETE_DATA_ONLY_CUSTODY_READY_FOR_ROOT_RECORDING");
ck("original run head job attempt",o.run_id===51889756992&&o.job_id===160428173026&&o.attempt===1&&o.head==="4b9d9916e70f2fb30631dff2c3be52fe20f84852");
ck("original source",o.source.bytes===30283&&o.source.sha256==="c300ec07ffad83465fe320d03a35bb9432dea464323010478e777de3947cd6fb");
ck("full audit",o.audit.bytes===1775&&o.audit.sha256==="31bc34c3559bbe8aeee1f8a925f86cb71db6855a279cec148b9c1652a831a236"&&o.original_binders===17&&o.original_premises===14);
ck("original object bytes and mode",o.object.bytes===2429256&&o.object.sha256==="a5ed353db17d07ffad963a758d4b343a448dd956afc371e21b8b977862a54b40"&&o.object_original_mode===420);
ck("root original run and independent custody exact agreement",eq(o.native_stages,n.stages)&&eq(o.targets,n.targets));
ck("three original successful stages",n.stages.length===3&&eq(n.stages.map(x=>x.stage),["compile","official_replay","imported_audit"])&&n.stages.every(x=>x.status==="passed"&&x.returncode===0));
for(const s of n.stages){ck(s.stage+" same object postcheck",s.postcheck.status==="passed"&&Object.values(s.postcheck.new_object_hashes).length===1&&Object.values(s.postcheck.new_object_hashes)[0]===o.object.sha256);ck(s.stage+" 42 inputs frozen",s.postcheck.accepted_import_count===42&&s.postcheck.actual_link_count===42&&s.postcheck.restored_objects.count===42&&s.postcheck.restored_objects.status==="passed"&&s.postcheck.failures.length===0&&s.postcheck.mode_failures.length===0);ck(s.stage+" exact runtime",s.postcheck.runtime.status==="passed"&&s.postcheck.runtime.actual_entries===5151&&s.postcheck.runtime.missing.length===0&&s.postcheck.runtime.extra.length===0&&s.postcheck.runtime.changed.length===0);}
ck("only three allowed axioms",eq(o.targets[0].endpoint_axioms[o.endpoint],["propext","Classical.choice","Quot.sound"]));
ck("original native action counts",n.native_processes_started===3&&n.old_source_compilations===0&&n.old_replays===0&&n.canonical_key_updates===0&&n.canonical_activation===false);
ck("original one log one artifact",o.collection.original_log_requests_reported===1&&o.collection.original_artifact_requests_reported===1&&o.collection.reviewer_original_requests===0);
ck("full archive census",o.archive.members===1112&&o.archive.manifest_payload_members===1111&&o.archive.bootstrap_files===1021&&o.archive.omissions===0);
ck("exact console/archive equality",o.projection.files===9&&o.projection.chunks===118&&o.projection.exact_same_archive===true);
ck("independent all original data checks",o.verification.checks===16702&&o.verification.passed===16702&&o.verification.failed.length===0&&h.verification.supplemental_checks===10&&h.verification.failed===0);
ck("all36 complete publication readbacks",r.totals.files===36&&r.totals.failed_checks===0&&r.complete_full_body_readbacks.length===36&&r.complete_full_body_readbacks.every(x=>x.complete_body===true&&x.actual_blob===x.git_blob_sha1&&x.mode==="100644"));
ck("exact36 additions",r.actual_delta.added===36&&r.actual_delta.modified===0&&r.actual_delta.deleted===0&&r.actual_delta.outside_packet===0);
ck("root full handoff outcome and readback identities",reads.length===3&&reads.every(x=>x.pass===true));
ck("saved Library original v0",library.library_file_id==="libfile_08c410d0b290819191163e0a658b7736"&&library.current_version_number===0&&library.file_size_bytes===10548079);
ck("null original trace and key retained",o.targets[0].trace_sha256===null&&o.targets[0].canonical_replay_key===null);
ck("historical launch/current custody fences distinct",o.original_task.fence===4&&o.original_task.current_root_task_fence===5);
return{schema:1,status:c.every(x=>x.pass)?"ACCEPTED_ORIGINAL_NATIVE_THEOREM":"BLOCKED",checks:c,check_count:c.length,failed:c.filter(x=>!x.pass),new_Lean_runs:0,new_checker_runs:0,original_content_reacquisitions:0};
}
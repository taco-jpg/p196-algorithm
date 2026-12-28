function verifyLeftArchiveAndApplicability(B,H,G){
 const checks=[],eq=(id,a,b)=>{const ok=JSON.stringify(H.canon(a))===JSON.stringify(H.canon(b));checks.push({id,pass:ok,...(ok?{}:{actual:a,expected:b})});},ok=(id,x)=>checks.push({id,pass:!!x}),j=s=>JSON.parse(B.texts[s]);
 const P=j(B.packet),D=j(P.controls.directory.git_blob),PUB=j(P.complete_original.publication.git_blob),PM=j(D.archive_manifest.git_blob),OLDPUB=j(P.executed_baseline.original_publication.git_blob||B.old_publication),X=j(P.metadata.executed.git_blob),WM=j(P.complete_original.ordered_whole_parts_manifest.git_blob);
 eq("baseline.observed_producer",[OLDPUB.original_head,OLDPUB.original_run,OLDPUB.original_job,OLDPUB.original_attempt],["34366a32808be1ea14271829882a93a09d7a5c8a",52169743216,161321810141,1]);
 eq("baseline.executed_binding",[X.head,X.tree,X.run,X.job,X.attempt],["34366a32808be1ea14271829882a93a09d7a5c8a","a75e5c0a21812444e980b659513a64b70f12d07a",52169743216,161321810141,1]);
 eq("baseline.fresh_commit",X.commit_metadata,B.baseline_commit);
 ok("baseline.no_unexecuted_donor",X.unexecuted_foundation_derivative_used_as_baseline===false);
 eq("original.observed_producer",[PUB.original_head,PUB.original_run,PUB.original_job,PUB.original_attempt],["c3798ff60d4fefb362d00fda4e67fc531260043b",52183335851,161365721351,1]);
 eq("original.output_tree",PUB.output_tree,P.complete_original.output_tree);
 eq("original.publication_status",PUB.status,"IMMUTABLE_ORIGINAL_ARTIFACT_TREE_CREATED_NO_PROOF");
 const observation=PUB.archive_directories.find(x=>x.artifact_id===18006780921);
 eq("original.full_directory_metadata",D.historical_first_collector_directory_observation,observation);
 eq("original.directory_count",observation.members.length,1948);
 const selected=observation.members.filter(x=>x.name===D.selected_member.name);
 eq("original.selected_member_unique",selected.length,1);
 for(const key of ["bytes","compressed_bytes","crc32","directory","name","original_zip_mode"])eq("original.selected_directory."+key,selected[0][key],D.selected_member[key]);
 const file=PUB.files.find(x=>x.path===D.selected_member.published_path);
 eq("original.selected_published_hashes",[file.git_blob_sha,file.sha256,file.bytes],[D.selected_member.git_blob,D.selected_member.sha256,D.selected_member.bytes]);
 const bundle=PUB.files.find(x=>x.git_blob_sha===P.original_failed_batch.native_source_bundle.git_blob);
 eq("original.bundle_metadata",[bundle.sha256,bundle.bytes],[P.original_failed_batch.native_source_bundle.sha256,P.original_failed_batch.native_source_bundle.bytes]);
 eq("original.parts_identity",[PM.artifact_id,PM.archive_bytes,PM.archive_sha256],[18006780921,111912803,"b558ca4cb1e94ef15e3f76e3a7feaad5739059e328f2a1ba5dea137d63896b90"]);
 let offset=0;
 for(const [i,r]of PM.parts.entries()){
  eq("original.part_offset."+i,r.offset,offset);offset+=r.bytes;
  const f=PUB.files.find(x=>x.path===r.path);
  eq("original.part_metadata."+i,[r.git_blob_sha,r.sha256,r.bytes],[f.git_blob_sha,f.sha256,f.bytes]);
  ok("original.part_cap."+i,r.bytes>0&&r.bytes<=4194304);
 }
 eq("original.parts_total",offset,PM.archive_bytes);eq("original.parts_count",PM.parts.length,27);
 eq("original.root_whole_scope",[WM.original_files,WM.complete_nodes,WM.checks,WM.failures,WM.original_subtree,WM.output_tree],[1981,275,33012,0,P.complete_original.graft.sha,P.complete_original.output_tree]);
 ok("original.virtual_whole_unfetched",!Object.prototype.hasOwnProperty.call(B.texts,WM.whole_virtual_uncreated_never_fetch.git_blob));
 const CP=j(P.input.receipt.git_blob),OLDPLAN=j(P.input.plan.git_blob),MOD=j(P.input.modules.git_blob);
 eq("input.parent_hashes",[CP.modules_sha256,CP.pairs,CP.source_plan_sha256],[P.input.modules.sha256,623,P.input.plan.sha256]);
 eq("input.original_controller",[OLDPLAN.intake_path,OLDPLAN.intake_sha256],["research/ci/e8_prefix_certificate_recovery/intake_after_scalar_moving622_v1.py","54798043c8c6743f44e7556f093414652963230fcf2fb361bf99d61c6c627e26"]);
 eq("input.original_no_proofs",[CP.compilers_invoked,CP.checkers_invoked,CP.graph_queries_invoked],[0,0,0]);
 const S=B.texts["df79cd16ec1e326832c9e4a311bfd2c4f0b54cce"];
 const begin=S.indexOf("HISTORICAL_PARENT_PROFILES = ")+"HISTORICAL_PARENT_PROFILES = ".length,end=S.indexOf("\nFOREST =",begin);
 const profileText=S.slice(begin,end).trim().replace(/,\s*([}\]])/g,"$1");
 const profiles=JSON.parse(profileText),q=profiles[P.input.plan.sha256];
 eq("input.exact_reuse_profile",q,{profile:"ACTUAL_CROPCLOCK623",source_plan_bytes:P.input.plan.bytes,intake_receipt_sha256:P.input.receipt.sha256,intake_receipt_bytes:P.input.receipt.bytes,modules_sha256:P.input.modules.sha256,modules_bytes:P.input.modules.bytes,pairs:623,accepted_target_count:1});
 ok("input.unknown_profile_fallback",S.includes('if profile is None:\n        return None')&&S.includes('if original_context is None:\n        return _validated_parent_context'));
 ok("input.prevalidation_snapshot_bound",S.includes('json.dumps(expected_snapshot, sort_keys=True) == context["snapshot_json"]'));
 ok("input.clone_only_two_paths",S.includes('if key not in ("payload", "receipt_path")')&&S.includes('result["payload"] = root / "payload"')&&S.includes('result["receipt_path"] = root / "intake_receipt.json"'));
 ok("input.current_source_snapshot_validated",S.includes('assert _parent_result_identity(baseline) == context["result_identity"]'));
 eq("input.all_parent_records",Object.keys(MOD).length,623);
 const A=j(P.root_acceptance.git_blob),TR=j(A.target_receipt.git_blob);
 for(const [key,pin]of [["strict_receipt",A.strict_receipt],["replay_receipt",A.replay_receipt],["imported_audit_receipt",A.imported_audit_receipt]]){
   const rec=j(pin.git_blob);const code=rec.exit_code??rec.returncode??rec.command?.exit_code;
   eq("proof.reused_saved_"+key+".exit",code,0);
 }
 eq("proof.target_completion",TR.status,"passed");
 eq("proof.existing_root_acceptance",A.accepted_module_count,1);
 eq("proof.no_union",P.input.no_input_union,true);
 return {schema:"p196.left-on-crop623-original-metadata-applicability-checks-v1",checks,check_count:checks.length,passed:checks.filter(x=>x.pass).length,failed:checks.filter(x=>!x.pass).length,failures:checks.filter(x=>!x.pass),original_requests:0,opaque_body_reads:0,proof_replays:0};
}

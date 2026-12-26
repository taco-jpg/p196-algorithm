function reviewV141Archive(I,U,P){
 const checks=[],stable=x=>Array.isArray(x)?x.map(stable):x&&typeof x==="object"?Object.fromEntries(Object.keys(x).sort().map(k=>[k,stable(x[k])])):x;
 const eq=(a,b)=>JSON.stringify(stable(a))===JSON.stringify(stable(b)),bytes=s=>U.utf8encode(s),hash=s=>U.sha256(bytes(s)),ok=(name,pass,detail=null)=>checks.push({name,pass:!!pass,detail});
 const pin=(f,p)=>!!f&&f.sha===(p.git_blob_sha1||p.git_blob)&&bytes(f.content).length===p.bytes&&hash(f.content)===p.sha256;
 const d=I.delta,r=I.request,b=I.bindings,s=I.storage,p=I.preparation,c=I.contract,O=I.originalAcceptance,F=I.files;
 const current={controller:F["archive_original.py"],hook:F["expected_head_hook.py"],workflow:F["research-serotine95-v141-original-archive.yml.txt"]};
 ok("three exact control frames",d.text_deltas.length===3&&eq(d.text_deltas.map(t=>t.patches.length),[14,1,5]));
 for(const t of d.text_deltas){const old=I.baseline[t.role],cur=current[t.role];ok(t.role+" baseline actual pin",pin(old,t.before));ok(t.role+" actual successor pin",pin(cur,t.after));
  let forward=old.content;for(const x of t.patches){const n=forward.split(x.before).length-1;ok(t.role+" forward "+x.label,n===x.occurrences);forward=forward.split(x.before).join(x.after);}ok(t.role+" complete forward",forward===cur.content);
  let inverse=cur.content;for(const x of [...t.patches].reverse()){const n=inverse.split(x.after).length-1;ok(t.role+" inverse "+x.label,n===x.occurrences);inverse=inverse.split(x.after).join(x.before);}ok(t.role+" complete inverse",inverse===old.content);
 }
 const before=P(I.baseline.controller.content),after=P(current.controller.content),bm=Object.fromEntries(before.map(x=>[x.name,x])),am=Object.fromEntries(after.map(x=>[x.name,x]));
 ok("all35 complete regions and32 callables",before.length===35&&after.length===35&&after.filter(x=>x.kind==="def").length===32&&eq(before.map(x=>[x.name,x.kind]),after.map(x=>[x.name,x.kind])));
 for(const f of d.callable_bindings){const a=bm[f.name],z=am[f.name];ok("actual complete callable "+f.name,!!a&&!!z&&hash(a.body)===f.before.sha256&&hash(z.body)===f.after.sha256&&bytes(a.body).length===f.before.bytes&&bytes(z.body).length===f.after.bytes&&(a.body===z.body)===f.byte_identical);}
 const changed=after.filter(x=>x.kind==="def"&&x.body!==bm[x.name].body).map(x=>x.name);
 ok("25 unchanged and seven literal-only",eq(changed,d.changed_callable_names)&&changed.length===7&&d.byte_identical_callable_count===25);
 for(const n of ["Export.api","Export.blob","Export.git_environment","Export.git","Export.preflight","Export.signed_location","Export.download_once","Export.preserve_members","Export.publish_ref","Export.run","validate_infos"])ok("unchanged guard "+n,bm[n].body===am[n].body);
 for(const f of d.metadata_frames){ok("actual prior metadata "+f.name,I.oldMetadata[f.name].content===f.before_text);ok("actual new metadata "+f.name,F[f.name].content===f.after_text);}
 ok("unfrozen null approvals and parent",r.status==="UNFROZEN"&&r.root_control_review===null&&r.root_control_review_evidence===null&&r.expected_activation_parent_sha===null&&p.root_review===null&&p.independent_control_review===null);

 const original={run_id:51924611049,run_attempt:1,job_id:160539612750,head_sha:"991709e8525c47c0ac4141e2e4f1ef6f323b51d9",conclusion:"success",artifact_id:17903061828,artifact_bytes:8069557,artifact_sha256:"952e0308b56ad113c0d033cbb710f63fb114ad3493fbbe5a3309589f346f1003",metadata_checkpoint:"13a20d9cc280c7b09b9dae9673d912a7d0cfa5db"};
 ok("exact successful original everywhere",eq(r.original,original)&&eq(b.original,original)&&eq(s.original,original)&&eq(p.original,original)&&eq(c.original,original));
 ok("successful original controller predicate",current.controller.content.includes('job.get("conclusion")=="success"')&&current.controller.content.includes('"conclusion": "success"'));
 const originalBranch="research/serotine95-deeper-nine-fourteen-native-20261224";
 ok("actual original branch guard",am["Export.original_metadata"].body.includes('run.get("head_branch")=="'+originalBranch+'"')&&O.artifacts.find(x=>x.id===original.artifact_id).workflow_run.head_branch===originalBranch);
 ok("zero prior artifact payload requests",I.actualZipRequests===0&&b.actual_artifact_requests===0&&r.storage_provenance.prior_acquisitions_of_this_artifact===0&&I.priorAcceptedSnapshot.artifacts.find(x=>x.id===original.artifact_id).payload_requests===0);
 ok("one exact authorized first acquisition",r.artifact_download_attempts===1&&eq(r.original_artifact_acquisitions,{prior:0,current:1,total:1})&&r.storage_provenance.authorized_current_acquisitions===1&&r.storage_provenance.authorized_total_acquisitions===1);
 ok("no proof or ref action by preparation",r.proof_native_commands===0&&p.proof_native_commands===0&&p.actual_original_artifact_requests===0&&p.original_terminal_requests===0&&p.branch_refs_created_or_updated===0);
 ok("one distinct archive ref",r.branch==="research/serotine95-v141-archive-20261224"&&p.branch===r.branch&&s.publication.single_branch===r.branch&&s.publication.native_branch===originalBranch&&s.publication.native_branch_changed===false&&r.publish_mode==="expected-head-nonforce-single-ref");
 ok("actual control hashes in request",r.controller_sha256===hash(current.controller.content)&&r.hook_sha256===hash(current.hook.content)&&r.workflow_sha256===hash(current.workflow.content));
 ok("unchanged all resource and archive caps",eq(s.caps,I.oldStorage.caps)&&eq(p.limits,I.oldStorage.caps));
 ok("four full-coverage original chunks",s.expected_chunks.count===4&&s.expected_chunks.full_chunk_bytes===2097152&&s.expected_chunks.last_chunk_bytes===1778101&&s.expected_chunks.full_coverage_bytes===8069557&&3*2097152+1778101===8069557);
 ok("whole ZIP identity computed only",s.expected_post_preservation_fields.original_zip_git_blob===null&&s.expected_post_preservation_fields.original_zip_path===null&&s.expected_post_preservation_fields.original_zip_git_blob_status==="ABSENT"&&s.expected_post_preservation_fields.computed_original_zip_git_blob_status==="COMPUTED_ONLY");
 ok("genuine completed baseline archive",I.oldActualArchive.status==="ORIGINAL_BYTES_PRESERVED_AND_RESTORE_READY"&&I.oldActualArchive.archive.activation==="faffa7e0942f6b7ab2d78d777cf49eab0901e803"&&I.oldActualArchive.archive.run_id===51926616416&&I.oldActualArchive.archive.conclusion==="success"&&I.oldActualArchive.archive.carrier_commit==="ddb411de4f3ddbe0645f07fdf89af88d0616e266"&&I.oldActualArchive.actual_intake.checks_passed===201&&I.oldActualArchive.actual_intake.checks_failed===0&&I.oldRootReview.checks_failed===0);
 ok("baseline mathematical source untouched",d.proof_sources_or_audits_modified===false&&d.reader_and_ref_semantics_changed===false);
 ok("actual saved original acceptance full bytes",pin(I.originalAcceptanceFile,b.acceptance_report)&&b.acceptance_report.commit===original.metadata_checkpoint&&eq(JSON.parse(I.originalAcceptanceFile.content),O));
 ok("original report exact head job run",O.status==="FULL5_STANDALONE_ACCEPTED"&&O.identity.head===original.head_sha&&O.identity.run_id===original.run_id&&O.identity.job_id===original.job_id&&O.identity.run_attempt===1&&O.native_conclusion==="success");
 const tr=O.root_original_transcript_review;
 ok("actual full accepted partition",tr.full_cohort_native_acceptance===true&&tr.checks_failed===0&&tr.accepted_module_count===3&&tr.accepted_endpoint_count===5&&tr.native_stage_count===9&&b.accepted_modules.length===3&&b.source_pairs.length===3);
 const expectedObjects=[
 {bytes:1116192,sha256:"f46a6ee79266a7609c8f49ba3253b69ce39179b2f319311176518bdcd1d5bc73"},
 {bytes:1487472,sha256:"655d9c4f5c4d5dfd6edd13c7cd5e2e5363be98295dfd1f6afcb6c364d8fa225a"},
 {bytes:1777160,sha256:"ce5237d8d194c3958b416d40464c3034867fcc71386f170259623f2ed3a6892f"}];
 for(let j=0;j<3;j++){
  const a=b.accepted_modules[j],accepted=tr.accepted[j],ft=O.full_type_inventory.modules[j],sp=b.source_pairs[j],t=O.frozen_scope.targets[j];
  ok("whole original accepted receipt "+j,eq(a.original_accepted_receipt,accepted)&&a.module===accepted.module&&a.module===ft.module&&a.module===t.module);
  ok("exact accepted object and null trace/key "+j,eq(a.object,expectedObjects[j])&&eq(a.object,accepted.object)&&a.object_git_blob===null&&a.trace===null&&a.canonical_replay_key===null);
  ok("full original source and audit types "+j,eq(a.full_public_types,ft.full_public_types)&&eq(a.full_expanded_types,ft.full_expanded_types)&&eq(Object.keys(a.full_public_types),accepted.endpoints));
  ok("paired original source and audit "+j,sp.source_commit===t.source_origin_commit&&sp.audit_commit===t.audit_origin_commit&&sp.source_path===t.source_origin_path&&sp.audit_path===t.audit_origin_path&&sp.source_bytes===t.source_bytes&&sp.source_sha256===t.source_sha256&&sp.source_git_blob===t.source_git_blob&&sp.audit_bytes===t.audit_bytes&&sp.audit_sha256===t.audit_sha256&&sp.audit_git_blob===t.audit_git_blob);
  ok("original source-to-object binding "+j,a.source.bytes===accepted.source_bytes&&a.source.sha256===accepted.source_sha256&&a.source.bytes===t.source_bytes&&a.source.sha256===t.source_sha256);
  ok("original axioms and reuse counters "+j,Object.values(accepted.observed_axioms).every(xs=>xs.every(x=>["propext","Quot.sound","Classical.choice"].includes(x)))&&accepted.old_module_builds===0&&accepted.old_module_replays===0&&!accepted.canonical_verifier_invoked&&!accepted.ledger_written);
  for(let n=0;n<3;n++)ok("exact original PASS receipt "+j+"/"+n,a.stage_receipt_members[n].member==="stages/"+accepted.stage_receipts[n].name+".json"&&a.stage_receipt_members[n].sha256===accepted.stage_receipts[n].sha256&&a.stage_receipt_members[n].status==="PASS");
 }
 ok("no cohort failure misclassification",b.cohort_receipt_member==="accepted-targets.json"&&b.original_native_partition.full_cohort_native_acceptance===true&&eq(b.original_native_partition.rejected_modules,[])&&b.original_native_partition.observed_native_stages===9&&b.original_native_partition.accepted_endpoints===5);
 const art=O.artifacts.find(x=>x.id===original.artifact_id);ok("exact saved unread original artifact metadata",art.size_in_bytes===original.artifact_bytes&&art.digest==="sha256:"+original.artifact_sha256&&b.artifact.id===art.id&&b.artifact.size_in_bytes===art.size_in_bytes&&b.artifact.digest===art.digest&&art.acquisition==="UNREAD");
 ok("spent original terminal stays closed",O.original_log.acquisition==="ACQUIRED_ONCE_CLOSED"&&O.original_log.requests===1);
 const corr=I.correction,patch=corr.controller_patch,blocked=I.blockedController.content,now=current.controller.content;
 ok("blocked actual controller exact pin",pin(I.blockedController,patch.before_pin)&&patch.before_pin.sha256==="807f3bbdf15d3019bffd0e82bf43420f17c1e89b0b2ff6c8db081b758c83c10b");
 ok("corrected controller exact pin",pin(current.controller,patch.after_pin)&&patch.after_pin.sha256==="f47e87a4e01fb37e2ef1765e0503221ff22a5cdb915ba8150558fa492d5d586b");
 ok("one-literal full forward and inverse correction",patch.occurrences===1&&blocked.split(patch.before).length-1===1&&now.split(patch.after).length-1===1&&blocked.replace(patch.before,patch.after)===now&&now.replace(patch.after,patch.before)===blocked);
 ok("correction preserves blocked ancestry",I.coreCommit.parents.length===1&&I.coreCommit.parents[0].sha==="c9829f6c849e7781a7d89fe01d1b593a4dd0ee35"&&corr.runtime_guards_weakened===false&&corr.archive_scope_changed===false&&corr.proof_scope_changed===false&&corr.original_acquisition_count===0);
 const peerPin={bytes:19967,git_blob:"f57637addb012873ef79f07a2b0b7d3aa2c737cc",sha256:"4215efdb0e2d0d4adf62c975edb1fd3160fb2cb1cbe3659351fbcb16d59ef081"};
 ok("genuine independent current review full bytes",pin(I.peerFile,peerPin)&&I.peer.status==="PASS"&&I.peer.checks_failed===0&&I.peer.reviewed_commit===I.core&&I.peer.independent_of_source_author===true&&I.peer.blockers.length===0);
 for(const[n,role]of Object.entries(c.input_roles)){const q=I.peer.input_roles[n];ok("genuine independent exact role "+n,!!q&&role.bytes===q.bytes&&role.sha256===q.sha256&&(role.git_blob_sha1||role.git_blob)===(q.git_blob_sha1||q.git_blob));}

 const finalDelta=JSON.parse(I.finalFiles["FINAL_BINDING_DELTA.json"].content);
 ok("two documents six fields",finalDelta.document_count===2&&finalDelta.field_count===6&&finalDelta.frames.length===2&&finalDelta.frames.reduce((n,f)=>n+f.changes.length,0)===6);
 for(const f of finalDelta.frames){const name=f.name,old=F[name],cur=I.finalFiles[name];
  ok("complete before final frame "+name,old.content===f.before_text&&pin(old,f.before_pin));
  ok("complete after final frame "+name,cur.content===f.after_text&&pin(cur,f.after_pin));
  let obj=JSON.parse(f.before_text),inv=JSON.parse(f.after_text);
  for(const x of f.changes){const path=x.path;let at=obj;for(const k of path.slice(0,-1))at=at[k];ok("exact before field "+name+"/"+path.join("/"),eq(at[path.at(-1)],x.before));at[path.at(-1)]=x.after;}
  for(const x of [...f.changes].reverse()){const path=x.path;let at=inv;for(const k of path.slice(0,-1))at=at[k];ok("exact after field "+name+"/"+path.join("/"),eq(at[path.at(-1)],x.after));at[path.at(-1)]=x.before;}
  ok("full forward inverse final frame "+name,JSON.stringify(obj,null,2)+"\n"===f.after_text&&JSON.stringify(inv,null,2)+"\n"===f.before_text);
 }
 const allowed=["CONTROL_REVIEW_CONTRACT.json","CORE_READBACK_RECEIPT.json","FINAL_BINDING_DELTA.json","PREPARATION.json","PUBLICATION_READBACK.json"].map(x=>I.prefix+"/"+x).sort();
 ok("actual final five documentary paths only",I.finalComparison.behind_by===0&&eq(I.finalComparison.files.map(x=>x.filename).sort(),allowed));
 ok("actual final source core binding",c.required_reviewed_commit===I.core&&c.source_snapshot===I.core&&p.prepared_source_snapshot===I.core);
 ok("all eight real input roles",Object.keys(c.input_roles).length===8);for(const[n,role]of Object.entries(c.input_roles))ok("complete concrete input role "+n,pin(n==="PREPARATION.json"?I.finalFiles[n]:F[n],role));
 const failed=checks.filter(x=>!x.pass);
 return {schema:c.required_report_schema,status:failed.length?"FAIL":"PASS",reviewer:"Root95, independent of Incoming transport preparer and R134 control reviewer; original proof receipts are reused without reexecution.",reviewed_commit:I.core,source_snapshot:I.core,prepared_final:I.final,input_roles:c.input_roles,scope:c.scope,original,baseline:c.baseline,checks,checks_passed:checks.length-failed.length,checks_failed:failed.length,blockers:failed.map(x=>x.name),limits_and_parsers_changed:false,expected_head_and_single_acquisition_guards_changed:false,original_artifact_requests:0,original_native_job_log_requests:0,archive_program_invocations:0,proof_native_commands:0,ref_mutations:0,original196_status:"UNDECIDED",qualifier:"PASS applies to the exact inactive data-only first-acquisition controls. It neither acquires bytes nor proves a new mathematical statement."};
}

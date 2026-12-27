function authenticateHead13Custody(p,H){
 const checks=[],canon=x=>JSON.stringify(x,(_,v)=>v&&typeof v==="object"&&!Array.isArray(v)?Object.fromEntries(Object.keys(v).sort().map(k=>[k,v[k]])):v),eq=(a,b)=>canon(a)===canon(b),ck=(n,v)=>checks.push({name:n,pass:Boolean(v)}),pin=x=>({git_blob:x.git_blob,bytes:x.bytes,sha256:x.sha256});
 const r=p.result.value,m=p.manifest.value,c=p.contract.value,cfg=p.inputs.value,run=p.run.value,j=p.jobs.value.jobs[0],a=p.archive.value,original=p.original_result.value,auth=p.original_auth.value;
 for(const [n,x]of Object.entries(p)){if(x?.raw!==undefined&&x?.pin)ck(n+" retained full UTF8 identity",eq(H.pin(x.raw),x.pin))}
 ck("exact result schema/status",r.schema==="p196-head13-data-original-artifact-custody-result-v1"&&r.status==="COMPLETE_ORIGINAL_ARTIFACT_AND_DATA_GZIP_RETAINED_RAW_PENDING");
 ck("exact custody run/head/attempt",run.id===52162168736&&run.run_attempt===1&&run.head_sha==="13e8205abfc4085e3c77a8c5d11963956016db4b"&&r.custody_run_id===String(run.id)&&r.custody_run_attempt==="1");
 ck("exact custody branch/workflow/actor",run.event==="push"&&run.head_branch===cfg.branch&&run.path===cfg.workflow&&run.actor.login==="sodium-qed");
 ck("one successful custody job",p.jobs.value.jobs.length===1&&j.id===161297409162&&j.run_id===run.id&&run.status==="completed"&&run.conclusion==="success"&&j.status==="completed"&&j.conclusion==="success");
 for(const name of ["Verify frozen files and run12 synthetic custody cases","Retain the complete original archive and selected Data gzip evidence","Preserve complete archive, publication journal and custody receipts"])ck(name,j.steps.some(x=>x.name===name&&x.conclusion==="success"&&x.status==="completed"));
 ck("released exact activation",r.activation.head===run.head_sha&&r.activation.sole_parent==="bdddc90b0e746765549d141a8b7c3cba21348267"&&r.activation.ready_only_inverse===true&&r.activation.source_stage===cfg.source_stage_commit&&r.activation.source_stage_tree===cfg.source_stage_tree);
 ck("exact current target",eq(r.target,c.target)&&eq(m.target,c.target)&&eq(cfg.target,c.target));
 ck("same original cohort and artifact",r.target.artifact_id===17993445260&&r.target.run_id===52151809222&&r.target.job_id===161264242094&&r.target.run_attempt===1&&r.target.head_sha==="4263787ef76f2c3e333a91a5e882c8bdee98a0f4");
 for(const k of ["archive_acquisition_started","archive_download_complete","archive_identity_verified"])ck(k,r[k]===true);
 ck("single ordinal one acquisition",r.current_archive_transfer_ordinal===1&&r.current_original_artifact_acquisitions===1&&r.prior_original_artifact_acquisitions===0&&r.automatic_retries===0);
 for(const k of ["original_job_log_endpoint_requests","Lean_invocations","native_subject_invocations","raw_object_gzip_decodes","object_installations","Git_ref_changes"])ck("custody zero "+k,r[k]===0&&m[k]===0);
 for(const k of ["object_reusable","raw_object_identity_verified","canonical_acceptance","ledger_adoption"])ck("pending "+k,r[k]===false&&m[k]===false);
 ck("result manifest identity",eq(pin(r.custody_manifest),p.manifest.pin)&&r.custody_manifest.remote_full_readback===true);
 ck("result archive custody identity",eq(pin(r.original_archive_custody),p.archive.pin)&&r.original_archive_custody.remote_full_readback===true);
 ck("complete archive descriptions agree",eq(r.original_archive,a)&&eq(m.original_archive,a));
 ck("archive whole exact original artifact identity",a.original_artifact===c.target.artifact_id&&a.original.bytes===c.target.archive_bytes&&a.original.sha256===c.target.archive_sha256);
 ck("whole originals retained losslessly",m.whole_original_archive_preserved_losslessly===true&&m.unselected_archive_members_not_inflated===true&&a.encoding==="gzip+exact-binary-parts"&&a.all_parts_remote_full_readback===true);
 ck("whole archive blobs not falsely created",a.whole_original_git_blob_created===false&&a.whole_compressed_git_blob_created===false);
 ck("archive counts exact",r.archive_member_count===m.archive_entries.length&&m.archive_entries.length===74&&r.selected_member_count===m.selected_member_count&&m.selected_members.length===13);
 const pubs=r.Git_blob_publications,ps=new Map(pubs.map(x=>[x.pin.git_blob,x]));
 ck("bounded successful publications",pubs.length===36&&pubs.length<=c.limits.maximum_git_blob_writes&&r.http_request_count===76&&r.http_request_count<=c.limits.maximum_network_requests);
 for(const [i,x]of pubs.entries()){ck("publication "+i+" full readback and no retry",x.status==="REMOTE_FULL_READBACK"&&x.remote_full_readback===true&&x.retry_count===0&&/^[0-9a-f]{40}$/.test(x.pin.git_blob)&&/^[0-9a-f]{64}$/.test(x.pin.sha256)&&x.pin.bytes>=0&&x.pin.bytes<=c.limits.maximum_git_blob_bytes);}
 function parts(label,rows,whole){let off=0;ck(label+" fixed count",rows.length===(label==="archive"?16:7));for(const [i,x]of rows.entries()){ck(label+" part "+i+" exact order/offset/bounds",x.index===i&&x.offset===off&&x.bytes>0&&x.bytes<=2097152);off+=x.bytes;ck(label+" part "+i+" publication",x.remote_full_readback===true&&ps.has(x.git_blob)&&eq(ps.get(x.git_blob).pin,pin(x)));}ck(label+" complete byte total",off===whole.bytes);}
 parts("archive",a.compressed.parts,a.compressed.whole);
 parts("envelope",m.envelope_parts,m.original_envelope);
 ck("Data envelope exact original declared bytes",m.original_envelope.bytes===c.target.envelope_bytes&&eq(pin(r.original_envelope),pin(m.original_envelope))&&r.original_envelope_parts===7);
 ck("Data envelope complete original row",m.selected_members.filter(x=>x.parts).length===1&&m.selected_members.find(x=>x.parts).transport==="EXACT_UTF8_PARTS"&&m.selected_members.find(x=>x.parts).whole_git_blob_created===false&&eq(m.selected_members.find(x=>x.parts).parts,m.envelope_parts));
 const paths=m.selected_members.map(x=>x.path);ck("exact thirteen member names",eq([...paths].sort(),[...c.selected_members].sort())&&new Set(paths).size===13);
 for(const x of m.selected_members){ck(x.path+" retained exact declared bytes",x.remote_full_readback===true&&x.bytes>=0&&x.bytes<=c.limits.maximum_selected_member_bytes);if(!x.parts){ck(x.path+" published full byte pin",ps.has(x.git_blob)&&eq(ps.get(x.git_blob).pin,pin(x)));const got=p.selected[x.git_blob];ck(x.path+" observer committed text identity",!!got&&eq(H.pin(got.raw),pin(x)));}}
 for(const e of m.archive_entries){ck("archive entry "+e.path,e.preserved_by_complete_archive===true&&typeof e.payload_read==="boolean"&&typeof e.directory==="boolean"&&e.bytes>=0);if(c.original_raw_member_headers_only.includes(e.path))ck("raw original unopened "+e.path,e.payload_read===false&&e.bytes===c.target.data_object.bytes);}
 ck("exact two unopened raw headers",m.archive_entries.filter(e=>c.original_raw_member_headers_only.includes(e.path)).length===2);
 ck("selected source/object identities",eq(m.source,c.target.data_source)&&eq(m.raw_object_declared,c.target.data_object)&&eq(m.metadata_checks.Data_source,c.target.data_source)&&eq(m.metadata_checks.Data_object_declared,c.target.data_object));
 ck("compressed Data one exact original",eq(pin(m.compressed_original_object),pin(r.compressed_original_object))&&eq(pin(m.compressed_original_object),m.metadata_checks.compressed)&&m.compressed_original_object.remote_full_readback===true&&ps.has(m.compressed_original_object.git_blob)&&eq(ps.get(m.compressed_original_object.git_blob).pin,pin(m.compressed_original_object)));
 ck("prior authentication 243 reused unchanged",auth.passed===243&&auth.failed.length===0&&auth.artifact_requests===0&&auth.raw_object_decode_performed===false&&eq(auth.original_result,p.original_result.pin));
 ck("original two outcomes",original.subjects.length===2&&original.native_invocations===2&&original.subjects[0].status==="OFFICIAL_COMPILE_AND_PRINTED_AXIOMS_PASS"&&original.subjects[1].status==="OFFICIAL_COMPILE_FAILED");
 const data=original.subjects.find(s=>s.module===c.target.data_module),cover=original.subjects.find(s=>s.module===c.target.cover_module);
 ck("original Data unchanged source/raw/process",eq(data.source,c.target.data_source)&&eq(data.object,c.target.data_object)&&data.execution.returncode===0&&data.execution.termination===null&&data.axioms.length===0);
 ck("original Cover failure preserved",eq(cover.source,c.target.cover_source)&&cover.execution.returncode!==0&&!Object.hasOwn(cover,"object")&&!Object.hasOwn(cover,"axioms"));
 for(const sub of [data,cover]){const prefix="p196-head25-thirteen-cover-two-source-evidence/subjects/"+sub.module+"/";for(const field of ["STDOUT","STDERR"]){const row=m.selected_members.find(x=>x.path===prefix+field+".txt");ck(sub.module+" original "+field,eq(pin(row),sub.execution[field.toLowerCase()]));}const pr=m.selected_members.find(x=>x.path===prefix+"PROCESS.json"),ex=m.selected_members.find(x=>x.path===prefix+"EXECUTION.json");ck(sub.module+" complete original process",eq(p.selected[pr.git_blob].value,sub.execution));ck(sub.module+" complete original execution",eq(p.selected[ex.git_blob].value,sub));}
 ck("original result byte exact",m.selected_members.some(x=>x.path.endsWith("-evidence/RESULT.json")&&eq(pin(x),p.original_result.pin)));
 const fixtures=p.selected["bdffe536aa819b79cb7e2ce9574c4d341b2e666e"].value,outer=p.selected["b3d50c824da27287eed03823e3d8f445e50ced84"].value;
 ck("original 37 synthetic cases unchanged",fixtures.status==="PASS"&&fixtures.required_tests===37&&fixtures.tests_run===37&&fixtures.failures.length===0&&fixtures.errors.length===0&&fixtures.skipped.length===0);
 ck("original outer failure preserved",outer.returncode===1&&outer.run_id===String(c.target.run_id)&&outer.run_attempt==="1");
 ck("raw-before-install remains mandatory",m.metadata_checks.raw_identity_verified===false&&m.metadata_checks.object_reusable===false&&m.metadata_checks.raw_object_gzip_decodes===0&&m.metadata_checks.object_installations===0);
 ck("deadline policy matches release",r.deadline_policy.cooperative_seconds===1080&&r.deadline_policy.archive_hash_seconds_per_pass===60&&r.deadline_policy.archive_compression_seconds===120&&r.deadline_policy.hard_outer_minutes_including_stdout===20);
 ck("sole new custody log request latch",p.latch.value.request_ordinal===1&&p.latch.value.maximum_requests===1&&p.latch.value.identity.job_id===j.id&&p.latch.value.original_Head13_job_log_requests===0);
 ck("sole result decode retained",p.parse.value.result_json_decodes===1&&p.parse.value.expected_markers===1&&p.parse.value.raw_gzip_decodes===0&&p.parse.value.original_Head13_log_requests===0&&p.parse.value.log.git_blob==="20ccd91d084301891a7517d9679ebfd58cdb4855");
 const failed=checks.filter(x=>!x.pass);
 return {schema:"p196-head13-data-artifact-custody-authentication-v1",status:failed.length?"AUTHENTICATION_FAILED":"AUTHENTICATED_ONE_ARCHIVE_TRANSFER_EXACT_COMPRESSED_CUSTODY_RAW_PENDING",checks,passed:checks.length-failed.length,total:checks.length,failed,
 custody_identity:{run_id:run.id,job_id:j.id,run_attempt:1,head_sha:run.head_sha,branch:cfg.branch,workflow:cfg.workflow},original_identity:c.target,
 result:p.result.pin,manifest:p.manifest.pin,original_archive_custody:p.archive.pin,original_authentication:p.original_auth.pin,original_result:p.original_result.pin,
 selected_member_records:m.selected_members,archive_part_records:a.compressed.parts,envelope_part_records:m.envelope_parts,compressed_original:pin(m.compressed_original_object),raw_object_declared:c.target.data_object,source:c.target.data_source,
 original_Head13_artifact_acquisitions:1,original_Head13_job_log_requests:0,new_custody_job_log_requests:1,new_custody_result_decodes:1,current_observer_repeated_original_log_decodes:0,
 binary_verification:{owner:"reviewed hosted custody reader 51be4007",complete_binary_remote_readback_reported:true,current_observer_binary_reacquisition:false,raw_gzip_decodes:0,raw_identity_verified:false,object_reusable:false,raw_before_install_mandatory:true},
 history:{terminal_metadata_receipt_is_pre_intake_snapshot:true,prior_authentication_243_preserved:true,Data_PASS_unchanged:true,Cover_OOM_unchanged:true,old_artifact_pending_qualification_retained_as_history:true},
 native_invocations:0,Lean_invocations:0,object_installations:0,canonical_acceptance:false,ledger_adoption:false};
}

function reviewSixProfilesArchive(I,U,G,P,V){
const checks=[],check=(name,pass)=>checks.push({name,pass:pass===true});
const equal=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
const pin=s=>{const b=U.utf8encode(s);return {bytes:b.length,sha256:U.sha256(b),git_blob:G(b,U)};};
const checkPin=(n,s,p)=>{const a=pin(s);for(const k of ["bytes","sha256","git_blob"])check(n+" "+k,a[k]===p[k]);};
const F=I.files,J=n=>JSON.parse(F[n].content),C=J("CONTROL_REVIEW_CONTRACT.json"),D=I.delta,O=J("ORIGINAL_BINDINGS.json"),R=J("REQUEST.json"),S=J("STORAGE_CONTRACT.json"),B=J("MEMBER_BOUND.json"),T=J("INTAKE_ROUTE.json"),N=I.functionBindings;
check("exact core",C.reviewed_commit===I.core&&C.source_snapshot===I.core&&C.required_report_reviewed_commit===I.core);
check("required schema",C.required_report_schema==="p196-independent-original-archive-control-review-v1"&&C.required_report_status==="PASS");
check("eight roles",Object.keys(C.input_roles).length===8);
for(const [name,p]of Object.entries(C.input_roles)){
 checkPin("role "+name,F[name].content,p);check("role actual Git "+name,F[name].sha===p.git_blob);
 check("role current metadata "+name,I.coreDirectory.some(x=>x.name===name&&x.sha===p.git_blob&&x.size===p.bytes));
 check("role immutable locator "+name,p.commit===I.core&&p.path===I.prefix+"/"+name);
}
const roles=C.top_level_roles;
check("three executable frames",D.executable_changes.length===3);
for(const e of D.executable_changes){
 const old=I.baseline[e.role].content,current=F[roles[e.role]].content;
 checkPin("baseline "+e.role,old,e.before);checkPin("current "+e.role,current,e.after);
 check("edit count "+e.role,e.substitutions.length===({controller:18,hook:1,workflow:5})[e.role]);
 let forward=old;for(const x of e.substitutions){check(e.role+" original "+x.label,forward.split(x.before).length-1===x.count);forward=forward.split(x.before).join(x.after);}check(e.role+" whole forward",forward===current);
 let inverse=current;for(const x of [...e.substitutions].reverse()){check(e.role+" inverse "+x.label,inverse.split(x.after).length-1===x.count);inverse=inverse.split(x.after).join(x.before);}check(e.role+" whole inverse",inverse===old);
}

const BB=J("BASELINE_BINDINGS.json").current_reviewed_baseline,peer=JSON.parse(F["baseline/COMBINED_REVIEW.json"].content),bundle=JSON.parse(I.executedBundle.content);
checkPin("genuine baseline report",F["baseline/COMBINED_REVIEW.json"].content,BB.genuine_review);
check("genuine baseline accepted",peer.status==="PASS"&&peer.checks_failed===0&&peer.reviewed_commit===BB.core);
check("root baseline accepted",I.baselineRootReview.status==="PASS"&&I.baselineRootReview.checks_failed===0&&I.baselineRootReview.reviewed_commit===BB.core);
check("exact corrected baseline",BB.core==="38a8f7e964a1f9d3ebbb7879af6fb0ce1972ef45"&&BB.complete==="fe00bd85605fa4bdddd404d3f6691f04660a3d73");
checkPin("actual executed bundle",I.executedBundle.content,{bytes:76389,git_blob:"6839a86f86ec294bea892dfdbc9fa532933f5f81",sha256:I.executedBundle.sha256});
check("actual transport observed",I.baselineObservation.status==="ORIGINAL_ARCHIVED_CURRENT_BYTE_INTAKE_PENDING"&&I.baselineObservation.checks_failed===0&&I.baselineObservation.transport.run_id===51968298980&&I.baselineObservation.transport.job_id===160677122206);
for(const e of D.executable_changes){
 const old=I.baseline[e.role].content,m=bundle.files[BB[e.role].path];
 checkPin("reviewed baseline "+e.role,old,BB[e.role]);
 check("successful executed exact "+e.role,!!m&&U.utf8decode(U.b64decode(m.content))===old);
}
const before=P(I.baseline.controller.content),after=P(F[roles.controller].content);
check("all35 regions",before.length===35&&after.length===35&&N.total_regions===35&&N.regions.length===35);
for(const row of N.regions){
 const a=before.find(x=>x.name===row.name),b=after.find(x=>x.name===row.name);
 check("region present "+row.name,!!a&&!!b&&a.kind===row.kind&&b.kind===row.kind);
 if(a&&b){checkPin("old region "+row.name,a.body,row.before);checkPin("new region "+row.name,b.body,row.after);check("region equality "+row.name,(a.body===b.body)===row.byte_identical);}
}
const changed=after.filter(x=>x.kind==="def"&&x.body!==before.find(y=>y.name===x.name)?.body).map(x=>x.name);
check("seven changed callables",equal(changed,N.changed_callables)&&changed.length===7);
check("25of32 unchanged",after.filter(x=>x.kind==="def").length===32&&after.filter(x=>x.kind==="def"&&x.body===before.find(y=>y.name===x.name)?.body).length===25);
check("all hook callables unchanged",equal(P(I.baseline.hook.content),P(F[roles.hook].content)));

check("same fixed identity",equal(R.original,C.original)&&equal(O.original,C.original)&&equal(S.original,C.original)&&equal(B.original,C.original)&&equal(T.original,C.original));
check("exact original",R.original.run_id===51951601528&&R.original.job_id===160624519643&&R.original.run_attempt===1&&R.original.head_sha==="55cbc049f22b30ff17e05409929050b1ca1ec502"&&R.original.artifact_id===17913401676&&R.original.artifact_bytes===8931630&&R.original.artifact_sha256==="9cb1cad23ffc696f8852bf1934c5e4d510757b18ae997c980574d153bfe789a1");
check("successful original",R.original.conclusion==="success"&&O.whole_cohort_native_acceptance===true&&I.acceptance.full_cohort_native_acceptance===true);
checkPin("saved original terminal",I.savedLog,O.saved_terminal);
checkPin("saved acceptance",F["SAVED_ORIGINAL_ACCEPTANCE.json"].content,O.acceptance_report);
check("saved acceptance exact",equal(J("SAVED_ORIGINAL_ACCEPTANCE.json"),I.acceptance));
check("633 saved checks six full10",I.acceptance.checks_passed===633&&I.acceptance.checks_failed===0&&I.acceptance.accepted_module_count===6&&I.acceptance.accepted_endpoint_count===10);
check("all6 accepted partition",equal(O.partition,I.acceptance.partition)&&O.accepted_modules.length===6&&O.accepted_modules.every((x,i)=>equal(Object.keys(x),["module","source_bytes","source_sha256","object","endpoints","explicit_imported_types","observed_axioms","stage_receipts","trace","canonical_replay_key"])&&Object.keys(x).every(k=>equal(x[k],I.acceptance.accepted[i][k])))&&O.accepted_endpoint_count===10&&O.selected_modules.length===6&&equal(O.selected_modules,I.acceptance.partition.accepted));
check("no failed unattempted claim",O.failed_stage_name===null&&O.partition.failed.length===0&&O.partition.unattempted.length===0&&O.partition.incomplete_unaccepted.length===0);
const expectedStages=Array.from({length:6},(_,i)=>["compile","replay","audit"].map(x=>String(i+1).padStart(2,"0")+"-"+x)).flat();
check("all18 original stages",equal(O.successful_accepted_stage_names,expectedStages)&&I.acceptance.stages.length===18&&I.acceptance.stages.every(x=>x.status==="PASS")&&O.expected_original_stage_count===18);
const rawReceipts=I.savedLog.split("\n").filter(x=>x.includes(" R95_HEAD117_MODULE_ACCEPTED ")).map(x=>JSON.parse(x.slice(x.indexOf(" R95_HEAD117_MODULE_ACCEPTED ")+" R95_HEAD117_MODULE_ACCEPTED ".length)));
check("six actual original receipt records",rawReceipts.length===6);
const scope=J("SAVED_ORIGINAL_SCOPE.json"),types=J("SAVED_ORIGINAL_FULL_TYPE_INVENTORY.json");
check("scope6 full10 old5",scope.targets.length===6&&scope.new_module_count===6&&scope.new_endpoint_count===10&&scope.new_native_stages===18&&scope.old_module_count===5);
check("saved original fulltypes exact",F["SAVED_ORIGINAL_FULL_TYPE_INVENTORY.json"].content===I.originalFiles["FULL_TYPE_INVENTORY.json"].content);

for(let i=0;i<6;i++){
 const selected=O.source_pairs[i],accepted=I.acceptance.accepted[i],target=scope.targets[i],full=types.modules.find(x=>x.module===selected.module),raw=rawReceipts[i];
 check("ordered selected module "+i,selected.module===accepted.module&&selected.module===target.module&&O.selected_modules[i]===selected.module);
 check("exact raw receipt "+i,equal(selected.accepted_receipt,raw));
 check("source and original pair "+i,raw.source_commit===R.original.head_sha&&raw.original_source_packet_commit===selected.original_source_packet_commit&&selected.source_origin.commit===target.source_origin_commit&&selected.source_origin.path===target.source_origin_path&&selected.audit_origin.commit===target.audit_origin_commit&&selected.audit_origin.path===target.audit_origin_path);
 for(const role of ["source","audit"]){
  const original=I.originalFiles[target[role+"_path"].slice(I.gatePrefix.length+1)],p=selected[role+"_origin"],cp=selected["compiled_"+role];
  check("actual original "+role+" exists "+i,!!original);
  if(original){checkPin("actual original "+role+" "+i,original.content,p);check("actual Git "+role+" "+i,original.sha===p.git_blob);}
  check("compiled "+role+" pins "+i,cp.commit===R.original.head_sha&&cp.path===target[role+"_path"]&&cp.bytes===p.bytes&&cp.sha256===p.sha256&&cp.git_blob===p.git_blob&&p.bytes===target[role+"_bytes"]&&p.sha256===target[role+"_sha256"]&&p.git_blob===target[role+"_git_blob"]);
 }
 check("accepted source "+i,selected.source_origin.bytes===accepted.source_bytes&&selected.source_origin.sha256===accepted.source_sha256&&raw.source_bytes===accepted.source_bytes&&raw.source_sha256===accepted.source_sha256);
 check("original object "+i,selected.object.bytes===accepted.object.bytes&&selected.object.sha256===accepted.object.sha256&&equal(raw.object,accepted.object)&&selected.object.git_blob===null&&selected.object.original_member==="actual-target-files/"+selected.module.replace(/\./g,"/")+".olean");
 check("complete endpoints full"+[2,2,1,1,2,2][i],selected.endpoints.length===[2,2,1,1,2,2][i]&&equal(selected.endpoints,accepted.endpoints)&&equal(selected.full_public_types,full.full_public_types)&&equal(selected.full_expanded_types,full.full_expanded_types));
 check("complete actual receipts "+i,equal(raw.stage_receipts,accepted.stage_receipts)&&raw.stage_receipts.length===3&&raw.stage_receipts.every(x=>x.status==="PASS"));
 check("observed allowed axioms "+i,equal(raw.observed_axioms,accepted.observed_axioms)&&Object.values(raw.observed_axioms).flat().every(x=>["Classical.choice","Quot.sound","propext"].includes(x)));
 check("no trace ledger native promotion "+i,raw.trace===null&&raw.canonical_replay_key===null&&raw.old_module_builds===0&&raw.old_module_replays===0&&raw.canonical_verifier_invoked===false&&raw.ledger_written===false);
}

checkPin("actual collector",I.originalFiles["prepare_affine_nine_consumers_gate.py"].content,B.collector);
checkPin("actual restorer",I.originalFiles["restore_original_members.py"].content,B.additional_restorer);
checkPin("actual additional descriptor",I.originalFiles["ADDITIONAL_ORIGINAL_IMPORTS.json"].content,B.additional_descriptor);
check("237 original uploaded",/237 files uploaded/.test(I.savedLog));
const members=B.groups.flatMap(x=>x.paths),additional=JSON.parse(I.originalFiles["ADDITIONAL_ORIGINAL_IMPORTS.json"].content);
const derived=V(scope,I.acceptance,I.originalFiles["prepare_affine_nine_consumers_gate.py"].content,additional,JSON.parse(I.baselineMetadata["MEMBER_BOUND.json"].content));
check("complete237 source derived",B.groups.length===7&&B.groups.every(x=>x.count===x.paths.length)&&members.length===237&&new Set(members).size===237&&equal(members.slice().sort(),B.expected_original_member_paths));
check("recomputed exact inventory",equal(derived.groups,B.groups)&&equal(derived.paths,B.expected_original_member_paths)&&derived.members===237&&derived.manifest_pins===236);
check("237 original236 pins",B.expected_original_members===237&&B.expected_original_manifest_pins===236);
check("252 paths below300",B.transport_extra_paths.length===15&&B.expected_carrier_paths.length===252&&new Set(B.expected_carrier_paths).size===252&&equal(B.expected_carrier_paths.slice().sort(),[...members.map(x=>"members/"+x),...B.transport_extra_paths].sort())&&B.complete_compare_limit===300);
check("five exact chunks",equal(B.chunks.map(x=>x.bytes),[2097152,2097152,2097152,2097152,543022])&&B.chunks.reduce((n,x)=>n+x.bytes,0)===8931630&&B.chunks.every((x,i)=>x.index===i&&x.offset===i*2097152&&x.path==="archive_parts/part-"+String(i).padStart(4,"0")+".bin"));
check("resource caps preserved",S.caps.archive_bytes===67108864&&S.caps.member_bytes===67108864&&S.caps.total_expanded_bytes===268435456&&S.caps.api_response_bytes===16777216&&S.caps.copier_wall_seconds===1200&&S.caps.workflow_minutes===30&&S.caps.chunk_bytes===2097152);
check("tight member caps",S.caps.zip_members===237&&S.caps.carrier_files===252&&B.max_members_proposed===237&&B.max_carrier_files_proposed===252);
check("exact publication maximum",S.publication.proposed_actual_maximum===252&&S.publication.complete_added_file_limit===300);
check("request unfrozen",R.status==="UNFROZEN"&&R.expected_activation_parent_sha===null&&R.root_control_review===null);
check("one fixed acquisition",R.artifact_download_attempts===1&&equal(R.original_artifact_acquisitions,{prior:0,current:1,total:1})&&R.proof_native_commands===0);
check("single expected head ref",R.publish_mode==="expected-head-nonforce-single-ref"&&R.branch==="research/serotine95-six-profiles-original-archive-20261224");
check("actual original r1 branch guard",F[roles.controller].content.includes('run.get("head_branch")=="research/serotine95-affine-nine-consumers-r1-native-20261224"'));
check("current intake pending",T.current_reader===null&&T.current_carrier===null&&T.current_intake_report===null&&T.current_restoration_descriptors===null&&T.restoration_ready===false&&T.root_owns_original_acquisition===true&&T.new_accepted_proof_runs===0);
check("actual carrier pending",O.actual_carrier===null&&O.actual_restoration_descriptors===null&&O.actual_intake_report===null&&B.actual_original_member_count===null&&B.actual_original_manifest_pins===null);

const frames=J("METADATA_DELTA.json").frames;
check("three complete metadata frames",frames.length===3);
for(const f of frames){
 check("baseline metadata exact "+f.path,f.before===I.baselineMetadata[f.path].content);
 check("current metadata exact "+f.path,f.after===F[f.path].content);
 checkPin("old metadata "+f.path,f.before,f.before_pin);checkPin("new metadata "+f.path,f.after,f.after_pin);
 check("whole metadata inverse "+f.path,f.complete_inverse.from===f.after&&f.complete_inverse.to===f.before);
}
const doc=J("FINAL_BINDING_DELTA.json"),frame=doc.raw_frame,old=JSON.parse(frame.before);
check("documentary binding only",doc.reviewed_commit===I.core&&doc.fields.length===11&&doc.role_files_changed===false&&doc.controller_hook_workflow_request_changed===false&&doc.source_objects_or_receipts_changed===false&&doc.documentary_only===true);
check("raw core contract exact",frame.path==="CONTROL_REVIEW_CONTRACT.json"&&frame.before===I.coreContract.content&&frame.after===F["CONTROL_REVIEW_CONTRACT.json"].content);
checkPin("core contract",frame.before,frame.before_pin);checkPin("final contract",frame.after,frame.after_pin);
for(const k of ["reviewed_commit","source_snapshot","required_report_reviewed_commit"]){check("core binding "+k,old[k]===null);old[k]=I.core;}
for(const k of Object.keys(C.input_roles)){check("role binding "+k,old.input_roles[k].commit===null);old.input_roles[k].commit=I.core;}
check("whole eleven binding inverse",equal(old,C)&&frame.inverse.from===frame.after&&frame.inverse.to===frame.before);
const expectedFinal=["CONTROL_REVIEW_CONTRACT.json","CORE_READBACK_RECEIPT.json","FINAL_BINDING_DELTA.json","PUBLICATION_READBACK.json"];
check("actual final scope four documents",I.finalCompare.files.length===4&&equal(I.finalCompare.files.map(x=>x.filename.slice(I.prefix.length+1)).sort(),expectedFinal.sort())&&I.finalCompare.files.every(x=>x.filename.startsWith(I.prefix+"/")&&x.status===(x.filename.endsWith("/CONTROL_REVIEW_CONTRACT.json")?"modified":"added")));
const blockers=checks.filter(x=>!x.pass).map(x=>x.name);
return {schema:"p196-independent-original-archive-control-review-v1",status:blockers.length?"BLOCKED":"PASS",reviewer:"/root",source_author:"/root/incoming_repair_gate",reviewed_commit:I.core,reviewed_source_snapshot:I.core,complete_packet:I.final,original:C.original,controller:C.input_roles[roles.controller],hook:C.input_roles[roles.hook],workflow:C.input_roles[roles.workflow],input_roles:C.input_roles,checks_passed:checks.length-blockers.length,checks_failed:blockers.length,checks,blockers,baseline:{core:BB.core,complete:BB.complete,genuine_review:BB.genuine_review,actual_successful_transport:51968298980},exact_edits:{controller:18,hook:1,workflow:5,controller_callables_unchanged:25,controller_callables:32,regions:35},native_proof_commands:0,original_artifact_requests:0,original_log_endpoint_requests:0,archival_program_invocations:0,self_test_invocations:0,validator_invocations:0,intake_invocations:0,binary_body_reads:0,ref_mutations:0,activation_performed:false,actual_carrier:null,ready_restoration_descriptor:null,current_request_status:R.status,mathematical_acceptance:"Original six/full10 accepted evidence reused; no new theorem acceptance from this control review.",original196_status:"UNDECIDED",qualification:"Current immutable control/source/receipt and metadata review. Original ZIP acquisition, actual member custody, saved-byte intake and readiness remain pending."};
}


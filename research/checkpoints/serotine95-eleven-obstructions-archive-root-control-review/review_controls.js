function reviewElevenObstructionArchive(I,U,G,P){
const checks=[],check=(name,pass)=>checks.push({name,pass:pass===true});
const equal=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
const pin=s=>{const b=U.utf8encode(s);return {bytes:b.length,sha256:U.sha256(b),git_blob:G(b,U)};};
const checkPin=(n,s,p)=>{const a=pin(s);for(const k of ["bytes","sha256","git_blob"])check(n+" "+k,a[k]===p[k]);};
const F=I.files,J=n=>JSON.parse(F[n].content),C=J("CONTROL_REVIEW_CONTRACT.json"),D=J("CONTROL_DELTA.json"),O=J("ORIGINAL_BINDINGS.json"),R=J("REQUEST.json"),S=J("STORAGE_CONTRACT.json"),B=J("MEMBER_BOUND.json"),T=J("INTAKE_ROUTE.json"),N=J("FUNCTION_BINDINGS.json");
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
 check("edit count "+e.role,e.substitutions.length===({controller:16,hook:1,workflow:5})[e.role]);
 let forward=old;for(const x of e.substitutions){check(e.role+" original "+x.label,forward.split(x.before).length-1===x.count);forward=forward.split(x.before).join(x.after);}check(e.role+" whole forward",forward===current);
 let inverse=current;for(const x of [...e.substitutions].reverse()){check(e.role+" inverse "+x.label,inverse.split(x.after).length-1===x.count);inverse=inverse.split(x.after).join(x.before);}check(e.role+" whole inverse",inverse===old);
}
const peer=JSON.parse(I.baseline.genuinePeer.content),bundle=JSON.parse(I.baseline.executedBundle.content);
checkPin("genuine baseline report",I.baseline.genuinePeer.content,D.baseline.independent_review);
check("genuine accepted baseline",peer.status==="PASS"&&peer.checks_failed===0&&peer.reviewed_commit===D.baseline.core);
check("root accepted baseline",I.baseline.rootReview.status==="PASS"&&I.baseline.rootReview.checks_failed===0&&I.baseline.rootReview.reviewed_commit===D.baseline.core);
checkPin("actual executed bundle",I.baseline.executedBundle.content,D.baseline.executed_controls);
for(const e of D.executable_changes){const m=bundle.files[J("EXECUTED_BASELINE_BINDINGS.json").executed_files[e.role].path];check("executed exact "+e.role,!!m&&U.utf8decode(U.b64decode(m.content))===I.baseline[e.role].content);}
const before=P(I.baseline.controller.content),after=P(F[roles.controller].content);
check("complete region census",before.length===35&&after.length===35&&N.total_regions===35);
for(const row of N.regions){const a=before.find(x=>x.name===row.name),b=after.find(x=>x.name===row.name);check("region present "+row.name,!!a&&!!b&&a.kind===row.kind&&b.kind===row.kind);if(a&&b){checkPin("old region "+row.name,a.body,row.before);checkPin("new region "+row.name,b.body,row.after);check("region equality "+row.name,(a.body===b.body)===row.byte_identical);}}
const changed=after.filter(x=>x.kind==="def"&&x.body!==before.find(y=>y.name===x.name)?.body).map(x=>x.name);
check("six changed callables",equal(changed,N.changed_callables)&&changed.length===6);
check("26 of32 callables unchanged",after.filter(x=>x.kind==="def").length===32&&after.filter(x=>x.kind==="def"&&x.body===before.find(y=>y.name===x.name)?.body).length===26);

check("same original identity",equal(R.original,C.original)&&equal(O.original,C.original)&&equal(S.original,C.original));
check("fixed original",R.original.run_id===51961438920&&R.original.job_id===160655405263&&R.original.run_attempt===1&&R.original.head_sha==="4df62814ad327a5ac9cbd5839b0b340d4d49ed96"&&R.original.artifact_id===17917590669&&R.original.artifact_bytes===7382699&&R.original.artifact_sha256==="011cf53da6abd2e6d723992c6e9ce57986155449af5e182685461253809998b5");
check("failure preserved",R.original.conclusion==="failure"&&O.whole_cohort_native_acceptance===false);
check("actual accepted partition",equal(O.partition,I.acceptance.partition)&&equal(O.accepted_modules,I.acceptance.accepted)&&O.accepted_endpoint_count===4);
checkPin("saved original terminal",I.savedLog,O.saved_terminal);checkPin("saved acceptance",I.savedAcceptance,O.acceptance_report);
check("original acceptance reused",I.acceptance.checks_passed===268&&I.acceptance.checks_failed===0&&I.acceptance.accepted_module_count===2);
checkPin("actual collector",I.collector.content,B.collector);
check("saved182 upload",/182 files/.test(I.savedLog));
const members=B.groups.flatMap(x=>x.paths);
check("182 source-derived members",B.groups.length===7&&B.groups.every(x=>x.count===x.paths.length)&&members.length===182&&new Set(members).size===182&&equal(members,B.expected_original_member_paths));
check("182 original181 pins",B.expected_original_members===182&&B.expected_original_manifest_pins===181);
check("196 carrier below300",B.transport_extra_paths.length===14&&Array.isArray(B.expected_carrier_paths)&&B.expected_carrier_paths.length===196&&new Set(B.expected_carrier_paths).size===196&&equal(B.expected_carrier_paths,[...members.map(x=>"members/"+x),...B.transport_extra_paths])&&B.complete_compare_limit===300&&196<300);
check("four exact chunks",equal(B.chunks.map(x=>x.bytes),[2097152,2097152,2097152,1091243])&&B.chunks.reduce((s,x)=>s+x.bytes,0)===7382699);
check("caps preserved",S.caps.archive_bytes===67108864&&S.caps.member_bytes===67108864&&S.caps.total_expanded_bytes===268435456&&S.caps.api_response_bytes===16777216&&S.caps.copier_wall_seconds===1200&&S.caps.workflow_minutes===30);
check("tight member caps",S.caps.zip_members===182&&S.caps.carrier_files===196&&B.max_members_proposed===182&&B.max_carrier_files_proposed===196);
check("request unfrozen",R.status==="UNFROZEN"&&R.expected_activation_parent_sha===null&&R.root_control_review===null);
check("one fixed acquisition",R.artifact_download_attempts===1&&equal(R.original_artifact_acquisitions,{prior:0,current:1,total:1})&&R.proof_native_commands===0);
check("single expected-head ref",R.publish_mode==="expected-head-nonforce-single-ref"&&R.branch==="research/serotine95-eleven-obstructions-archive-20261224");
check("r1 original guard",F[roles.controller].content.includes('run.get("head_branch")=="research/serotine95-affine-nine-consumers-r1-native-20261224"'));
check("intake remains pending",T.readiness===false&&T.actual_report===null&&T.actual_descriptors===null&&T.intake_code===null&&T.intake_review===null);
check("carrier remains pending",O.actual_carrier===null&&O.actual_restoration_descriptors===null&&O.actual_intake_report===null&&B.actual_original_member_count===null&&B.actual_original_manifest_pins===null);
check("six accepted stages",equal(O.successful_accepted_stage_names,["01-compile","01-replay","01-audit","02-compile","02-replay","02-audit"]));
check("failed third separate",O.failed_stage_name==="03-compile"&&O.partition.failed.length===1&&O.partition.unattempted.length===1);
check("two selected modules",O.selected_modules.length===2);
for(let i=0;i<2;i++){
 const selected=O.selected_modules[i],accepted=I.acceptance.accepted[i],full=I.fullTypes.modules.find(x=>x.module===selected.module);
 const names=["P196.Actual196NongrowthAdjacency.ElevenFourteenZeroIncomingObstruction","P196.Actual196NongrowthAdjacency.ElevenFourteenOneIncomingObstruction"];
 const sizes=[558640,1077400],digests=["4170ac3377b32c157e24e7cb58036f07be6816ffd47c2f542c40010e24811868","c4c6e7074f8a0e584b1cc08075e8a67be46c0783a5277d81a0ce99739691f6ab"];
 check("fixed accepted provider "+i,selected.module===names[i]&&selected.module===accepted.module&&selected.run_id===51961438920&&selected.run_attempt===1);
 check("accepted object "+i,selected.object.bytes===accepted.object.bytes&&selected.object.sha256===accepted.object.sha256&&selected.object.bytes===sizes[i]&&selected.object.sha256===digests[i]);
 check("complete full"+[3,1][i],selected.endpoints.length===[3,1][i]&&equal(selected.endpoints,accepted.endpoints)&&equal(selected.full_public_types,full.full_public_types)&&equal(selected.full_expanded_types,full.full_expanded_types));
 check("accepted receipts "+i,equal(selected.stage_receipts,accepted.stage_receipts)&&selected.stage_receipts.length===3&&selected.stage_receipts.every(x=>x.status==="PASS"));
 check("accepted axioms "+i,equal(selected.observed_axioms,accepted.observed_axioms));
 check("no replay promotion "+i,selected.trace===null&&selected.canonical_replay_key===null);
 check("selected source binding "+i,selected.source.bytes===accepted.source_bytes&&selected.source.sha256===accepted.source_sha256&&selected.source_commit===accepted.source_commit&&selected.original_source_packet_commit===accepted.original_source_packet_commit);
}
check("exact consistent publication maximum",S.publication.proposed_actual_maximum===196&&S.publication.complete_added_file_limit===300);

const doc=J("FINAL_BINDING_DELTA.json");
check("one documentary binding",doc.frames.length===1&&doc.frames[0].semantic_change_count===11&&doc.production_code_change_count===0);
const frame=doc.frames[0],obj=JSON.parse(frame.before);
check("sole contract change",frame.path==="CONTROL_REVIEW_CONTRACT.json"&&frame.after===F["CONTROL_REVIEW_CONTRACT.json"].content&&frame.semantic_change_count===11);
for(const k of ["reviewed_commit","source_snapshot","required_report_reviewed_commit"]){check("null-to-core "+k,obj[k]===null);obj[k]=I.core;}
for(const k of Object.keys(C.input_roles)){check("null-to-core role "+k,obj.input_roles[k].commit===null);obj.input_roles[k].commit=I.core;}
check("whole documentary inverse",equal(obj,JSON.parse(frame.after)));
checkPin("bound contract",frame.after,frame.after_pin);
check("core contract metadata",I.coreDirectory.some(x=>x.name==="CONTROL_REVIEW_CONTRACT.json"&&x.sha===frame.before_pin.git_blob));
const obs=JSON.parse(I.baselineObservation.content),receipt=JSON.parse(I.baselineReceipt.content),eb=J("EXECUTED_BASELINE_BINDINGS.json");
checkPin("actual baseline observation",I.baselineObservation.content,D.baseline.execution_observation);
checkPin("actual baseline receipt",I.baselineReceipt.content,D.baseline.transport_receipt);
check("baseline actual success",obs.carrier==="a6ba29137887546c808cbf3a32438a953c84978c"&&obs.run.id===51957088858&&obs.run.conclusion==="success"&&obs.job.id===160641754250&&obs.job.conclusion==="success");
check("baseline executed binding",eb.baseline.carrier===obs.carrier&&eb.baseline.current_execution_outcome==="SUCCESS"&&eb.baseline.execution_observation.commit==="011aa6ac052d1842c519a37838e1c68a3ca60476");
check("honest pre-ref status",receipt.ref_update_status==="NOT_ATTEMPTED"&&eb.baseline.frozen_receipt_ref_status==="NOT_ATTEMPTED");
check("baseline original once",equal(receipt.original_artifact_acquisitions,{current:1,prior:0,total:1})&&eb.current_original_requests===0);
check("baseline unchanged exact controller",I.baseline.rootReview.controller.git_blob===pin(I.baseline.controller.content).git_blob);

const correction=J("DOCUMENTARY_CORRECTION.json");
check("blocked old packet retained",correction.blocked_prior_core===I.oldCore&&correction.blocked_prior_final===I.oldFinal&&correction.status==="DOCUMENTARY_ONLY_SOURCE_BYTES_UNCHANGED");
check("three exact correction frames",correction.frames.length===3&&equal(correction.frames.map(x=>x.path),["STORAGE_CONTRACT.json","PREPARATION.json","CONTROL_REVIEW_CONTRACT.json"]));
for(const f of correction.frames){
 check("actual old correction frame "+f.path,f.before===I.oldFiles[f.path].content);
 checkPin("correction before "+f.path,f.before,f.before_pin);checkPin("correction after "+f.path,f.after,f.after_pin);
 check("actual current core correction frame "+f.path,I.coreDirectory.some(x=>x.name===f.path&&x.sha===f.after_pin.git_blob&&x.size===f.after_pin.bytes));
 check("actual complete correction after "+f.path,f.after===(f.path==="CONTROL_REVIEW_CONTRACT.json"?frame.before:F[f.path].content));
}
const sc=correction.frames[0],sp=correction.frames[1],cr=correction.frames[2];
const oldStorage=JSON.parse(sc.before);oldStorage.publication.proposed_actual_maximum=196;
check("only maximum185 to196",JSON.parse(sc.before).publication.proposed_actual_maximum===185&&equal(oldStorage,JSON.parse(sc.after)));
const oldPrep=JSON.parse(sp.before);oldPrep.files["STORAGE_CONTRACT.json"].sha256=sc.after_pin.sha256;oldPrep.files["STORAGE_CONTRACT.json"].git_blob=sc.after_pin.git_blob;
check("only preparation storage pins",equal(oldPrep,JSON.parse(sp.after)));
const oldContract=JSON.parse(cr.before);
for(const k of ["reviewed_commit","source_snapshot","required_report_reviewed_commit"])oldContract[k]=null;
for(const k of Object.keys(oldContract.input_roles))oldContract.input_roles[k].commit=null;
for(const f of [sc,sp]){const r=oldContract.input_roles[f.path];r.sha256=f.after_pin.sha256;r.git_blob=f.after_pin.git_blob;r.git_blob_sha1=f.after_pin.git_blob;}
check("only contract reset and current role pins",equal(oldContract,JSON.parse(cr.after)));
for(const k of ["archive_original.py","expected_head_hook.py",roles.workflow,"REQUEST.json","CONTROL_DELTA.json","FUNCTION_BINDINGS.json","MEMBER_BOUND.json","ORIGINAL_BINDINGS.json"])
 check("original core stable "+k,F[k].content===I.oldFiles[k].content);
const compareExpected={core:{"CONTROL_REVIEW_CONTRACT.json":"modified","DOCUMENTARY_CORRECTION.json":"added","PREPARATION.json":"modified","STORAGE_CONTRACT.json":"modified"},binding:{"CONTROL_REVIEW_CONTRACT.json":"modified","CORE_READBACK_RECEIPT.json":"modified","FINAL_BINDING_DELTA.json":"modified"},final:{"PUBLICATION_READBACK.json":"modified"}};
for(const [phase,e]of Object.entries(compareExpected)){const cmp=I.correctionComparisons[phase];check("actual exact documentary compare "+phase,!cmp.too_large&&cmp.files.length===Object.keys(e).length&&cmp.files.every(x=>e[x.filename.slice(I.prefix.length+1)]===x.status&&x.filename.startsWith(I.prefix+"/")));}

const blockers=checks.filter(x=>!x.pass).map(x=>x.name);
return {schema:C.required_report_schema,status:blockers.length?"BLOCKED":"PASS",reviewer:"Root95/Bowen",source_author:"R134",reviewed_commit:I.core,reviewed_source_snapshot:I.core,complete_packet:I.final,original:C.original,controller:C.input_roles[roles.controller],hook:C.input_roles[roles.hook],workflow:C.input_roles[roles.workflow],input_roles:C.input_roles,checks_passed:checks.length-blockers.length,checks_failed:blockers.length,checks,blockers,baseline:{genuine_review:D.baseline.independent_review,genuine_checks_reused:peer.checks_passed,root_review:D.baseline.root_review,root_checks_reused:I.baseline.rootReview.checks_passed,executed_controls:D.baseline.executed_controls},exact_edits:D.substitution_counts,native_proof_commands:0,original_artifact_requests:0,original_log_endpoint_requests:0,archival_program_invocations:0,self_test_invocations:0,activation_performed:false,actual_carrier:null,ready_restoration_descriptor:null,current_request_status:"UNFROZEN",mathematical_acceptance:null,original196_status:"UNDECIDED",qualification:"Current independent source/control review only. Previously accepted genuine and Root NineFourteen controls are reused; no old native proof or transcript verifier is rerun. No Python copier, ZIP reader, compiler, original endpoint, or ref mutation executed. Current artifact remains UNREAD0 and actual intake remains pending."};
}

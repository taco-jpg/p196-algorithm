function reviewNineFourteenArchive(I,U,G,P){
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
for(const e of D.executable_changes){const m=bundle.files[e.baseline_path];check("executed exact "+e.role,!!m&&U.utf8decode(U.b64decode(m.content))===I.baseline[e.role].content);}
const before=P(I.baseline.controller.content),after=P(F[roles.controller].content);
check("complete region census",before.length===35&&after.length===35&&N.region_count===35);
for(const row of N.regions){const a=before.find(x=>x.name===row.name),b=after.find(x=>x.name===row.name);check("region present "+row.name,!!a&&!!b&&a.kind===row.kind&&b.kind===row.kind);if(a&&b){checkPin("old region "+row.name,a.body,row.before);checkPin("new region "+row.name,b.body,row.after);check("region equality "+row.name,(a.body===b.body)===row.byte_identical);}}
const changed=after.filter(x=>x.kind==="def"&&x.body!==before.find(y=>y.name===x.name)?.body).map(x=>x.name);
check("six changed callables",equal(changed,N.changed_callable_names)&&changed.length===6);
check("26 of32 callables unchanged",after.filter(x=>x.kind==="def").length===32&&after.filter(x=>x.kind==="def"&&x.body===before.find(y=>y.name===x.name)?.body).length===26);

check("same original identity",equal(R.original,C.original)&&equal(O.original,C.original)&&equal(S.original,C.original));
check("fixed original",R.original.run_id===51948507121&&R.original.job_id===160614847057&&R.original.run_attempt===1&&R.original.head_sha==="acb4a6cc2be6ae90b0f0d6f696cc352b62bc0bcd"&&R.original.artifact_id===17912007860&&R.original.artifact_bytes===7573863&&R.original.artifact_sha256==="3919a3a20c115771e6b27985f80515acaa60ed14659decd81e3f8f5e563c7b58");
check("failure preserved",R.original.conclusion==="failure"&&O.whole_cohort_native_acceptance===false);
check("actual accepted partition",equal(O.partition,I.acceptance.partition)&&equal(O.accepted_modules,I.acceptance.accepted)&&O.accepted_endpoint_count===1);
checkPin("saved original terminal",I.savedLog,O.saved_terminal);checkPin("saved acceptance",I.savedAcceptance,O.acceptance_report);
check("original acceptance reused",I.acceptance.checks_passed===177&&I.acceptance.checks_failed===0&&I.acceptance.accepted_module_count===1);
checkPin("actual collector",I.collector.content,B.collector);
check("saved171 upload",/171 files/.test(I.savedLog));
const members=B.groups.flatMap(x=>x.paths);
check("171 source-derived members",B.groups.length===7&&B.groups.every(x=>x.count===x.paths.length)&&members.length===171&&new Set(members).size===171&&equal(members,B.expected_original_member_paths));
check("171 original170 pins",B.expected_original_members===171&&B.expected_original_manifest_pins===170);
check("185 carrier below300",B.transport_extra_paths.length===14&&Array.isArray(B.expected_carrier_paths)&&B.expected_carrier_paths.length===185&&new Set(B.expected_carrier_paths).size===185&&equal(B.expected_carrier_paths,[...members.map(x=>"members/"+x),...B.transport_extra_paths])&&B.complete_compare_limit===300&&185<300);
check("four exact chunks",equal(B.chunks.map(x=>x.bytes),[2097152,2097152,2097152,1282407])&&B.chunks.reduce((s,x)=>s+x.bytes,0)===7573863);
check("caps preserved",S.caps.archive_bytes===67108864&&S.caps.member_bytes===67108864&&S.caps.total_expanded_bytes===268435456&&S.caps.api_response_bytes===16777216&&S.caps.copier_wall_seconds===1200&&S.caps.workflow_minutes===30);
check("tight member caps",S.caps.zip_members===171&&S.caps.carrier_files===185&&B.max_members_proposed===171&&B.max_carrier_files_proposed===185);
check("request unfrozen",R.status==="UNFROZEN"&&R.expected_activation_parent_sha===null&&R.root_control_review===null);
check("one fixed acquisition",R.artifact_download_attempts===1&&equal(R.original_artifact_acquisitions,{prior:0,current:1,total:1})&&R.proof_native_commands===0);
check("single expected-head ref",R.publish_mode==="expected-head-nonforce-single-ref"&&R.branch==="research/serotine95-nine-fourteen-archive-20261224");
check("r1 original guard",F[roles.controller].content.includes('run.get("head_branch")=="research/serotine95-affine-nine-consumers-r1-native-20261224"'));
check("intake remains pending",T.readiness===false&&T.actual_report===null&&T.actual_descriptors===null&&T.intake_code===null&&T.intake_review===null);
check("carrier remains pending",O.actual_carrier===null&&O.actual_restoration_descriptors===null&&O.actual_intake_report===null&&B.actual_original_member_count===null&&B.actual_original_manifest_pins===null);
check("three accepted stages",equal(O.successful_accepted_stage_names,["01-compile","01-replay","01-audit"]));
check("failed second separate",O.failed_stage_name==="02-compile"&&O.partition.failed.length===1&&O.partition.unattempted.length===2);
check("one selected module",O.selected_modules.length===1);
const selected=O.selected_modules[0],accepted=I.acceptance.accepted[0],full=I.fullTypes.modules.find(x=>x.module===selected.module);
check("fixed accepted provider",selected.module==="P196.Actual196NongrowthAdjacency.NineFourteenTenTwoIncomingProfile"&&selected.module===accepted.module&&selected.run_id===51948507121&&selected.run_attempt===1);
check("accepted object",selected.object.bytes===accepted.object.bytes&&selected.object.sha256===accepted.object.sha256&&selected.object.bytes===2243912&&selected.object.sha256==="4376289a0e18ae89c58cee3fbad275356301737885e1f8baf788f3c1f2f9a273");
check("complete full1",selected.endpoints.length===1&&equal(selected.endpoints,accepted.endpoints)&&equal(selected.full_public_types,full.full_public_types)&&equal(selected.full_expanded_types,full.full_expanded_types));
check("accepted receipts",equal(selected.stage_receipts,accepted.stage_receipts)&&selected.stage_receipts.length===3&&selected.stage_receipts.every(x=>x.status==="PASS"));
check("accepted axioms",equal(selected.observed_axioms,accepted.observed_axioms));
check("no replay promotion",selected.trace===null&&selected.canonical_replay_key===null);

const doc=J("CORE_BINDING_DELTA.json");
check("one documentary binding",doc.changes.length===1&&doc.changed_documentary_fields===11&&doc.executable_changes===0);
const frame=doc.changes[0],obj=JSON.parse(frame.before);
check("sole contract change",frame.path==="CONTROL_REVIEW_CONTRACT.json"&&frame.after===F["CONTROL_REVIEW_CONTRACT.json"].content&&frame.leaf_changes.length===11);
for(const k of ["reviewed_commit","source_snapshot","required_report_reviewed_commit"]){check("null-to-core "+k,obj[k]===null);obj[k]=I.core;}
for(const k of Object.keys(C.input_roles)){check("null-to-core role "+k,obj.input_roles[k].commit===null);obj.input_roles[k].commit=I.core;}
check("whole documentary inverse",equal(obj,JSON.parse(frame.after)));
checkPin("bound contract",frame.after,frame.after_pin);
check("core contract metadata",I.coreDirectory.some(x=>x.name==="CONTROL_REVIEW_CONTRACT.json"&&x.sha===frame.before_pin.git_blob));
const obs=JSON.parse(I.baselineObservation.content),receipt=JSON.parse(I.baselineReceipt.content),eb=J("EXECUTED_BASELINE_BINDINGS.json");
checkPin("actual baseline observation",I.baselineObservation.content,D.baseline.execution_observation);
checkPin("actual baseline receipt",I.baselineReceipt.content,D.baseline.transport_receipt);
check("baseline actual success",obs.carrier==="626d4fd81664bf659634ab48d2ce0a6c3e5cfb2e"&&obs.run.id===51947927175&&obs.run.conclusion==="success"&&obs.job.id===160613025659&&obs.job.conclusion==="success");
check("baseline executed binding",eb.carrier_commit===obs.carrier&&eb.archive_run===obs.run.id&&eb.archive_job===obs.job.id&&eb.actual_post_job_conclusion==="success");
check("honest pre-ref status",receipt.ref_update_status==="NOT_ATTEMPTED"&&eb.immutable_receipt_ref_update_status==="NOT_ATTEMPTED");
check("baseline original once",equal(receipt.original_artifact_acquisitions,{current:1,prior:0,total:1})&&eb.actual_original_acquisitions===1);
check("baseline unchanged exact controller",I.baseline.rootReview.controller.git_blob===pin(I.baseline.controller.content).git_blob);
check("selected source binding",selected.source.bytes===accepted.source_bytes&&selected.source.sha256===accepted.source_sha256&&selected.source_commit===accepted.source_commit&&selected.original_source_packet_commit===accepted.original_source_packet_commit);
const blockers=checks.filter(x=>!x.pass).map(x=>x.name);
return {schema:C.required_report_schema,status:blockers.length?"BLOCKED":"PASS",reviewer:"Root95/Bowen",source_author:"R134",reviewed_commit:I.core,reviewed_source_snapshot:I.core,complete_packet:I.final,original:C.original,controller:C.input_roles[roles.controller],hook:C.input_roles[roles.hook],workflow:C.input_roles[roles.workflow],input_roles:C.input_roles,checks_passed:checks.length-blockers.length,checks_failed:blockers.length,checks,blockers,baseline:{genuine_review:D.baseline.independent_review,genuine_checks_reused:peer.checks_passed,root_review:D.baseline.root_review,root_checks_reused:I.baseline.rootReview.checks_passed,executed_controls:D.baseline.executed_controls},exact_edits:D.substitution_counts,native_proof_commands:0,original_artifact_requests:0,original_log_endpoint_requests:0,archival_program_invocations:0,self_test_invocations:0,activation_performed:false,actual_carrier:null,ready_restoration_descriptor:null,current_request_status:"UNFROZEN",mathematical_acceptance:null,original196_status:"UNDECIDED",qualification:"Current independent source/control review only. Accepted303 genuine and477 Root baseline checks are reused; no old native proof or transcript verifier is rerun. No Python copier, ZIP reader, compiler, original endpoint, or ref mutation executed. Current artifact remains UNREAD0 and actual intake remains pending."};
}

function reviewTwoObstructionArchive(input,U,G,P) {
const checks=[],check=(name,pass)=>checks.push({name,pass:pass===true});
const equal=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
const pin=t=>{const b=U.utf8encode(t);return{bytes:b.length,sha256:U.sha256(b),git_blob:G(b,U)}};
const checkPin=(label,text,p)=>{const actual=pin(text);for(const k of ["bytes","sha256","git_blob"])check(label+" "+k,actual[k]===p[k]);};
const F=input.files,J=n=>JSON.parse(F[n].content),contract=J("CONTROL_REVIEW_CONTRACT.json"),delta=J("CONTROL_DELTA.json"),
 original=J("ORIGINAL_BINDINGS.json"),request=J("REQUEST.json"),storage=J("STORAGE_CONTRACT.json"),bound=J("MEMBER_BOUND.json"),
 route=J("INTAKE_ROUTE.json"),functions=J("FUNCTION_BINDINGS.json");
check("exact reviewed core",contract.reviewed_commit===input.core&&contract.source_snapshot===input.core);
check("exact report requirement",contract.required_report_schema==="p196-independent-original-archive-control-review-v1"&&contract.required_report_status==="PASS");
check("eight exact input roles",Object.keys(contract.input_roles).length===8);
for(const [name,role]of Object.entries(contract.input_roles)){
 checkPin("current role "+name,F[name].content,role);
 check("actual Git metadata "+name,F[name].sha===role.git_blob);
 check("core same-role metadata "+name,input.coreDirectory.some(x=>x.name===name&&x.sha===role.git_blob&&x.size===role.bytes));
 check("immutable core binding "+name,role.commit===input.core&&role.path===input.prefix+"/"+name);
}
const roles={controller:"archive_original.py",hook:"expected_head_hook.py",workflow:"research-serotine95-two-obstructions-original-archive.yml.txt"};
for(const [role,name]of Object.entries(roles)){
 const old=input.baseline[role].content,current=F[name].content,frame=delta.text_deltas.find(x=>x.role===role),changes=frame.substitutions;
 checkPin("actual baseline "+role,old,frame.before);
 check("patch count "+role,changes.length===({controller:17,hook:1,workflow:5})[role]);
 let forward=old;
 for(const d of changes){check(role+" original span "+d.label,forward.split(d.before).length-1===d.count);forward=forward.split(d.before).join(d.after);}
 check(role+" complete forward",forward===current);
 let inverse=current;
 for(const d of [...changes].reverse()){check(role+" inverse span "+d.label,inverse.split(d.after).length-1===d.count);inverse=inverse.split(d.after).join(d.before);}
 check(role+" complete inverse",inverse===old);
}
const peer=JSON.parse(input.baseline.genuinePeer.content);
checkPin("genuine baseline review",input.baseline.genuinePeer.content,delta.baseline.independent_review);
check("genuine baseline pass",peer.status==="PASS"&&peer.checks_failed===0&&peer.reviewed_commit===delta.baseline.core);
const bundle=JSON.parse(input.baseline.executedBundle.content);
checkPin("actual executed controls bundle",input.baseline.executedBundle.content,input.executedBindings.metadata_files["transport/CONTROL_BUNDLE.json"]);
for(const [role,name]of Object.entries(roles)){
 const oldPath=delta.baseline.prefix+"/"+(role==="workflow"?"research-serotine95-nine-two-original-archive.yml.txt":name),member=bundle.files[oldPath];
 check("executed baseline bytes "+role,!!member&&U.utf8decode(U.b64decode(member.content))===input.baseline[role].content);
}
const before=P(input.baseline.controller.content),after=P(F[roles.controller].content);
check("complete35 regions",before.length===35&&after.length===35&&functions.region_count===35);
for(const row of functions.regions){
 const a=before.find(x=>x.name===row.name),b=after.find(x=>x.name===row.name);
 check("region exists "+row.name,!!a&&!!b&&a.kind===row.kind&&b.kind===row.kind);
 if(a&&b){checkPin("old region "+row.name,a.body,row.before);checkPin("new region "+row.name,b.body,row.after);check("region equality "+row.name,(a.body===b.body)===row.byte_identical);}
}
const changed=after.filter(x=>x.kind==="def"&&x.body!==before.find(y=>y.name===x.name)?.body).map(x=>x.name);
check("exact seven changed callables",equal(changed,functions.changed_callable_names)&&changed.length===7);
check("25 unchanged of32 callables",after.filter(x=>x.kind==="def").length===32&&after.filter(x=>x.kind==="def"&&x.body===before.find(y=>y.name===x.name)?.body).length===25);
check("request still unfrozen",request.status==="UNFROZEN"&&request.expected_activation_parent_sha===null&&request.root_control_review===null);
check("shared original identity",equal(request.original,contract.original)&&equal(original.original,contract.original)&&equal(storage.original,contract.original));
check("sole fixed artifact",request.original.run_id===51943046501&&request.original.job_id===160597754089&&request.original.artifact_id===17910345882&&request.original.artifact_bytes===7183847&&request.original.artifact_sha256==="5c0577763aff945f7fe67b6e8856726fa1c21f23db3498df69e4b5f7ae47ff74");
check("original failure preserved",request.original.conclusion==="failure"&&original.whole_cohort_native_acceptance===false);
check("actual original partition",equal(original.partition,input.acceptance.partition));
check("actual first-two acceptance",equal(original.accepted_modules,input.acceptance.accepted)&&original.accepted_endpoint_count===4);
checkPin("saved original terminal",input.savedLog,original.saved_terminal);
checkPin("saved original acceptance",input.savedAcceptance,original.acceptance_report);
checkPin("actual original collector",input.collector.content,bound.collector);
check("saved196-file upload",/196 files/.test(input.savedLog));
const members=bound.groups.flatMap(x=>x.paths);
check("seven source-derived groups",bound.groups.length===7&&bound.groups.every(x=>x.paths.length===x.count)&&members.length===196&&new Set(members).size===196);
check("196 originals195 manifest pins",bound.expected_original_members===196&&bound.expected_original_manifest_pins===195);
check("actual directory unread",bound.actual_original_member_count===null&&bound.actual_original_manifest_pins===null);
check("210 carrier below300",bound.transport_extra_paths.length===14&&bound.expected_carrier_paths===210&&bound.complete_compare_limit===300);
check("four fixed chunks",equal(bound.chunks.map(x=>x.bytes),[2097152,2097152,2097152,892391])&&bound.chunks.reduce((s,x)=>s+x.bytes,0)===request.original.artifact_bytes);
check("unchanged resource caps",storage.caps.archive_bytes===67108864&&storage.caps.member_bytes===67108864&&storage.caps.total_expanded_bytes===268435456&&storage.caps.api_response_bytes===16777216&&storage.caps.copier_wall_seconds===1200&&storage.caps.workflow_minutes===30);
check("exact member/carrier bounds",storage.caps.zip_members===196&&storage.caps.carrier_files===210&&bound.max_members_proposed===196&&bound.max_carrier_files_proposed===210);
check("zero proof commands",request.proof_native_commands===0&&request.artifact_download_attempts===1);
check("one original acquisition only",equal(request.original_artifact_acquisitions,{prior:0,current:1,total:1}));
check("nonforce same-ref mode",request.publish_mode==="expected-head-nonforce-single-ref"&&request.branch==="research/serotine95-two-obstructions-archive-20261224");
check("current intake pending",route.readiness===false&&route.actual_report===null&&route.actual_descriptors===null&&route.intake_code===null&&route.intake_review===null);
check("no premature promotion",original.actual_carrier===null&&original.actual_restoration_descriptors===null&&original.actual_intake_report===null);
const final=J("CORE_BINDING_DELTA.json");
check("only contract documentary frame",final.frames.length===1&&final.frames[0].path==="CONTROL_REVIEW_CONTRACT.json"&&final.changes.length===11);
const frame=final.frames[0],obj=JSON.parse(frame.before);
check("final actual contract",frame.after===F["CONTROL_REVIEW_CONTRACT.json"].content);
for(const k of ["reviewed_commit","source_snapshot","required_report_reviewed_commit"]){check("null-to-core "+k,obj[k]===null);obj[k]=input.core;}
for(const k of Object.keys(contract.input_roles)){check("null-to-core input role "+k,obj.input_roles[k].commit===null);obj.input_roles[k].commit=input.core;}
check("complete documentary inverse",equal(obj,JSON.parse(frame.after)));
checkPin("actual final contract",frame.after,frame.after_pin);
check("core contract metadata",input.coreDirectory.some(x=>x.name==="CONTROL_REVIEW_CONTRACT.json"&&x.sha===frame.before_pin.git_blob));
check("fixed r1 original guard",F["archive_original.py"].content.includes('run.get("head_branch")=="research/serotine95-affine-nine-consumers-r1-native-20261224"'));
check("six accepted stage names",equal(original.successful_accepted_stage_names,["01-compile","01-replay","01-audit","02-compile","02-replay","02-audit"]));
check("third failed stage kept separate",original.failed_stage_name==="03-compile"&&original.partition.failed.length===1&&original.partition.unattempted.length===3);
check("selected two modules",original.selected_modules.length===2);
for(let i=0;i<2;i++){
 const selected=original.selected_modules[i],accepted=input.acceptance.accepted[i],full=input.fullTypes.modules.find(x=>x.module===selected.module);
 check("selected original module "+i,selected.module===accepted.module&&selected.run_id===51943046501&&selected.run_attempt===1);
 check("selected object "+i,selected.object.bytes===accepted.object.bytes&&selected.object.sha256===accepted.object.sha256);
 check("selected exact full2 "+i,equal(selected.endpoints,accepted.endpoints)&&selected.endpoints.length===2&&equal(selected.full_public_types,full.full_public_types)&&equal(selected.full_expanded_types,full.full_expanded_types));
 check("selected six original receipts "+i,equal(selected.stage_receipts,accepted.stage_receipts)&&selected.stage_receipts.every(x=>x.status==="PASS"));
 check("selected original axioms "+i,equal(selected.observed_axioms,accepted.observed_axioms));
 check("not canonical replay credit "+i,selected.trace===null&&selected.canonical_replay_key===null);
}
const actualReceipt=JSON.parse(input.baselineReceipt.content);
checkPin("actual baseline carrier receipt",input.baselineReceipt.content,input.executedBindings.metadata_files["TRANSPORT_RECEIPT.json"]);
check("actual successful baseline carrier",input.executedBindings.carrier_commit==="331ec51375366889d8a8c583fc99c7cc6187af8c"&&input.executedBindings.archive_run===51944356763&&input.executedBindings.archive_job===160601873996);
check("pre-ref receipt remains honest",input.executedBindings.immutable_receipt_ref_update_status==="NOT_ATTEMPTED");
check("actual baseline acquisition one",equal(input.executedBindings.actual_original_acquisitions,{current:1,prior:0,total:1}));
check("original accepted290 verification reused",input.acceptance.checks_passed===290&&input.acceptance.checks_failed===0&&input.acceptance.accepted_module_count===2);
const failed=checks.filter(x=>!x.pass);
return {schema:contract.required_report_schema,status:failed.length?"BLOCKED":"PASS",reviewer:"Root95/Bowen",source_author:"R134",
 reviewed_commit:input.core,reviewed_source_snapshot:input.core,complete_packet:input.final,
 original:contract.original,controller:contract.input_roles[roles.controller],hook:contract.input_roles[roles.hook],workflow:contract.input_roles[roles.workflow],
 input_roles:contract.input_roles,checks_passed:checks.length-failed.length,checks_failed:failed.length,checks,blockers:failed.map(x=>x.name),
 baseline:{review:delta.baseline.independent_review,checks_reused:peer.checks_passed,executed_bundle:input.executedBindings.metadata_files["transport/CONTROL_BUNDLE.json"]},
 exact_edits:delta.delta_counts,native_proof_commands:0,original_artifact_requests:0,original_log_endpoint_requests:0,
 archival_program_invocations:0,self_test_invocations:0,activation_performed:false,actual_carrier:null,ready_restoration_descriptor:null,
 current_request_status:"UNFROZEN",mathematical_acceptance:null,
 qualification:"Genuine root source/control review only. Existing206 genuine and456 root baseline checks reused. No Python, archival copier, ZIP intake, compiler or original endpoint executed. Actual current carrier, intake and restoration remain pending."};
}

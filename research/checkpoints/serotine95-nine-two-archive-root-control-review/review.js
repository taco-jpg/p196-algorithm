function reviewNineTwoArchive(input,U,G,P) {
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
const roles={controller:"archive_original.py",hook:"expected_head_hook.py",workflow:"research-serotine95-nine-two-original-archive.yml.txt"};
for(const [role,name]of Object.entries(roles)){
 const old=input.baseline[role].content,current=F[name].content,changes=delta.text_deltas[role];
 checkPin("actual baseline "+role,old,delta.baseline[role]);
 check("patch count "+role,changes.length===({controller:18,hook:1,workflow:5})[role]);
 let forward=old;
 for(const d of changes){check(role+" original span "+d.label,forward.split(d.before).length-1===d.occurrences);forward=forward.split(d.before).join(d.after);}
 check(role+" complete forward",forward===current);
 let inverse=current;
 for(const d of [...changes].reverse()){check(role+" inverse span "+d.label,inverse.split(d.after).length-1===d.occurrences);inverse=inverse.split(d.after).join(d.before);}
 check(role+" complete inverse",inverse===old);
}
const peer=JSON.parse(input.baseline.genuinePeer.content);
checkPin("genuine baseline review",input.baseline.genuinePeer.content,delta.baseline.genuine_control_review);
check("genuine baseline pass",peer.status==="PASS"&&peer.checks_failed===0&&peer.reviewed_commit===delta.baseline.core);
const bundle=JSON.parse(input.baseline.executedBundle.content);
checkPin("actual executed controls bundle",input.baseline.executedBundle.content,delta.baseline.executed_controls.bundle);
for(const [role,name]of Object.entries(roles)){
 const oldPath=delta.baseline.prefix+"/"+(role==="workflow"?"research-serotine95-outer-one-original-archive.yml.txt":name),member=bundle.files[oldPath];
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
check("sole fixed artifact",request.original.run_id===51936027442&&request.original.job_id===160575642811&&request.original.artifact_id===17906972731&&request.original.artifact_bytes===7270485&&request.original.artifact_sha256==="dc60395a71b9528327296c64eefa6ec6b3085abefd38f8dd9753f5a6958f7d01");
check("original failure preserved",request.original.conclusion==="failure"&&original.whole_cohort_native_acceptance===false);
check("actual original partition",equal(original.partition,input.acceptance.partition));
check("actual first-only acceptance",equal(original.accepted_modules,input.acceptance.accepted)&&original.accepted_endpoint_count===1);
checkPin("saved original terminal",input.savedLog,original.saved_terminal);
checkPin("saved original acceptance",input.savedAcceptance,original.acceptance_report);
checkPin("actual original collector",input.collector.content,bound.collector);
check("saved185-file upload",/185 files/.test(input.savedLog));
const members=bound.groups.flatMap(x=>x.paths);
check("seven source-derived groups",bound.groups.length===7&&bound.groups.every(x=>x.paths.length===x.count)&&members.length===185&&new Set(members).size===185);
check("185 originals184 manifest pins",bound.expected_original_members===185&&bound.expected_original_manifest_pins===184);
check("actual directory unread",bound.actual_original_member_count===null&&bound.actual_original_manifest_pins===null);
check("199 carrier below300",bound.transport_extra_paths.length===14&&bound.expected_carrier_paths===199&&bound.github_compare_complete_file_list_limit===300);
check("four fixed chunks",equal(bound.chunks.map(x=>x.bytes),[2097152,2097152,2097152,979029])&&bound.chunks.reduce((s,x)=>s+x.bytes,0)===request.original.artifact_bytes);
check("unchanged resource caps",storage.caps.archive_bytes===67108864&&storage.caps.member_bytes===67108864&&storage.caps.total_expanded_bytes===268435456&&storage.caps.api_response_bytes===16777216&&storage.caps.copier_wall_seconds===1200&&storage.caps.workflow_minutes===30);
check("exact member/carrier bounds",storage.caps.zip_members===185&&storage.caps.carrier_files===199&&bound.max_members_proposed===185&&bound.max_carrier_files_proposed===199);
check("zero proof commands",request.proof_native_commands===0&&request.artifact_download_attempts===1);
check("one original acquisition only",equal(request.original_artifact_acquisitions,{prior:0,current:1,total:1}));
check("nonforce same-ref mode",request.publish_mode==="expected-head-nonforce-single-ref"&&request.branch==="research/serotine95-nine-two-archive-20261224");
check("current intake pending",route.readiness===false&&route.actual_report===null&&route.actual_descriptor===null&&route.intake_code===null&&route.intake_review===null);
check("no premature promotion",original.actual_carrier===null&&original.actual_restoration_descriptor===null&&original.actual_intake_report===null);
const final=J("FINAL_BINDING_DELTA.json");
check("only contract documentary frame",final.frames.length===1&&final.frames[0].path===input.prefix+"/CONTROL_REVIEW_CONTRACT.json");
for(const frame of final.frames){
 check("final frame actual bytes",frame.after===F["CONTROL_REVIEW_CONTRACT.json"].content);
 const obj=JSON.parse(frame.before);
 for(const d of frame.changes){let at=obj;for(const k of d.path.slice(0,-1))at=at[k];const last=d.path[d.path.length-1];check("null-to-core "+d.path.join("."),d.operation==="replace"&&d.before===null&&d.after===input.core&&at[last]===null);at[last]=d.after;}
 check("whole documentary structure",equal(obj,JSON.parse(frame.after)));
 checkPin("actual final contract",frame.after,frame.after_pin);
 check("core contract Git binding",input.coreDirectory.some(x=>x.name==="CONTROL_REVIEW_CONTRACT.json"&&x.sha===frame.before_pin.git_blob));
}
const failed=checks.filter(x=>!x.pass);
return {schema:contract.required_report_schema,status:failed.length?"BLOCKED":"PASS",reviewer:"Root95/Bowen",source_author:"R134",
 reviewed_commit:input.core,reviewed_source_snapshot:input.core,complete_packet:input.final,
 original:contract.original,controller:contract.input_roles[roles.controller],hook:contract.input_roles[roles.hook],workflow:contract.input_roles[roles.workflow],
 input_roles:contract.input_roles,checks_passed:checks.length-failed.length,checks_failed:failed.length,checks,blockers:failed.map(x=>x.name),
 baseline:{review:delta.baseline.genuine_control_review,checks_reused:peer.checks.length,executed_bundle:delta.baseline.executed_controls.bundle},
 exact_edits:delta.delta_counts,native_proof_commands:0,original_artifact_requests:0,original_log_endpoint_requests:0,
 archival_program_invocations:0,self_test_invocations:0,activation_performed:false,actual_carrier:null,ready_restoration_descriptor:null,
 current_request_status:"UNFROZEN",mathematical_acceptance:null,
 qualification:"Genuine root source/control review only. Existing168 baseline checks reused. No Python, archival copier, ZIP intake, compiler or original endpoint executed. Actual current carrier, intake and restoration remain pending."};
}


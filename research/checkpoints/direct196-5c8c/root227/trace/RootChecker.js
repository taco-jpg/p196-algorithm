function(I,H,author){
 const F=I.files,P=JSON.parse(F.Plan.body),D=JSON.parse(F.Delta.body),A=JSON.parse(F.Activation.body),C=JSON.parse(F.Contract.body),checks=[];
 const norm=x=>Array.isArray(x)?x.map(norm):x&&typeof x==="object"?Object.fromEntries(Object.keys(x).sort().map(k=>[k,norm(x[k])])):x;
 const eq=(a,b)=>JSON.stringify(norm(a))===JSON.stringify(norm(b)),t=(name,v)=>checks.push({name,pass:!!v});
 const exact=p=>p&&Number.isInteger(p.bytes)&&p.bytes>=0&&/^[a-f0-9]{40}$/.test(p.git_blob)&&/^[a-f0-9]{64}$/.test(p.sha256);
 for(const[k,v]of Object.entries(F))t("whole_selected_input:"+k,exact(v.pin)&&eq(H.pin(v.body),v.pin));
 t("author_observations_reproduced",author.passed===242&&author.failed===0);
 const parse=s=>{const l=s.split("\n"),d={};for(let i=0;i<l.length;i++){const m=l[i].match(/^def (\w+)\(/);if(m){let j=i+1;while(j<l.length&&!l[j].startsWith("def "))j++;d[m[1]]=l.slice(i,j).join("\n");}}return d;};
 const n=parse(F.Script.body),o=parse(F.DonorScript.body);
 const swaps=[["HOSTED45BBB6","HOSTEDE44680"],["FIXED_45BBB6","FIXED_E44680"],["hosted45bbb6","hostede44680"],["P196_BLOB45BBB_","P196_BLOBE44680_"],["BHighCarryShortBlock","EighthBoundaryTrace"],['"bytes":711704','"bytes":134320'],["09f1976fafd1f3c7ad1b03e920964363f3693efc","287870b3297eace3d50ba4da9cb176489281ba53"],['config["target"]=="45bbb6"','config["target"]=="e44680"'],["[1,2,1]","[6,12,6]"],['target["literal_declarations"]==1','target["literal_declarations"]==6']];
 t("same_complete_function_set",eq(Object.keys(n),Object.keys(o)));
 for(const[k,v]of Object.entries(o)){let b=v;for(const[x,y]of swaps)b=b.split(x).join(y);t("whole_function_exact_donor_or_fixed_identity_substitution:"+k,b===n[k]);}
 const oldP=JSON.parse(F.DonorPlan.body);
 for(const k of ["limits","write_policy","permissions","io_policy"])t("unchanged_operational_scope:"+k,eq(P[k],oldP[k]));
 t("operational_archive384",n.validate_members.includes('0<len(items)<=384')&&P.limits.archive_entries===384);
 t("original_run_receipt",P.original_artifact.run===53004154776&&P.original_artifact.job===164117544803&&P.original_artifact.head==="8ac6a240807667c2a4438c1789383d645fddfad9"&&P.original_artifact.artifact===18345089029&&P.original_artifact.archive_bytes===4543079&&P.original_artifact.archive_sha256==="26ba9e2ab874f329108124b8bf45c33ee288316982c97736afdc5bf1a8c590e0");
 t("exact_target",P.original.target_source===F.Source.pin.git_blob&&P.original.target_module==="P196.Direct196Overflow.EighthBoundaryTrace");
 t("four_exact_events",eq(P.stages.map(s=>s.expected_queries),[6,0,12,6]));
 t("fixed14_distinct_roles",P.selections.length===14&&new Set(P.selections.map(x=>x.role)).size===14);
 t("fixed12_distinct_auxiliaries",P.auxiliary_verification.length===12&&new Set(P.auxiliary_verification.map(x=>x.role)).size===12);
 t("only_unknown_aux_transcript",eq(P.auxiliary_verification.filter(x=>x.expected===null).map(x=>x.role),["copied_preflight_stderr"]));
 t("all_other_aux_pins_exact",P.auxiliary_verification.every(x=>x.expected===null||exact(x.expected)));
 t("only_report_recovered_object_sha",eq(P.selections.filter(x=>x.expected.sha256===null).map(x=>x.role),["accepted_object","work_object"])&&P.selections.filter(x=>x.expected.sha256===null).every(x=>x.expected.git_blob==="287870b3297eace3d50ba4da9cb176489281ba53"&&x.expected.bytes===134320));
 t("all_other_selected_pins_exact",P.selections.every(x=>x.expected.sha256===null||exact(x.expected)));
 t("artifact_all_links_before_writes",n.main.indexOf("verified_original(original_raw,plan)")<n.main.indexOf("PREWRITE_AUTHORIZED=True")&&n.main.indexOf("PREWRITE_AUTHORIZED=True")<n.main.indexOf("publish_one(index)"));
 t("aux_transcript_original8_before_return",n.choose_and_bind.includes('("copied_preflight_process","copied_preflight_stderr",8)')&&n.choose_and_bind.includes('transcript.rstrip().endswith("OK")'));
 t("no_post_for_aux_members",n.choose_and_bind.includes('selected={role:all_verified[role] for role,_suffix in SELECTORS}')&&n.main.includes('raw=selected[role]["raw"]'));
 t("no_native_execution_imports",!/(^import (subprocess|runpy|ctypes)|\beval\(|\bexec\(|os\.system|os\.exec)/m.test(F.Script.body));
 t("sole_fixed_post_endpoint",(F.Script.body.match(/method="POST"/g)||[]).length===1&&n.publish_one.includes('POST_URL=="https://api.github.com/repos/taco-jpg/p196-algorithm/git/blobs"'));
 t("whole_remote_bytes_after_every_post",n.publish_one.includes('remote_raw=read_blob(expected)')&&n.publish_one.includes('need(remote_raw==raw'));
 t("unknown_write_no_retry",n.publish_one.includes('"outcome_if_interrupted":"UNKNOWN_NO_RETRY"')&&P.write_policy.automatic_retry===false);
 t("new_workflow_first_run_only",F.Workflow.body.includes('GITHUB_RUN_NUMBER"]=="1"')&&F.Workflow.body.includes("p196-root972-hostede44680-evidence-publish1")&&!F.Workflow.body.includes("workflow_dispatch"));
 t("sole_activation_change",n.guard.includes('len(diff["files"])==1')&&n.guard.includes('diff["files"][0]["status"]=="added"'));
 t("peer_is_exact_required_binding",n.guard.includes('peer_pin=exact_pin(control["independent_peer"])')&&n.guard.includes('peer["script"]==source')&&n.guard.includes('peer["workflow"]==workflow_pin')&&n.guard.includes('peer["plan"]==PLAN_PIN')&&n.guard.includes('peer["write_policy"]==WRITE_POLICY'));
 t("selected_activation_three_pins",exact(A.script)&&exact(A.plan)&&exact(A.workflow)&&eq(A.script,F.Script.pin)&&eq(A.plan,F.Plan.pin)&&eq(A.workflow,F.Workflow.pin));
 t("stage_contract_three_exact_paths",C.stage_files.length===3&&C.stage_files.every(x=>exact(x.pin))&&eq(C.stage_files.map(x=>x.pin),[F.Script.pin,F.Plan.pin,F.Workflow.pin]));
 return {schema:"p196.trace-publisher-root-distinct-checks.v1",passed:checks.filter(c=>c.pass).length,failed:checks.filter(c=>!c.pass).length,checks,python_calls:0,artifact_calls:0,job_log_calls:0,native_calls:0,test_calls:0};
}
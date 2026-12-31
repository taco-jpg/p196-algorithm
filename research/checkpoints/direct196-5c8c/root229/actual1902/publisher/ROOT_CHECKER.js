function(I,H,author){
 const F=I.files,P=JSON.parse(F.Plan.body),D=JSON.parse(F.Delta.body),A=JSON.parse(F.Activation.body),C=JSON.parse(F.Contract.body),checks=[];
 const norm=x=>Array.isArray(x)?x.map(norm):x&&typeof x==="object"?Object.fromEntries(Object.keys(x).sort().map(k=>[k,norm(x[k])])):x;
 const eq=(a,b)=>JSON.stringify(norm(a))===JSON.stringify(norm(b)),t=(name,v)=>checks.push({name,pass:!!v});
 const exact=p=>p&&Number.isInteger(p.bytes)&&p.bytes>=0&&/^[a-f0-9]{40}$/.test(p.git_blob)&&/^[a-f0-9]{64}$/.test(p.sha256);
 for(const[k,v]of Object.entries(F))t("whole_selected_input:"+k,exact(v.pin)&&eq(H.pin(v.body),v.pin));
 t("author_observations_reproduced",author.passed===431&&author.failed===0);
 const parse=s=>{const l=s.split("\n"),d={};for(let i=0;i<l.length;i++){const m=l[i].match(/^def (\w+)\(/);if(m){let j=i+1;while(j<l.length&&!l[j].startsWith("def "))j++;d[m[1]]=l.slice(i,j).join("\n");}}return d;};
 const n=parse(F.Script.body),o=parse(F.DonorScript.body);
 const swaps=[["HOSTEDE44680","HOSTED1902D4"],["FIXED_E44680","FIXED_1902D4"],["hostede44680","hosted1902d4"],["P196_BLOBE44680_","P196_BLOB1902D4_"],["EighthBoundaryTrace","BActualFourEighteenFiveHighBlock"],["\"bytes\":134320","\"bytes\":266224"],["287870b3297eace3d50ba4da9cb176489281ba53","c468f1601a5d107b23d9df886eaeca23fce3e7c5"],["config[\"target\"]==\"e44680\"","config[\"target\"]==\"1902d4\""],["[6,12,6]","[2,4,2]"],["target[\"literal_declarations\"]==6","target[\"literal_declarations\"]==2"],["ready[\"provider_count\"]==4","ready[\"provider_count\"]==85"],["len(ready[\"restored_accepted_objects\"])==4","len(ready[\"restored_accepted_objects\"])==85"],["len(ready[\"context_files\"])==11","len(ready[\"context_files\"])==173"],["report[\"copied_provider_context\"][\"effective_provider_count\"]==4","report[\"copied_provider_context\"][\"effective_provider_count\"]==85"],["len(providers)==4","len(providers)==85"],["Original four copied provider identities differ","Original85 copied provider identities differ"],["0<len(items)<=384 and sum(x.file_size for x in items)<=33554432","0<len(items)<=1024 and sum(x.file_size for x in items)<=134217728"]];
 t("same_complete_function_set",eq(Object.keys(n),Object.keys(o)));
 for(const[k,v]of Object.entries(o)){let b=v;for(const[x,y]of swaps)b=b.split(x).join(y);t("whole_function_exact_donor_or_fixed_identity_substitution:"+k,b===n[k]);}
 const oldP=JSON.parse(F.DonorPlan.body);
 for(const k of ["write_policy","permissions","io_policy"])t("unchanged_operational_scope:"+k,eq(P[k],oldP[k]));
 const expectedLimits={...oldP.limits,archive_entries:1024,archive_total_raw_bytes:134217728}; t("only_declared_archive_bounds_changed",eq(P.limits,expectedLimits)); t("operational_archive1024_128MiB",n.validate_members.includes('0<len(items)<=1024 and sum(x.file_size for x in items)<=134217728'));
 t("original_run_receipt",P.original_artifact.run===53009048897&&P.original_artifact.job===164133966168&&P.original_artifact.head==="1b07b738772b860cf421addb1d8ca766aa9535e3"&&P.original_artifact.artifact===18348515696&&P.original_artifact.archive_bytes===7051431&&P.original_artifact.archive_sha256==="fa7b28eb3445da6c12b8698b89f9b0c52fd9b4fdaf4fa12103ad871ee59cb2b8");
 t("exact_target",P.original.target_source===F.Source.pin.git_blob&&P.original.target_module==="P196.Direct196Overflow.BActualFourEighteenFiveHighBlock");
 t("four_exact_events",eq(P.stages.map(s=>s.expected_queries),[2,0,4,2]));
 t("fixed14_distinct_roles",P.selections.length===14&&new Set(P.selections.map(x=>x.role)).size===14);
 t("fixed12_distinct_auxiliaries",P.auxiliary_verification.length===12&&new Set(P.auxiliary_verification.map(x=>x.role)).size===12);
 t("all12_auxiliary_pins_known",P.auxiliary_verification.every(x=>exact(x.expected)));
 t("all_other_aux_pins_exact",P.auxiliary_verification.every(x=>x.expected===null||exact(x.expected)));
 t("only_report_recovered_object_sha",eq(P.selections.filter(x=>x.expected.sha256===null).map(x=>x.role),["accepted_object","work_object"])&&P.selections.filter(x=>x.expected.sha256===null).every(x=>x.expected.git_blob==="c468f1601a5d107b23d9df886eaeca23fce3e7c5"&&x.expected.bytes===266224));
 t("all_other_selected_pins_exact",P.selections.every(x=>x.expected.sha256===null||exact(x.expected)));
 t("artifact_all_links_before_writes",n.main.indexOf("verified_original(original_raw,plan)")<n.main.indexOf("PREWRITE_AUTHORIZED=True")&&n.main.indexOf("PREWRITE_AUTHORIZED=True")<n.main.indexOf("publish_one(index)"));
 t("aux_transcript_original8_before_return",n.choose_and_bind.includes('("copied_preflight_process","copied_preflight_stderr",8)')&&n.choose_and_bind.includes('transcript.rstrip().endswith("OK")'));
 t("no_post_for_aux_members",n.choose_and_bind.includes('selected={role:all_verified[role] for role,_suffix in SELECTORS}')&&n.main.includes('raw=selected[role]["raw"]'));
 t("no_native_execution_imports",!/(^import (subprocess|runpy|ctypes)|\beval\(|\bexec\(|os\.system|os\.exec)/m.test(F.Script.body));
 t("sole_fixed_post_endpoint",(F.Script.body.match(/method="POST"/g)||[]).length===1&&n.publish_one.includes('POST_URL=="https://api.github.com/repos/taco-jpg/p196-algorithm/git/blobs"'));
 t("whole_remote_bytes_after_every_post",n.publish_one.includes('remote_raw=read_blob(expected)')&&n.publish_one.includes('need(remote_raw==raw'));
 t("unknown_write_no_retry",n.publish_one.includes('"outcome_if_interrupted":"UNKNOWN_NO_RETRY"')&&P.write_policy.automatic_retry===false);
 t("new_workflow_first_run_only",F.Workflow.body.includes('GITHUB_RUN_NUMBER"]=="1"')&&F.Workflow.body.includes("p196-root972-hosted1902d4-evidence-publish1")&&!F.Workflow.body.includes("workflow_dispatch"));
 t("sole_activation_change",n.guard.includes('len(diff["files"])==1')&&n.guard.includes('diff["files"][0]["status"]=="added"'));
 t("peer_is_exact_required_binding",n.guard.includes('peer_pin=exact_pin(control["independent_peer"])')&&n.guard.includes('peer["script"]==source')&&n.guard.includes('peer["workflow"]==workflow_pin')&&n.guard.includes('peer["plan"]==PLAN_PIN')&&n.guard.includes('peer["write_policy"]==WRITE_POLICY'));
 t("selected_activation_three_pins",exact(A.script)&&exact(A.plan)&&exact(A.workflow)&&eq(A.script,F.Script.pin)&&eq(A.plan,F.Plan.pin)&&eq(A.workflow,F.Workflow.pin));
 t("stage_contract_three_exact_paths",C.stage_files.length===3&&C.stage_files.every(x=>exact(x.pin))&&eq(C.stage_files.map(x=>x.pin),[F.Script.pin,F.Plan.pin,F.Workflow.pin]));

 const sp=JSON.parse(F.SourcePlan.body),config=JSON.parse(F.Config.body),sum=Object.values(sp.providers).reduce((a,r)=>a+r.object.bytes,0);
 t("actual85_source_provider_map",Object.keys(sp.providers).length===85&&Object.keys(config.provider_basis.providers).length===85);
 t("known_object_basis_43836792_exceeds32MiB",sum===43836792&&sum>33554432);
 t("exact_85pair173file_context",P.original_context.provider_count===85&&P.original_context.context_files===173&&P.original_context.runtime_records===1497);
 t("operational85context_checks",n.choose_and_bind.includes('ready["provider_count"]==85')&&n.choose_and_bind.includes('len(ready["context_files"])==173')&&n.choose_and_bind.includes('len(providers)==85'));
 t("original_actual_repair_prefix",P.selections.filter(x=>/preflight|observation|process/.test(x.role)).every(x=>x.unique_component_suffix.includes("p196-root972-hosted1902d4-repair1-53009048897")));
 t("selected_total32MiB_retained",P.limits.total_selected_original_bytes===33554432&&n.choose_and_bind.includes('sum(x["original"]["bytes"] for x in copies)<=33554432'));

 return {schema:"p196.actual1902-publisher-root-distinct-checks.v1",passed:checks.filter(c=>c.pass).length,failed:checks.filter(c=>!c.pass).length,checks,python_calls:0,artifact_calls:0,job_log_calls:0,native_calls:0,test_calls:0};
}
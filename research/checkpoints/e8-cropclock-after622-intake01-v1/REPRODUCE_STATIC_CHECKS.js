(function(){
const k="crop623_first_intake_controls_",G=eval(load("RootRecoveryGitUtilitiesSource")),H=eval(load("RootRecoveryUtilitiesSource"));
const checks=[],ck=(id,pass,details={})=>{const r={id,pass:!!pass,...details};checks.push(r);if(!pass){store(k+"static_checks_failed",checks);throw Error(id);}};
const op=load(k+"new_outer_plan"),rp=load(k+"new_result_plan"),np=load(k+"crop_native_plan"),tr=load(k+"crop_transport"),acc=load(k+"root_crop_acceptance"),peer=load(k+"crop_result_peer"),W=load(k+"new_wrapper_raw"),WF=load(k+"new_workflow_raw");
const canon=x=>JSON.stringify(H.canon(x)),module="P196.NeutralNineCap.EightBulkLeftBoundaryCropClock";
ck("parent103.fixed",load(k+"parent").commit==="d92cdb26b0920d47b6feb0029c69bb8e7ac5f9a8"&&load(k+"parent").tree==="b66009bded9da433f8c6153495cd65d9eaeedf0e");
ck("successful.baseline.commit",load(k+"executed_left_commit").sha==="83948534ae55e760773fc7cdcaad5ef13112280a"&&load(k+"executed_left_commit").tree.sha==="3760dbda6def3c137510c9dc65de37df42fbe7a8");
ck("current.proof.root",acc.status==="LEAN_VERIFIED_FIVE_CONDITIONAL_CROP_CLOCK_ENDPOINTS"&&acc.independent_result_peer.git_blob===load(k+"crop_result_peer_pin").git_blob&&acc.peer_check_count===898);
ck("current.proof.peer",peer.blockers.length===0&&peer.check_count===898&&peer.outcome.endpoint_count===5&&peer.subject.module===module);
ck("no.actual623.admission",acc.canonical623_admission===false&&peer.scope_limits.actual_new_input_admission===null);
ck("native.plan.target.order",canon(np.target_order)===canon([module]));
ck("native.plan.target.counts",np.target_counts.modules===1&&np.target_counts.printed_endpoints===5&&np.target_counts.new_endpoints===5&&np.target_counts.restoration_modules===0);
ck("current.root.target.statements",canon(acc.statements.map(x=>x.name))===canon(np.modules[module].endpoints));
ck("current.peer.target.statements",canon(peer.subject.endpoints)===canon(np.modules[module].endpoints));
ck("current.source.exact",acc.source.sha256===np.modules[module].sha256&&acc.source.bytes===np.modules[module].bytes&&acc.source.git_blob==="8debd2b8f83109305a069e59e754ce17d01eaf6a");
ck("current.object.exact",acc.object.sha256===tr.accepted_targets[module].object_sha256&&acc.object.git_blob==="04ebbdbd9b5d5edb87b262402d2f06806b974b72"&&acc.object.bytes===1773560);
ck("current.native.required.historical.helper",canon(np.required_result_intake)===canon({path:"research/ci/e8_prefix_certificate_recovery/intake_after_scalar_moving622_v1.py",sha256:"ebb3076341e7c565131e893d14e77f4d9577433e9edb264465c7ba8bb1afcbc2",bytes:73969}));
ck("current.input.original622",canon(np.native_input)===canon(op.accepted_parent));
ck("current.source.tuple",op.source.commit===peer.subject.source_freeze.commit&&op.source.tree===peer.subject.source_freeze.tree&&op.source.proof_plan_sha256===peer.subject.source_freeze.plan.sha256&&op.source.proof_plan_bytes===peer.subject.source_freeze.plan.bytes);
ck("current.result.transport.full",canon(rp.transport_artifact)===canon(tr));
ck("current.result.scalar.profile",tr.accepted_pair_count===623&&tr.baseline_pair_count===622&&tr.accepted_target_order.length===1&&tr.accepted_target_order[0]===module);
ck("current.wrapper.plan.self",op.runner.sha256===G.textPin(W).sha256&&op.runner.bytes===G.textPin(W).bytes&&op.result_intake.plan.sha256===G.textPin(load(k+"new_result_plan_raw")).sha256&&op.result_intake.plan.bytes===G.textPin(load(k+"new_result_plan_raw")).bytes);
ck("current.workflow.plan",WF.includes("PREFIX_PLAN_SHA256: '"+G.textPin(load(k+"new_outer_plan_raw")).sha256+"'"));
ck("current.result.status.guard",W.includes('need(plan["status"] == "'+rp.status+'"')&&!W.includes("ORIGINAL_LEFT_BOUNDARY_ACTUAL_NATIVE_RESULT_INPUT_PLAN"));
ck("current.result.controller",rp.intake_sha256===op.result_intake.controller_sha256&&rp.intake_sha256===G.textPin(load(k+"baseline_current_intake_raw")).sha256);
ck("historical.source.not.overwritten",W.includes('sha(regular(c["source_repo"], RESULT_INTAKE_PATH)) == RESULT_INTAKE')&&W.includes('str(regular(c["controls"], c["plan"]["result_intake"]["controller_path"]))'));
ck("metadata.current.cwd.original",W.includes('c["source_repo"], LIMITS["intake_wall_seconds"])'));
ck("direct.zip.original.binding",canon(op.artifacts.original_result.file)===canon(load(k+"original_result_file"))&&op.artifacts.original_result.archive.bytes===25833463&&op.artifacts.original_result.archive.sha256===tr.sha256);
for(const x of load(k+"crop_original_saved_bindings"))ck("saved.original."+x.path.split("/").at(-1),x.rooted_entry.sha===x.original_file.git_blob_sha&&x.rooted_entry.size===x.original_file.bytes,{git_blob:x.rooted_entry.sha,bytes:x.original_file.bytes,sha256:x.original_file.sha256});
ck("direct.zip.no.reconstruction",!WF.includes("id: original_result_parts")&&!WF.includes("original_member_parts/17935823875"));
ck("direct.zip.streaming.full.identity",W.includes('git_blob.hexdigest() == binding["git_blob"]')&&W.includes('whole.hexdigest() == binding["sha256"]')&&W.includes('"Original archive changed while reading"'));
ck("direct.zip.api.byte.exact",load(k+"wrapper_function_inventory").find(x=>x.name==="result_archive").byte_exact);
for(const [name,eds,oldKey,newKey] of [["wrapper",load(k+"wrapper_edits"),"baseline_wrapper_raw","new_wrapper_raw"],["workflow",load(k+"workflow_edits"),"baseline_workflow_raw","new_workflow_raw"]]){
 let s=load(k+oldKey);
 for(let i=0;i<eds.length;i++){const e=eds[i];ck(name+".forward.before."+i,G.textPin(s).sha256===e.before.sha256);for(const p of e.old_starts_utf16)ck(name+".forward.region."+i+"."+p,s.slice(p,p+e.old_text.length)===e.old_text);s=s.split(e.old_text).join(e.new_text);ck(name+".forward.after."+i,G.textPin(s).sha256===e.after.sha256);}
 ck(name+".whole.forward",s===load(k+newKey));
 for(let i=eds.length-1;i>=0;i--){const e=eds[i];ck(name+".reverse.before."+i,G.textPin(s).sha256===e.after.sha256);for(let j=e.new_starts_utf16.length-1;j>=0;j--){const p=e.new_starts_utf16[j];ck(name+".reverse.region."+i+"."+p,s.slice(p,p+e.new_text.length)===e.new_text);s=s.slice(0,p)+e.old_text+s.slice(p+e.new_text.length);}ck(name+".reverse.after."+i,G.textPin(s).sha256===e.before.sha256);}
 ck(name+".whole.reverse",s===load(k+oldKey));
}
const changed=new Set(["common","result_contract","exact_native_bundle","intake_plan","actual_intake","intake","pack"]);
for(const f of load(k+"wrapper_function_inventory"))ck("wrapper.function."+f.name,f.byte_exact===!changed.has(f.name),{byte_exact:f.byte_exact,scope:f.byte_exact?"UNCHANGED":"FIXED_IDENTITY_OR_LABEL_ONLY"});
for(const d of load(k+"needed_baseline_files"))ck("saved.ordinary.full."+d.path,canon(G.textPin(load(k+"baseline_text_"+d.git_blob)))===canon({git_blob:d.git_blob,sha256:d.sha256,bytes:d.bytes}));
const oldOp=JSON.parse(load(k+"baseline_outer_plan_raw")),oldRp=JSON.parse(load(k+"baseline_result_plan_raw"));
ck("caps.wrapper",canon(op.limits)===canon(oldOp.limits));
ck("caps.historical_proof",canon(rp.limits)===canon(oldRp.limits));
ck("caps.storage",canon(rp.storage)===canon(oldRp.storage));
for(const re of [/timeout-minutes: \d+/g,/timeout --signal=TERM --kill-after=30s \d+s/g]){
const a=[...load(k+"baseline_workflow_raw").matchAll(re)].map(x=>x[0]),b=[...WF.matchAll(re)].map(x=>x[0]);ck("workflow.resource.pattern."+String(re),b.every(x=>a.includes(x)),{baseline:a,current:b});}
const records=load(k+"original622_map"),dep=load(k+"crop_original100_descriptor"),names=Object.keys(dep.records).sort(),seen=new Set();
function visit(n){if(seen.has(n))return;ck("import.exists."+n,!!records[n]);seen.add(n);for(const i of records[n].imports||[])if(i.startsWith("P196."))visit(i);}
for(const n of np.modules[module].imports)visit(n);
ck("records.622.count",Object.keys(records).length===622&&!records[module]);
ck("closure.100.names",canon([...seen].sort())===canon(names)&&names.length===100);
for(const n of names)ck("complete.original100.record."+n,canon(dep.records[n])===canon(records[n]),{record_sha256:G.textPin(JSON.stringify(dep.records[n])).sha256});
ck("closure.zero.pending",np.modules[module].imports.every(n=>!!records[n]));
for(const m of load(k+"additional_saved_input_materializations")){const b=load(k+"baseline_sparse_resolution").find(x=>x.path===m.path);ck("saved.alias."+m.path,b?.found&&b.entry.sha===m.sha&&b.entry.size===m.bytes);}
ck("sparse.80",load(k+"sparse_paths").length===80&&new Set(load(k+"sparse_paths")).size===80);
ck("sparse.roles.19.50.11",load(k+"parent_sparse_resolution").filter(x=>x.found).length===19&&load(k+"additional_saved_input_materializations").length===50&&load(k+"parent_sparse_resolution").filter(x=>!x.found&&!x.path.startsWith("reports/research/EightScalarMovingCompatible622Intake/")).length===11);
store(k+"static_checks",checks);store(k+"static_check_count",checks.length);return {checks:checks.length,all_pass:checks.every(x=>x.pass)};
})
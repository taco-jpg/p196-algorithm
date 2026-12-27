/* Pure text/JSON/hash checks. No controller, Lean, codec or original verifier evaluation. */
function verifyNine61AdmittedGate(input,H) {
 const {files,rows}=input,checks=[],P=n=>JSON.parse(files[n]),same=(a,b)=>H.canon(a)===H.canon(b),fp=H.fingerprint;
 const ck=(name,value)=>checks.push({name,passed:value===true});
 const pins=P("gate_pins.json"),b=P("TWENTIETH60_ADMISSION_BINDING.json"),a=P("twentieth_admission/ROOT_NATIVE_ACCEPTANCE.json"),m=P("accepted_imports.json"),old=P("original60/accepted_imports.json"),req=P("CONTROL_REVIEW_REQUIREMENTS.json"),closure=P("EXACT_SOURCE_CLOSURE.json"),handoff=P("ACCEPTED61_HANDOFF.json"),claim=P("ACTUAL_NATIVE_CLAIM.json").task,source=P("SOURCE_CURRENT_BINDINGS.json");
 const code=JSON.parse(files["run_gate.py"].match(/^CODE = (\(.*\))$/m)[1].replace(/^\(/,"[").replace(/\)$/,"]"));
 const rowMap=Object.fromEntries(rows.map(r=>[r.path,r]));
 ck("current.unique_complete_rows",rows.length===Object.keys(rowMap).length&&same(Object.keys(rowMap).sort(),Object.keys(pins.files).concat(["gate_pins.json"]).sort()));
 ck("current.full_pin_map",Object.entries(pins.files).every(([p,h])=>rowMap[p]?.sha256===h)&&rowMap["gate_pins.json"]?.git_blob_sha1===fp(files["gate_pins.json"]).git_blob_sha1);
 ck("current.full_code_map",code.length===12&&same(code,req.code_files)&&same(pins.code_sha256,Object.fromEntries(code.map(p=>[p,pins.files[p]]))));
 for(const [p,text]of Object.entries(files).sort(([a],[b])=>a.localeCompare(b))){
  if(p==="AUTHOR_DATA_CHECKS.json")continue;
  const q=fp(text),r=rowMap[p];
  ck("whole.current_text:"+p,!!r&&q.bytes===r.bytes&&q.sha256===r.sha256&&q.git_blob_sha1===r.git_blob_sha1&&r.mode==="100644"&&(p==="gate_pins.json"||pins.files[p]===q.sha256));
 }
 ck("current.disabled_scope",pins.enabled===false&&same(pins.new_scope,{accepted_inputs:61,new_modules:1,new_endpoints:1,native_stages:3})&&same(pins.activation_blockers,["genuine_current_controls_pending","genuine_current_original_code_context_pending"]));
 ck("current.unchanged_limits",same(pins.limits,{memory_bytes:8589934592,cpu_seconds:1200,wall_seconds:1200,cpus:1,stack_bytes:67108864}));
 ck("current.actual_fence9",claim.taskId===pins.native_task&&claim.agentNumber===64&&claim.owner==="bowen"&&claim.fence===9&&pins.native_task_fence===9&&claim.status==="active"&&claim.resultEventId===null&&claim.updatedAt===1798399802714&&claim.expiresAt===1798400702714);
 ck("current.strict_controller_fence",files["run_gate.py"].includes("NATIVE_FENCE = 9")&&files["run_gate.py"].includes('claim.get("fence") == pins.get("native_task_fence") == NATIVE_FENCE'));
 ck("current.exact_controller",fp(files["run_gate.py"]).sha256==="1bbfeb9a2481a54b82f51e4e76b69cd8ca24824ec66a4dbc8eff0e47f7445d18");
 ck("current.exact_workflow",fp(files["WORKFLOW.yml"]).sha256==="bdcc5f3c1ce2c8edcb17ac03bc55fe98c8afce2e5d52320d177775982595afb5");
 const bd=P("NATIVE_UNIT_BOUNDARY.json"),unit=files["run_gate.py"].slice(files["run_gate.py"].indexOf(bd.start_marker),files["run_gate.py"].indexOf(bd.following_marker));
 ck("native.unit_exact3921",fp(unit).bytes===3921&&fp(unit).sha256===bd.sha256&&bd.sha256==="cf701320973affb53622df91766874e6afdcfec3c8a74501eb03154af646cfa4"&&files["original60/run_gate.py"].includes(unit));
 let inv=files["run_gate.py"];const cd=P("CONTROLLER_DELTA.json");for(const o of [...cd.operations].reverse()){ck("controller.inverse_unique:"+o.id,inv.split(o.after).length===2);inv=inv.replace(o.after,o.before);}
 ck("controller.whole_inverse",inv===files["history/BLOCKED_CONTROLLER.py.txt"]&&cd.operations.length===6);
 const pres=P("BASELINE60_PRESERVATION.json");
 ck("baseline.actual4128",pres.file_count===4128&&pres.rows.length===4128&&pres.prepared_candidate===b.actual_baseline.head&&pres.packet_tree==="6a7d361213ccb29d637f86d8e053b06cf5778cc8");
 ck("baseline.full_identity_reuse",pres.rows.every(r=>same(rowMap["original60/"+r.path],{...r,path:"original60/"+r.path}))&&rows.filter(r=>r.path.startsWith("original60/")).length===4128);
 ck("source.complete258_graft_reuse",source.grafts.reduce((n,g)=>n+g.rows.length,0)===258&&source.grafts.every(g=>g.rows.length===g.file_count&&g.rows.every(r=>same(rowMap[g.prefix+"/"+r.path],{...r,path:g.prefix+"/"+r.path}))));
 ck("admission.twenty_exact_grafts",b.grafts.length===20&&b.grafts.every(r=>["bytes","sha256","git_blob_sha1","mode"].every(k=>rowMap[r.path]?.[k]===r[k])));
 ck("admission.exact_immutable_receipt",fp(files["twentieth_admission/ROOT_NATIVE_ACCEPTANCE.json"]).sha256==="3843a949399c0413527a58d2fa47e399f553b0a9456cd5f46090625ce7276da4");
 ck("admission.literal_owner_status",a.schema===1&&a.native_acceptance===true&&a.admission_owner==="Root64 / bowen"&&a.status==="ROOT_ACCEPTED_EXACT_TWENTIETH_CARRY_NORMALIZATION_NATIVE_ORIGINAL");
 ck("admission.actual_scope61",same(a.scope,{accepted_inputs_before:60,newly_admitted_modules:1,newly_admitted_full_endpoints:1,admitted_source_context_after:61,native_stages:3})&&a.accepted_after.count===61);
 ck("admission.actual_run",same([a.actual.head,a.actual.run_id,a.actual.job_id,a.actual.attempt,a.actual.workflow_id],["3faf98d151e49c9c5202d24d05da47718cbcac39",52157704511,161283102178,1,470681040]));
 ck("admission.real_fences_separate",a.execution_authority.execution_fence===2&&a.execution_authority.post_execution_completion_fence===3&&claim.fence===9);
 ck("admission.original_history",same(a.original_processing_history,{current_original_log:1,current_artifact:0,current_compact_decoder:1,current_success_verifier:1,current_success_verifier_exceptions:0,prior_failed_attempts_closed:["52139994827","52145942551"],prior_originals_reopened:false}));
 const orig=P("twentieth_actual/INDEPENDENT_ORIGINAL_REVIEW.json"),run=P("twentieth_original/r64-fourteen-three-nine-seven-twentieth-native/evidence/run.json");
 ck("admission.genuine_actual_review",orig.status==="PASS_TWENTIETH60_SAVED_ORIGINAL_INDEPENDENT_REVIEW"&&same(orig.verification,a.independent_actual_original_checks)&&fp(files["twentieth_actual/INDEPENDENT_ORIGINAL_REVIEW.json"]).sha256===a.current_original_review.sha256);
 ck("admission.actual_stage_schema",run.stages.length===3&&run.stages.every((s,i)=>{const p={...a.stages[i]};delete p.log_binding;return same(s,p)&&s.returncode===0&&s.status==="passed"&&s.seconds>0&&s.seconds<=1200;}));
 ck("admission.unchanged60_snapshot",same(run.accepted_import_snapshot,a.accepted_previous.object_snapshot)&&run.accepted_import_count===60);
 ck("admission.current61_snapshot",same(Object.fromEntries(m.imports.map(r=>[r.module.replaceAll(".","/")+".olean",r.object.sha256])),a.accepted_after.object_snapshot));
 const component=P("ONE_ACCEPTED_COMPONENT.json"),loc=P("twentieth_admission/SOURCE_OBJECT_LOCATORS.json"),projection=P("twentieth_actual/ORIGINAL_COMPACT_DECODE_RECEIPT.json");
 for(const role of ["source","audit","object"]){const field=a[role==="object"?"new_object":role],member=field[role==="object"?"path":"original_custody_path"],r=projection.files.find(x=>x.path===member),v=loc[role];ck("provider.actual_saved_"+role,v.kind==="repository_file"&&v.commit===a.actual.original_custody.commit&&v.path===a.actual.original_custody.root+"/"+member&&v.mode==="100644"&&v.git_blob===v.git_blob_sha1&&["bytes","sha256","git_blob_sha1","crc32","original_zip_mode","original_zip_mode_raw","original_permission_mode"].every(k=>v[k]===r[k])&&r.original_zip_mode_raw===33188&&r.original_zip_mode===420&&r.original_permission_mode===420);}
 ck("manifest.exact_append61",m.imports.length===61&&same(m.imports,old.imports.concat([component.accepted_record]))&&same(m.providers,old.providers)&&same(m.records,old.records)&&same(m.accepted_roots,old.accepted_roots.concat([a.source.module])));
 ck("manifest.literal_whole_admission",same(component.accepted_record.original_acceptance.full_original_root_receipt,a));
 inv=files["accepted_imports.json"];for(const o of [...P("ACCEPTED61_MANIFEST_DELTA.json").operations].reverse()){ck("manifest.inverse_unique:"+o.id,inv.split(o.after).length===2);inv=inv.replace(o.after,o.before);}ck("manifest.whole60_inverse",inv===files["original60/accepted_imports.json"]);
 const g=Object.fromEntries(m.imports.map(r=>[r.module,r.imports])),tg=Object.fromEntries(pins.targets.map(t=>[t.module,t.source_imports])),full={...g,...tg};
 ck("graph.full62_99_5",same(closure.graph,full)&&same(closure.accepted_graph,g)&&same(closure.target_graph,tg)&&Object.keys(full).length===62&&Object.values(full).flat().filter(x=>!["Std","Init"].includes(x)).length===99&&Object.values(full).flat().filter(x=>["Std","Init"].includes(x)).length===5);
 const seen=new Set(),visit=n=>{if(["Std","Init"].includes(n)||seen.has(n))return;seen.add(n);for(const x of full[n]||[])visit(x);};visit(pins.targets[0].module);ck("graph.all_reachable",same([...seen].sort(),Object.keys(full).sort()));
 ck("handoff.actual_snapshot_scope",same(handoff.expected_snapshot,a.accepted_after.object_snapshot)&&same(handoff.new_scope,pins.new_scope)&&handoff.root_prefix_acceptance_commit===b.admission.commit&&handoff.new_consumers_accepted===false&&handoff.all_original_accepted_stages_restore_only===true);
 ck("handoff.literal_manifest_pins",handoff.original60_manifest_sha256===fp(files["original60/accepted_imports.json"]).sha256&&handoff.accepted61_manifest_sha256===fp(files["accepted_imports.json"]).sha256);
 const sr=P("twentieth_nine_review/INDEPENDENT_SOURCE_REVIEW.json"),root=P("twentieth_nine_root_authentication/ROOT_SOURCE_AUTHENTICATION.json"),ep=P("ENDPOINTS.json");
 ck("source.literal_unchanged",pins.targets[0].source_sha256==="a4989ec3d475ef8902d1ac25b1949cabd11fa62eb9ad43f5a40f8a369da753be"&&pins.targets[0].source_bytes===68843&&pins.targets[0].audit_bytes===14467&&pins.targets[0].audit_sha256==="e570be2242d9c7839a6183407f655f6bfb8d172f3f1f5ccddd1b792cc6c73d97");
 ck("source.full_type17_14_five",sr.original_binders===17&&sr.original_premises===14&&sr.original_conclusion_implications===5&&sr.additional_public_premises===0&&same(sr.new_public_premises,[])&&sr.complete_source_type===root.complete_source_type&&sr.complete_literal_audit_type===root.complete_literal_audit_type&&sr.public_telescope===root.public_telescope);
 ck("source.pending_exact",sr.status==="PASS_UNCOMPILED"&&sr.new_object===null&&root.native_acceptance===false&&root.source_only_uncompiled===true&&source.native_acceptance===null);
 const vd=P("original_data/VERIFIER_TRANSFER_DELTA.json");inv=files["original_data/VERIFY_TWENTIETH_NINE61_ORIGINAL.js"];for(const o of [...vd.operations].reverse()){ck("verifier.inverse_unique:"+o.id,inv.split(o.after).length===2);inv=inv.replace(o.after,o.before);}ck("verifier.whole21751_inverse",inv===files["original_data/PRIOR_VERIFY_TWENTIETH60_ORIGINAL.js"]&&fp(inv).sha256==="0ad11b6bf4459c50c8478d4b62f863a8936da8e606799fc788ffbfbefdb2295e");
 const api=P("ORIGINAL_INPUT_API_CONTRACT.json");ck("verifier.current21780",api.verifier.bytes===21780&&api.verifier.sha256===fp(files[api.verifier.file]).sha256&&api.verifier.entrypoint==="verifyTwentiethNine61Original"&&api.verifier.current_genuine_review===null);
 ck("codec.all_three_exports",same(api.codec.required_exports,["decodeCompactProjection","compactBase64Decode","compactUTF8"])&&api.codec.sha256==="f74f2707edb900509cddf9267bc4f1741b75ba15a5098ee703b839a38d994bcf");
 ck("original.required_provenance",api.required_actual_provenance.original_log_binding.acquisition_owner==="root"&&api.required_actual_provenance.original_log_binding.original_acquisitions===1&&typeof api.required_actual_provenance.control_review_binding.review_commit==="string");
 ck("original.null_actual_zero_counts",Object.values(api.actual).every(x=>x===null)&&Object.values(api.current_original_counts).every(x=>x===0));
 const cfg=P("CONFIG_DELTA.json");let h=JSON.parse(JSON.stringify(pins));delete h.files;delete h.code_sha256;for(const o of [...cfg.operations].reverse()){ck("config.inverse_current:"+o.key,same(h[o.key],o.after));h[o.key]=o.before;}const oh=P("history/BLOCKED_GATE_PINS.json");delete oh.files;delete oh.code_sha256;ck("config.whole_header_inverse",same(h,oh));
 ck("approval.pending_exact",P("INDEPENDENT_CONTROL_REVIEW.json").activation===false&&P("INDEPENDENT_CONTROL_REVIEW.json").native_acceptance===false&&req.required_status==="PASS_FOURTEEN_THREE_NINE_SEVEN_TWENTIETH_NINE61_SOURCE_CONTROL_REVIEW_INACTIVE");
 ck("no_hidden_execution",same(P("ORIGINAL_INPUT_API_CONTRACT.json").author_executions,{verifier:0,codec:0,controller:0,native:0,original_requests:0}));
 const failed=checks.filter(x=>!x.passed);return {schema:1,status:failed.length?"FAIL_CURRENT_NINE61_ADMITTED_GATE_DATA":"PASS_CURRENT_NINE61_ADMITTED_GATE_DATA",check_count:checks.length,failed,checks,scope:pins.new_scope,execution:{pure_Cloud_DATA_only:true,controller:0,verifier:0,codec:0,Lean:0,original_requests:0},qualification:"Current reconstructed maps only. Historical 172 completed but unpublished checks are not reconstructed or counted; inherited full original control/proof suites were not rerun."};
}

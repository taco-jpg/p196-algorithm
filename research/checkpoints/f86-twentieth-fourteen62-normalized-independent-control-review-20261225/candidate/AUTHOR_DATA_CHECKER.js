/* Pure DATA only: source text, JSON, identity maps, and exact inverses. */
function verifyFourteen62NormalizedGate(input,H) {
 const {files,rows}=input,checks=[],P=p=>JSON.parse(files[p]),same=(a,b)=>H.canon(a)===H.canon(b),fp=H.fingerprint;
 const ck=(name,value)=>checks.push({name,passed:value===true});
 const pins=P("gate_pins.json"),req=P("CONTROL_REVIEW_REQUIREMENTS.json"),base=P("BASELINE62_PRESERVATION.json"),target=P("TARGETS.json").targets[0],endpoint=P("ENDPOINTS.json").endpoints[0],binding=P("SOURCE_CURRENT_BINDINGS.json"),repair=P("CURRENT_REPAIR_BINDINGS.json"),claim=P("ACTUAL_NATIVE_CLAIM.json").task;
 const rowMap=Object.fromEntries(rows.map(r=>[r.path,r]));
 const code=JSON.parse(files["run_gate.py"].match(/^CODE = (\(.*\))$/m)[1].replace(/^\(/,"[").replace(/\)$/,"]"));
 ck("map.unique_all_current_rows",rows.length===Object.keys(rowMap).length&&same(Object.keys(rowMap).sort(),Object.keys(pins.files).concat(["gate_pins.json"]).sort()));
 ck("map.complete_current_pins",Object.entries(pins.files).every(([p,h])=>rowMap[p]?.sha256===h)&&rowMap["gate_pins.json"].git_blob_sha1===fp(files["gate_pins.json"]).git_blob_sha1);
 ck("map.exact13_code_paths",code.length===13&&same(code,req.code_files)&&same(pins.code_sha256,Object.fromEntries(code.map(p=>[p,pins.files[p]]))));
 for(const [p,t]of Object.entries(files).sort(([a],[b])=>a.localeCompare(b))){
  if(p==="AUTHOR_DATA_CHECKS.json")continue;
  const h=fp(t),r=rowMap[p];ck("whole.current:"+p,!!r&&h.bytes===r.bytes&&h.sha256===r.sha256&&h.git_blob_sha1===r.git_blob_sha1&&r.mode==="100644"&&(p==="gate_pins.json"||pins.files[p]===h.sha256));
 }
 ck("scope.disabled62_1_1_3",pins.enabled===false&&same(pins.new_scope,{accepted_inputs:62,new_modules:1,new_endpoints:1,native_stages:3})&&same(pins.activation_blockers,["genuine_current_controls_pending","genuine_current_original_code_context_pending"]));
 ck("scope.resources_unchanged",same(pins.limits,{memory_bytes:8589934592,cpu_seconds:1200,wall_seconds:1200,cpus:1,stack_bytes:67108864}));
 ck("authority.actual_claim_exact",same(claim,P("authority/CURRENT_CLAIMS_82.json")[claim.taskId])&&claim.taskId==="p196-r64-fourteen62-incoming21-normalization-native-62-1-1"&&claim.agentNumber===64&&claim.owner==="bowen"&&claim.fence===1&&claim.status==="active"&&claim.resultEventId===null&&claim.updatedAt===1798409808336&&claim.expiresAt===1798410708336);
 ck("authority.strict_fence_binding",pins.native_task===claim.taskId&&pins.native_task_fence===1&&files["run_gate.py"].includes("NATIVE_FENCE = 1")&&files["run_gate.py"].includes('claim["fence"] == NATIVE_FENCE')&&files["run_gate.py"].includes('pins["native_task_fence"] == NATIVE_FENCE'));
 ck("authority.distinct_route",pins.proposed_branch==="research/f86-fourteen-three-nine-seven-twentieth-fourteen-normalized-native-20261225"&&pins.proposed_workflow===".github/workflows/research-f86-fourteen-three-nine-seven-twentieth-fourteen-normalized-native-20261225.yml"&&files["WORKFLOW.yml"].includes(pins.proposed_branch)&&files["WORKFLOW.yml"].includes(pins.proposed_workflow));
 const original=P("history/failed_active62/gate_pins.json"),origRows=Object.fromEntries(base.rows.map(r=>[r.path,r]));
 ck("baseline.actual4895_packet",base.rows.length===4895&&H.buildGitTree(base.rows,H).sha==="50995077b2feb556ee556191f56548aaed513a3b"&&base.actual_commit==="0cf887e6ef9eef95f750666000d68c5196aa7e09");
 ck("baseline.all_old_identity_coverage",base.rows.every(r=>{const p=base.overwritten_paths.includes(r.path)?"history/failed_active62/"+r.path:r.path;const a=rowMap[p];return a&&a.bytes===r.bytes&&a.mode===r.mode&&a.sha256===r.sha256&&a.git_blob_sha1===r.git_blob_sha1;}));
 ck("baseline.no_unlisted_old_change",base.rows.every(r=>base.overwritten_paths.includes(r.path)||same(rowMap[r.path],r)));
 ck("baseline.accepted62_runtime_exact",["accepted_imports.json","runtime_manifest.json","EXACT_SOURCE_CLOSURE.json","ACCEPTED62_HANDOFF.json","runtime_helpers.py","restore_imports.py","consumer_runtime_hydrate.py"].every(p=>pins.files[p]===original.files[p]));

 const inv=(text,ops,prefix)=>{let t=text;for(const [i,o]of [...ops].reverse().entries()){ck(prefix+".inverse_count:"+i,t.split(o.after).length-1===(o.count||1));t=t.split(o.after).join(o.before);}return t;};
 const cd=P("CONTROLLER_DELTA.json"),wd=P("WORKFLOW_DELTA.json");
 ck("controller.exact_whole_inverse",inv(files["run_gate.py"],cd.operations,"controller")===files[cd.baseline_file]);
 ck("workflow.exact_whole_inverse",inv(files["WORKFLOW.yml"],wd.operations,"workflow")===files[wd.baseline_file]);
 ck("controller.current_identity",same(fp(files["run_gate.py"]),cd.after)&&same(fp(files[cd.baseline_file]),cd.before));
 ck("workflow.current_identity",same(fp(files["WORKFLOW.yml"]),wd.after)&&same(fp(files[wd.baseline_file]),wd.before));
 ck("workflow.current13_CODE_scope",files["WORKFLOW.yml"].includes("for name in ("+code.map(x=>JSON.stringify(x)).join(", ")+"):"));
 const nb=P("NATIVE_UNIT_BOUNDARY.json"),unit=files["run_gate.py"].slice(files["run_gate.py"].indexOf(nb.start),files["run_gate.py"].indexOf(nb.end));
 ck("native.exact3921_unit",fp(unit).bytes===3921&&fp(unit).sha256==="cf701320973affb53622df91766874e6afdcfec3c8a74501eb03154af646cfa4"&&files[cd.baseline_file].includes(unit));
 const rp=P("incoming21_source/EXACT_REPAIR.json"),source=files[target.source_file],audit=files[target.audit_file],failedSource=files["incoming21_source/prior/FailedSource.lean.txt"];
 ck("source.exact_current90214",fp(source).bytes===90214&&fp(source).sha256==="5f6fe94d92943979b9772c4003dfdb6c5ba1dafd9ee3fc480e758c94163e520e"&&same(fp(source),rp.corrected_source));
 ck("source.unique101_forward_inverse",source.split(rp.after).length===2&&failedSource.split(rp.before).length===2&&failedSource.replace(rp.before,rp.after)===source&&source.replace(rp.after,rp.before)===failedSource&&fp(source).bytes-fp(failedSource).bytes===101);
 ck("audit.unchanged14746",fp(audit).bytes===14746&&fp(audit).sha256==="ecd9f3349d5661dceb706f54d10d345886a76a509bcc9759127288d17edfdfe8"&&same(fp(audit),rp.audit_unchanged));
 const st=source.split("theorem "+target.endpoints[0].split(".").pop())[1].split(" := by")[0],at=audit.split("\nexample")[1].split(" :=")[0],oldEndpoints=P("history/failed_active62/ENDPOINTS.json").endpoints[0],sb=P("incoming21_source/FULL_SOURCE_BOUNDARY.json");
 ck("source.exact_entire_public_type",st===oldEndpoints.literal_type&&st===endpoint.literal_type&&st==="\n    "+sb.public_type);
 ck("audit.exact_full_literal_type",at===oldEndpoints.audit_literal_type&&at===endpoint.audit_literal_type&&at==="\n    "+sb.full_literal_audit_type);
 ck("source.full17_14_five_boundary",endpoint.explicit_arguments===17&&endpoint.proof_premises===14&&endpoint.conclusion_implications===5&&endpoint.additional_public_premises===0&&same(endpoint.new_public_premises,[])&&sb.new_public_premises===0);
 ck("source.same_imports_endpoint",same(target.source_imports,original.targets[0].source_imports)&&same(target.audit_imports,original.targets[0].audit_imports)&&same(target.endpoints,original.targets[0].endpoints));
 const auth=pins.source_authorities[target.module],sr=P(auth.file),ib=P(auth.bindings_file),sm=P("CURRENT_SOURCE_REVIEW_SCHEMA.json");
 ck("source.genuine_whole_review_binding",fp(files[auth.file]).sha256===auth.sha256&&fp(files[auth.file]).git_blob_sha1===auth.git_blob_sha1&&fp(files[auth.file]).bytes===auth.bytes&&fp(files[auth.bindings_file]).sha256===auth.bindings_sha256);
 ck("source.actual_genuine_schema",sr.schema===1&&sr.status==="PASS_UNCOMPILED"&&sr.candidate.commit===auth.candidate_commit&&same(ib.candidate,auth.bindings_candidate)&&same(Object.fromEntries(Object.keys(auth.bindings_candidate).map(k=>[k,sr.candidate[k]])),auth.bindings_candidate));
 ck("source.genuine_exact_full_types",sr.complete_source_type===st&&sr.full_type===st&&sr.complete_literal_audit_type===at&&sr.full_literal_type===at&&sr.public_telescope===endpoint.public_telescope);
 ck("source.actual_review_field_model",Object.entries(sm.exact_fields).every(([path,v])=>{const found=path.split(".").reduce((a,k)=>a?.[k],sr);return same(found,v);}));
 ck("source.current_authority_grafts",same(binding.source_authorities,pins.source_authorities)&&binding.native_acceptance===null&&binding.grafts.length===2&&binding.grafts.every(g=>g.rows.length===g.file_count&&g.rows.every(r=>{const a=rowMap[g.prefix+"/"+r.path];return a&&r.bytes===a.bytes&&r.sha256===a.sha256&&r.git_blob_sha1===a.git_blob_sha1&&r.mode===a.mode;})));
 ck("source.target_authority_exact",auth.source_file===target.source_file&&auth.audit_file===target.audit_file&&target.source_sha256===fp(source).sha256&&target.audit_sha256===fp(audit).sha256&&same(pins.targets,[target]));

 const closure=P("EXACT_SOURCE_CLOSURE.json");
 ck("graph.same63_100_5",closure.accepted_inputs===62&&closure.new_modules===1&&closure.endpoints===1&&closure.native_stages===3&&closure.total_nodes===63&&closure.project_edges===100&&closure.standard_edges===5&&same(sb.graph,{accepted_inputs:62,new_modules:1,endpoints:1,native_stages:3,total_nodes:63,project_edges:100,standard_edges:5}));
 const failed=P("incoming21_source/failure/FAILED_NATIVE_EVIDENCE.json"),ledger=P("incoming21_source/failure/CLOSED_ORIGINAL_INVOCATION_LEDGER.json"),closed=P("history/failed_active62/CLOSED_TASK_SNAPSHOT.json");
 ck("history.exact_failed_attempt",failed.actual.head==="0cf887e6ef9eef95f750666000d68c5196aa7e09"&&failed.actual.run_id===52177365033&&failed.actual.job_id===161346480951&&failed.actual.attempt===1&&failed.stage.returncode===1&&failed.source_line===1508&&failed.private_declaration==="incoming_twentyone_bounds");
 ck("history.no_old_object_or_acceptance",failed.new_object===false&&failed.replay===false&&failed.imported_audit===false&&failed.accepted_count_unchanged===62&&failed.stage.postcheck.accepted_import_count===62&&same(failed.stage.postcheck.new_object_hashes,{}));
 ck("history.closed_original_counts_exact",same(ledger.counts,{original_log:1,artifact:0,compact_decoder:1,original_verifier:1})&&ledger.actual_conclusion==="failure"&&ledger.native_admission===false);
 ck("history.actual_task_closed_separately",same(closed.task,P("authority/CURRENT_CLAIMS_82.json")["p196-r64-fourteen-three-nine-seven-twentieth-fourteen-native-62-1-1"])&&closed.task.status==="failed"&&closed.task.resultEventId===11161&&closed.task.fence===1&&same(closed.closed_originals,ledger));
 const isolated=P("incoming21_source/isolated/LEAN_VERIFICATION.json");
 ck("scope.isolated_receipt_not_full_credit",isolated.full_endpoint_compiled===false&&isolated.accepted_count===62&&isolated.stages.length===3&&isolated.stages.every(x=>x.returncode===0)&&same(isolated.axioms,["propext","Quot.sound"])&&sb.full_endpoint_compiled===false&&repair.current_full_endpoint_acceptance===null);
 const proj=P("CURRENT_PROJECTION_CONTRACT.json"),api=P("ORIGINAL_INPUT_API_CONTRACT.json");
 ck("projection.exact_repaired_source_and_old_audit",same(proj.source,{bytes:target.source_bytes,sha256:target.source_sha256})&&same(proj.audit,{bytes:target.audit_bytes,sha256:target.audit_sha256})&&files["WORKFLOW.yml"].includes("{'bytes': 90214, 'sha256': '"+target.source_sha256+"'}")&&files["WORKFLOW.yml"].includes("{'bytes': 14746, 'sha256': '"+target.audit_sha256+"'}"));
 ck("projection.unchanged_nine_paths_schemas_bounds",proj.expected_paths.length===9&&same(proj.expected_paths,P("history/failed_active62/CURRENT_PROJECTION_CONTRACT.json").expected_paths)&&proj.raw_bytes_limit===P("history/failed_active62/CURRENT_PROJECTION_CONTRACT.json").raw_bytes_limit&&proj.compressed_bytes_limit===P("history/failed_active62/CURRENT_PROJECTION_CONTRACT.json").compressed_bytes_limit);
 ck("verifier.unchanged21804",fp(files[api.verifier.file]).bytes===21804&&fp(files[api.verifier.file]).sha256==="4397baaa78e5716d47251f3254bc94aad553aedc4b72fa85b04e8a1f92fed866"&&api.verifier.current_code_changes===0&&api.verifier.unchanged_exact_verifier_review==="b49248e8813a8b87430537232d696b95f8c2bd88");
 ck("codec.unchanged14038_all_three_exports",fp(files[api.codec.file]).bytes===14038&&fp(files[api.codec.file]).sha256==="f74f2707edb900509cddf9267bc4f1741b75ba15a5098ee703b839a38d994bcf"&&same(api.codec.required_exports,["decodeCompactProjection","compactBase64Decode","compactUTF8"]));
 ck("original.current_provenance_and_zero_counts",same(api.current_original_counts,{LOG:0,ART:0,decoder:0,verifier:0})&&Object.values(api.actual).every(x=>x===null)&&api.required_actual_provenance.original_log_binding.acquisition_owner==="root"&&api.required_actual_provenance.original_log_binding.original_acquisitions===1&&api.required_input_fields.includes("control_review_commit"));
 const cfg=P("CONFIG_DELTA.json"),header=JSON.parse(JSON.stringify(pins));delete header.files;delete header.code_sha256;
 for(const o of [...cfg.operations].reverse()){ck("config.inverse_current:"+o.key,same(header[o.key],o.after));header[o.key]=o.before;}
 const oldHeader=JSON.parse(JSON.stringify(original));delete oldHeader.files;delete oldHeader.code_sha256;ck("config.whole_actual_header_inverse",same(header,oldHeader));
 const bb=P("BODY_BINDINGS.json"),manifest=P("SOURCE_MANIFEST.json");
 ck("maps.complete_body_bindings",same(bb.rows.map(r=>r.path).sort(),rows.map(r=>r.path).filter(p=>!bb.excluded.includes(p)).sort())&&bb.rows.every(r=>same(rowMap[r.path],r)));
 ck("maps.exact_manifest_counts",manifest.file_count===rows.length&&manifest.pin_count===rows.length-1&&manifest.immutable_approval_count===rows.length-2&&manifest.code_count===13);
 ck("approval.genuine_current_pending",P("INDEPENDENT_CONTROL_REVIEW.json").activation===false&&P("INDEPENDENT_CONTROL_REVIEW.json").native_acceptance===false&&req.required_status==="PASS_FOURTEEN_THREE_NINE_SEVEN_TWENTIETH_FOURTEEN62_NORMALIZED_SOURCE_CONTROL_REVIEW_INACTIVE");
 ck("execution.no_author_native_or_original",same(api.author_executions,{verifier:0,codec:0,controller:0,native:0,original_requests:0}));
 const failedChecks=checks.filter(x=>!x.passed);
 return {schema:1,status:failedChecks.length?"FAIL_CURRENT_FOURTEEN62_NORMALIZED_GATE_DATA":"PASS_CURRENT_FOURTEEN62_NORMALIZED_GATE_DATA",check_count:checks.length,failed:failedChecks,checks,scope:pins.new_scope,execution:{pure_Cloud_DATA_only:true,controller:0,verifier:0,codec:0,Lean:0,original_requests:0},qualification:"Bounded normalized retry transfer only. Historical full proof, control, original and scalar suites were not rerun. All62 accepted object identities remain unchanged; isolated private evidence is not full endpoint acceptance."};
}

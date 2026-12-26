function verifyRepairedFiveGate(files,H) {
 const checks=[],C=(name,ok)=>checks.push({name,passed:!!ok}),J=p=>JSON.parse(files[p]),eq=(a,b)=>H.canon(a)===H.canon(b),pin=s=>H.pins(s);
 const M=J("AUTHOR_BASELINE_BINDINGS.json"),pins=J("gate_pins.json"),req=J("CONTROL_REVIEW_REQUIREMENTS.json"),base=Object.fromEntries(M.baseRows.map(r=>[r.path,r])),prior="prior/failed_seven_first/";
 const manifest=J("SOURCE_MANIFEST.json"),maps=["SOURCE_MANIFEST.json","BODY_BINDINGS.json","gate_pins.json"];
 const rows=manifest.rows.concat(maps.map(path=>({path,mode:"100644",...pin(files[path])}))).sort((a,b)=>a.path.localeCompare(b.path)),current=Object.fromEntries(rows.map(r=>[r.path,r]));
 const source=Object.fromEntries(M.repairRows.map(r=>["repair_source/"+r.path,r])),failure=Object.fromEntries(M.failureRows.map(r=>["original_failure/"+r.path,r]));
 C("manifest_unique",new Set(rows.map(r=>r.path)).size===rows.length);
 C("maps_complete_agree",eq(J("BODY_BINDINGS.json"),manifest)&&eq(manifest.excluded,maps));
 C("all_pins_paths",eq(Object.keys(pins.files).sort(),rows.map(r=>r.path).filter(p=>p!=="gate_pins.json").sort()));
 for(const r of rows){
  C("row_shape/"+r.path,r.mode==="100644"&&Number.isInteger(r.bytes)&&r.bytes>=0&&/^[0-9a-f]{64}$/.test(r.sha256)&&/^[0-9a-f]{40}$/.test(r.git_blob_sha1));
  if(r.path!=="gate_pins.json")C("operative_pin/"+r.path,pins.files[r.path]===r.sha256);
  if(files[r.path]!==undefined){const p=pin(files[r.path]);C("complete_text/"+r.path,p.bytes===r.bytes&&p.sha256===r.sha256&&p.git_blob_sha1===r.git_blob_sha1);}
  else{const origin=base[r.path]|| (r.path.startsWith(prior)?base[r.path.slice(prior.length)]:null)||source[r.path]||failure[r.path];C("authenticated_existing_body/"+r.path,!!origin&&["mode","bytes","sha256","git_blob_sha1"].every(k=>origin[k]===r[k]));}
 }
 const preserve=J("BASELINE47_PRESERVATION.json");
 C("preserve2288",preserve.rows.length===2288&&M.baseRows.length===2288);
 for(const old of M.baseRows){const r=preserve.rows.find(x=>x.path===old.path),now=r&&current[r.preserved_path];C("baseline_preserved/"+old.path,!!r&&!!now&&["bytes","sha256","git_blob_sha1","mode"].every(k=>r[k]===old[k]&&now[k]===old[k]));}
 C("baseline_packet",H.treeFromFiles(M.baseRows).sha===M.config.baseline_packet);
 C("repair135",M.repairRows.length===135&&H.treeFromFiles(M.repairRows).sha===J("CURRENT_REPAIR_BINDING.json").packet_tree);
 C("failure25",M.failureRows.length===25&&H.treeFromFiles(M.failureRows).sha===J("ORIGINAL_FAILURE_BINDING.json").packet_tree);
 const code=files["run_gate.py"],workflow=files["WORKFLOW.yml"],oldCode=files[prior+"run_gate.py"],oldWorkflow=files[prior+"WORKFLOW.yml"];
 for(const [file,before,after,count]of[["CONTROLLER_DELTA.json",oldCode,code,8],["WORKFLOW_DELTA.json",oldWorkflow,workflow,6]]){
  const d=J(file);C(file+"/group_count",d.groups.length===count);
  C(file+"/whole_pins",eq(pin(before),d.before)&&eq(pin(after),d.after));
  let forward=before,inverse=after;
  for(const g of d.groups){C(file+"/"+g.name+"/old_occurrences",forward.split(g.old).length-1===g.occurrences);forward=forward.split(g.old).join(g.new);}
  for(const g of d.groups.slice().reverse()){C(file+"/"+g.name+"/new_occurrences",inverse.split(g.new).length-1===g.occurrences);inverse=inverse.split(g.new).join(g.old);}
  C(file+"/whole_forward",forward===after);C(file+"/whole_inverse",inverse===before);
 }
 const oldPins=J(prior+"gate_pins.json"),delta=J("CONFIG_DELTA.json"),oldNon=Object.fromEntries(Object.entries(oldPins).filter(([k])=>k!=="files")),newNon=Object.fromEntries(Object.entries(pins).filter(([k])=>k!=="files"));let fwd=JSON.parse(JSON.stringify(oldNon)),inv=JSON.parse(JSON.stringify(newNon));
 C("config11",delta.groups.length===11);
 for(const g of delta.groups){C("config/"+g.key+"/before",eq(fwd[g.key],g.old));fwd[g.key]=g.new;}
 for(const g of delta.groups.slice().reverse()){C("config/"+g.key+"/after",eq(inv[g.key],g.new));inv[g.key]=g.old;}
 C("config_whole_forward",eq(fwd,newNon));C("config_whole_inverse",eq(inv,oldNon));
 C("disabled",pins.enabled===false&&pins.activation_blockers.length===2&&J("INDEPENDENT_CONTROL_REVIEW.json").status==="PENDING_GENUINE_CURRENT_INDEPENDENT_CONTROL_REVIEW");
 C("scope47_5_5_15",eq(pins.new_scope,{accepted_inputs:47,new_modules:5,new_endpoints:5,native_stages:15})&&eq(pins.new_scope,req.scope));
 C("limits_exact",eq(pins.limits,oldPins.limits)&&eq(pins.limits,{memory_bytes:8589934592,cpu_seconds:1200,wall_seconds:1200,cpus:1,stack_bytes:67108864}));
 C("actual_new_claim",eq(J("ACTUAL_NATIVE_CLAIM.json"),M.claim)&&M.claim.task.taskId==="p196-r64-eight18-seven-fourteenth-repaired-native-47-5-5"&&M.claim.task.agentNumber===64&&M.claim.task.owner==="bowen"&&M.claim.task.fence===1&&M.claim.task.expiresAt-M.claim.task.updatedAt===900000);
 C("strict_new_fence",pins.native_task_fence===1&&code.includes('claim["fence"] == pins.get("native_task_fence") == 1'));
 C("fresh_route",pins.proposed_branch===M.config.branch&&pins.proposed_workflow===M.config.workflow&&workflow.includes("branches: ["+M.config.branch+"]")&&code.includes("BRANCH = '"+M.config.branch+"'"));
 C("bootstrap_schema",workflow.includes("pins.get('schema')!='"+pins.schema+"'")&&code.includes("SCHEMA = '"+pins.schema+"'"));
 C("first_push_guards",code.includes('os.environ.get("GITHUB_EVENT_NAME") == "push"')&&code.includes('os.environ.get("GITHUB_RUN_ATTEMPT") == "1"')&&workflow.includes("github.run_attempt == 1"));
 const native=J("NATIVE_BODY_BINDING.json"),getBody=s=>s.slice(s.indexOf(native.begin_marker),s.indexOf(native.end_marker));
 C("native3921",getBody(code)===getBody(oldCode)&&pin(getBody(code)).bytes===3921&&pin(getBody(code)).sha256==="cf701320973affb53622df91766874e6afdcfec3c8a74501eb03154af646cfa4");
 C("main_unchanged",code.slice(code.indexOf("def main("))===oldCode.slice(oldCode.indexOf("def main(")));
 C("restoration_validation_unchanged",code.slice(code.indexOf("def validate_reviewed_original46("),code.indexOf("def preflight("))===oldCode.slice(oldCode.indexOf("def validate_reviewed_original46("),oldCode.indexOf("def preflight(")));
 C("no_helper_changes",["runtime_helpers.py","restore_imports.py","consumer_runtime_hydrate.py"].every(n=>current[n].sha256===base[n].sha256&&pin(files[n]).sha256===base[n].sha256));
 C("accepted_manifest_exact",pin(files["accepted_imports.json"]).sha256===base["accepted_imports.json"].sha256&&base["accepted_imports.json"].sha256==="23f46aee5f4b7e5a7b22bcf6307b2bd58f2755fd2e5a07727a421014a8a2db30");
 C("runtime_manifest_exact",pin(files["runtime_manifest.json"]).sha256===base["runtime_manifest.json"].sha256&&base["runtime_manifest.json"].sha256==="7154b71e041de76d279a6c899c8d9114d44f21c5232816535e91bec44c7750c9"&&eq(pins.runtime,oldPins.runtime));
 const manifest47=J("accepted_imports.json"),closure=J("EXACT_SOURCE_CLOSURE.json");
 C("accepted47_no_change",manifest47.imports.length===47&&pins.closure.sha256===base["accepted_imports.json"].sha256&&pins.closure.expected_import_count===47);
 C("closure52_88_5",closure.total_nodes===52&&closure.project_edges===88&&closure.standard_edges===5&&closure.accepted_inputs===47&&closure.new_modules===5);
 C("unchanged_graph_body",pin(files["EXACT_SOURCE_CLOSURE.json"]).sha256===base["EXACT_SOURCE_CLOSURE.json"].sha256);
 C("same_standard_and_unknown_modes",eq(pins.current_dependency_admission,oldPins.current_dependency_admission)&&eq(pins.historical_original46_config,oldPins.historical_original46_config));
 const authorities=pins.source_authorities,endpoints=J("ENDPOINTS.json").endpoints,targets=pins.targets;
 C("five_ordered_targets",targets.length===5&&eq(targets.map(t=>t.module),oldPins.targets.map(t=>t.module)));
 C("current_authority_map",eq(authorities,J("SOURCE_REVIEW_BINDING.json").source_authorities)&&code.includes("EXACT_SOURCE_AUTHORITIES = "+JSON.stringify(authorities)));
 C("new_candidate_reviews",eq(pins.new_source_commits,[M.config.source_candidate])&&eq(pins.new_source_review_commits,[M.config.source_review]));
 const textMatch=workflow.match(/text_targets\s*=\s*(\{[\s\S]*?\n          \})/);C("projection_dictionary_present",!!textMatch);const projected=textMatch?JSON.parse(textMatch[1].replace(/\bNone\b/g,"null").replace(/,\s*}/g,"}")):{};
 C("exact33_projected_paths",Object.keys(projected).length===33);
 for(const [i,t]of targets.entries()){
  const a=authorities[t.module],review=J(a.file),pub=J(a.public_file),ep=endpoints[i],src=files[t.source_file],audit=files[t.audit_file],name=t.module.split(".").at(-1),marker="theorem "+t.endpoints[0].split(".").at(-1);
  const literal=src.split(marker)[1].split(" := by")[0],auditType=audit.split("\nexample")[1].split(" :=")[0],tel=literal.split(" :\n")[0];
  C("source/"+name,pin(src).bytes===t.source_bytes&&pin(src).sha256===t.source_sha256&&pin(src).sha256===review.source.sha256&&pub.source.sha256===t.source_sha256);
  C("audit/"+name,pin(audit).bytes===t.audit_bytes&&pin(audit).sha256===t.audit_sha256&&t.audit_sha256===oldPins.targets[i].audit_sha256&&review.audit.sha256===t.audit_sha256&&pub.audit.sha256===t.audit_sha256);
  C("genuine_review/"+name,pin(files[a.file]).bytes===a.bytes&&pin(files[a.file]).sha256===a.sha256&&review.schema===1&&review.status==="PASS_UNCOMPILED"&&review.candidate.commit===M.config.source_candidate&&a.review_commit===M.config.source_review&&review.static_verification.check_count===a.check_count&&a.check_count===2141&&review.native_acceptance===null);
  C("current_review_schema/"+name,eq(review.exact_source_scope,{new_modules:1,endpoints:1})&&eq(review.exact_source_scope,a.exact_source_scope)&&review.module===t.module&&review.endpoint===t.endpoints[0]);
  C("complete_literal_types/"+name,literal===review.complete_source_type&&literal===pub.complete_source_type&&literal===ep.literal_type&&auditType===review.complete_literal_audit_type&&auditType===pub.complete_literal_audit_type&&auditType===ep.audit_literal_type);
  C("telescope17_14_five/"+name,tel===review.public_telescope&&tel===pub.public_telescope&&tel===ep.public_telescope&&review.original_binders===17&&review.original_premises===14&&review.conclusion_implications===5);
  C("type_hashes/"+name,pin(literal).sha256===ep.literal_type_sha256&&pin(auditType).sha256===ep.audit_literal_type_sha256&&literal.startsWith("\n")&&!literal.startsWith("\n\n")&&auditType.startsWith("\n")&&!auditType.startsWith("\n\n"));
  C("imports/"+name,eq([...src.matchAll(/^import (.+)$/gm)].map(m=>m[1]),t.source_imports)&&eq([...audit.matchAll(/^import (.+)$/gm)].map(m=>m[1]),[t.module]));
  C("same_new_full_endpoint/"+name,t.endpoints.length===1&&review.endpoint===ep.endpoint&&ep.module===t.module);
  C("source_projection/"+name,eq(projected["r64-eight18-seven-fourteenth-native/lean/"+t.module.replaceAll(".","/")+".lean"],{bytes:t.source_bytes,sha256:t.source_sha256}));
  C("audit_projection/"+name,eq(projected["r64-eight18-seven-fourteenth-native/lean/Audits/"+name+".lean"],{bytes:t.audit_bytes,sha256:t.audit_sha256}));
  C("object_three_logs_projection/"+name,["objects/"+t.module.replaceAll(".","/")+".olean","evidence/"+name+".compile.log","evidence/"+name+".official_replay.log","evidence/"+name+".imported_audit.log"].every(p=>Object.prototype.hasOwnProperty.call(projected,"r64-eight18-seven-fourteenth-native/"+p)&&projected["r64-eight18-seven-fourteenth-native/"+p]===null));
 }
 C("source_review_scope_no_native",J("CURRENT_REPAIR_BINDING.json").native_acceptance===null&&J("SOURCE_REVIEW_BINDING.json").current_new_target_native_acceptance===null);
 C("stop_first_failure_scope",code.includes('if row["returncode"] != 0:\n                raise RuntimeError("Actual stage failure: " + label)')&&code.includes('need(len(record["targets"]) == 5 and len(record["stages"]) == 15'));
 C("all15_stage_order",code.includes('[(t["module"], stage_name) for t in targets for stage_name in ("compile", "official_replay", "imported_audit")]'));
 C("strict_control_status",code.includes('"'+req.required_approval_status+'"')&&req.required_approval_status==="PASS_EIGHT18_SEVEN_FOURTEENTH_REPAIRED47_SOURCE_CONTROL_REVIEW_INACTIVE");
 C("two_key_descriptor",eq(Object.keys(pins.control_review).sort(),["file","sha256"])&&pins.control_review.file==="INDEPENDENT_CONTROL_REVIEW.json"&&pins.control_review.sha256===pins.files["INDEPENDENT_CONTROL_REVIEW.json"]);
 const codeNames=JSON.parse(code.match(/^CODE = (\[.*\])$/m)[1]);
 C("exact17_code",codeNames.length===17&&eq(codeNames,req.approved_code_files)&&Object.keys(req.approved_code_sha256).length===17);
 for(const n of codeNames)C("code_binding/"+n,req.approved_code_sha256[n]===pins.files[n]&&current[n]!==undefined&&(n==="run_gate.py"||current[n].sha256===base[n].sha256));
 C("review_counts",req.current_file_count===rows.length&&req.pin_count===rows.length-1&&req.immutable_approval_count===rows.length-2);
 C("original_review_historical",J(prior+"INDEPENDENT_CONTROL_REVIEW.json").status==="PASS_EIGHT18_SEVEN_FOURTEENTH47_SOURCE_CONTROL_REVIEW_INACTIVE"&&pin(files[prior+"INDEPENDENT_CONTROL_REVIEW.json"]).sha256==="ea0b11e6fe2608a40673f906563b92f62aac282aeb2664ddf2eff02c6e424398");
 const failed=J("original_failure/ROOT_NATIVE_FAILURE.json");
 C("actual_failure_preserved",failed.run===51985392957&&failed.job===160731166023&&failed.new_object_count===0&&failed.original_stage.returncode===1&&failed.unattempted_targets.length===4);
 C("old_original_counters_closed",failed.provider_counters.original_job_log_attempts===1&&failed.provider_counters.original_artifact_attempts===0);
 const om=J("OUTPUT_AND_PRESERVATION_POLICY.json").old_objects_omitted_only_from_future_export,model=J("PIN_EXPORT_DATA_MODEL.json"),omit=new Set(om.map(r=>r.packet_path)),exported=new Set(Object.keys(pins.files).filter(n=>!omit.has(n)));let present=0,absent=0,valid=true;
 for(const [n,sha]of Object.entries(pins.files)){if(omit.has(n)){absent++;valid&&=!exported.has(n)&&base[n]?.sha256===sha&&current[n].sha256===sha;}else{present++;valid&&=exported.has(n)&&current[n].sha256===sha;}}
 C("translated_pin_export_model",valid&&absent===4&&present+absent===Object.keys(pins.files).length&&model.all_pin_rows_checked===present+absent&&model.present_pin_rows===present&&model.omitted_pin_rows===4);
 C("same_four_omissions",eq([...omit].sort(),model.omitted_paths.slice().sort())&&om.length===4);
 C("retained_upload_label",workflow.includes("name: f86-eight18-zero-tail-"+"$"+"{{ github.run_id }}-"+"$"+"{{ github.run_attempt }}"));
 C("same_runtime_transport",workflow.includes('P196_R71_RUNTIME_ROOT: /workspace/scratch/ffba608bf883/native_runtime')&&workflow.includes("timeout-minutes: 360"));
 C("metadata_only_author",eq(J("AUTHOR_PREPARATION_HISTORY.json").execution,{controller:0,helper:0,AST:0,Lean:0,replay:0,model:0,original_provider:0,ref:0}));
 const bad=checks.filter(r=>!r.passed);
 return{schema:1,status:bad.length?"FAIL_AUTHOR_DATA_CHECKS":"PASS_AUTHOR_DATA_CHECKS",check_count:checks.length,failed:bad,checks,current_files:rows.length,baseline_files:2288,source_graft:135,failure_graft:25,controller_groups:8,workflow_groups:6,config_groups:11,scope:{accepted_inputs:47,new_modules:5,new_endpoints:5,native_stages:15},execution:{controller:0,helper:0,AST:0,Lean:0,replay:0,model:0,original_provider:0,ref:0}};
}

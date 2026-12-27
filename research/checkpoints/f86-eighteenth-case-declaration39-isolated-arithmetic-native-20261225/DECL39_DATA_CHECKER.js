function verifyCase39Gate(input,H) {
  const {files,rows}=input, checks=[];
  const eq=(a,b)=>H.canon(a)===H.canon(b);
  const c=(name,pass)=>checks.push({name,pass:!!pass});
  const J=p=>JSON.parse(files[p]);
  const fp=t=>H.fingerprint(t);
  const map=new Map(rows.map(r=>[r.path,r]));
  const P=J("DECL39_PIN_PROJECTION.json"), old=J("history/diagnostic59_actual/gate_pins.json");
  const R=J("CONTROL_REVIEW_REQUIREMENTS.json"), F=J("FINAL_STATUS.json");
  const C=J("CURRENT_DIAGNOSTIC_SOURCE_BINDINGS.json"),T=J("TARGETS.json").targets[0];
  const V=J("diagnostic_source_review/INDEPENDENT_SOURCE_REVIEW.json");
  const B=J("diagnostic_source_review/INDEPENDENT_BINDINGS.json");
  const A=J("diagnostic_root_authentication/ROOT_SOURCE_AUTHENTICATION.json");
  const RB=J("declaration39_source_review_readback/SOURCE_READBACK.json");
  const source=files[T.source_file],audit=files[T.audit_file];
  const before=files["history/diagnostic59_actual/diagnostic_source/draft/OuterElevenTenEightSeventeenFourteenThreeNineEighteenthCaseExclusionSupport.lean.txt"];
  const code=files["run_gate.py"],wf=files["WORKFLOW.yml"],oldCode=files["history/diagnostic59_actual/run_gate.py"],oldWf=files["history/diagnostic59_actual/WORKFLOW.yml"];
  const samePin=(row,t)=>{const p=fp(t);return !!row&&["bytes","sha256","git_blob_sha1","mode"].every(k=>row[k]===p[k]);};
  c("unique_current_rows",map.size===rows.length&&rows.length===R.current_file_count);
  c("current_regular_modes",rows.every(r=>r.mode==="100644"&&/^[a-f0-9]{64}$/.test(r.sha256)&&/^[a-f0-9]{40}$/.test(r.git_blob_sha1)));
  c("current_counts",R.pin_count===rows.length-1&&R.immutable_approval_count===rows.length-2&&F.current_file_count===rows.length);
  for(const path of J("DECL39_DATA_INPUT_RECIPE.json").paths) c("whole_input:"+path,samePin(map.get(path),files[path]));
  const preserved=J("DECL39_BASELINE_PRESERVATION.json"), aliases=preserved.preserved_aliases;
  let kept=0;for(const [p,sha] of Object.entries(old.files)){
    if(map.get(p)?.sha256===sha || aliases.some(a=>a.original_commit===preserved.baseline.commit&&a.original_path===p&&a.sha256===sha&&map.get(a.current_path)?.sha256===sha))kept++;
  }
  c("all4684_baseline_identities_preserved",kept===4683&&samePin(map.get("history/diagnostic59_actual/gate_pins.json"),files["history/diagnostic59_actual/gate_pins.json"]));
  c("baseline_raw_pin_binding",eq(fp(files["history/diagnostic59_actual/gate_pins.json"]),preserved.baseline_pin_binding));
  for(const a of aliases)c("history_alias:"+a.current_path,["bytes","sha256","git_blob_sha1","mode"].every(k=>map.get(a.current_path)?.[k]===a[k]));
  const inv=(name,d,oldText,newText,count)=>{
    c(name+":group_count",d.groups.length===count);
    let x=oldText;for(let i=0;i<d.groups.length;i++){const g=d.groups[i];c(name+":unique_forward:"+i,x.split(g.before).length===2);x=x.replace(g.before,g.after);}
    c(name+":whole_forward",x===newText);
    for(let i=d.groups.length-1;i>=0;i--){const g=d.groups[i];c(name+":unique_inverse:"+i,x.split(g.after).length===2);x=x.replace(g.after,g.before);}
    c(name+":whole_inverse",x===oldText);
    c(name+":before_pin",eq(fp(oldText),d.before));c(name+":after_pin",eq(fp(newText),d.after));
  };
  inv("controller",J("DECL39_CONTROLLER_DELTA.json"),oldCode,code,12);
  inv("workflow",J("DECL39_WORKFLOW_DELTA.json"),oldWf,wf,10);
  const config=J("DECL39_CONFIG_DELTA.json");c("config12",config.groups.length===12);
  for(const g of config.groups){c("config_before:"+g.path,files["history/diagnostic59_actual/"+g.path]===g.before);c("config_after:"+g.path,files[g.path]===g.after);}
  const strip=x=>{const q=JSON.parse(JSON.stringify(x));delete q.files;return q;};
  c("pin_metadata_full_inverse",eq(P.before,strip(old)));
  c("pin_metadata_scope",eq(P.after.new_scope,R.approved_scope)&&eq(P.after.limits,R.limits));
  c("pin_metadata_disabled",P.after.enabled===false&&P.after.activation_blockers.length===3&&P.after.native_task_fence===2);
  c("claim_exact",eq(J("ACTUAL_NATIVE_CLAIM.json").task,R.current_claim)&&R.current_claim.taskId==="p196-r64-eighteenth-case-declaration39-isolated-arithmetic-native-59-1-1"&&R.current_claim.agentNumber===64&&R.current_claim.owner==="bowen"&&R.current_claim.fence===2&&R.current_claim.status==="active"&&R.current_claim.resultEventId===null&&R.current_claim.updatedAt===1798378773133&&R.current_claim.expiresAt===1798379673133);
  c("route_and_task_literals",code.includes('TASK = "'+R.current_claim.taskId+'"')&&code.includes('NATIVE_FENCE = 2')&&code.includes(P.after.proposed_branch)&&wf.includes(P.after.proposed_branch));
  c("scope59_1_1_3",eq(R.approved_scope,{accepted_inputs:59,new_modules:1,new_endpoints:1,native_stages:3}));
  c("limits_unchanged300",eq(R.limits,old.limits)&&eq(R.limits,{memory_bytes:8589934592,cpu_seconds:300,wall_seconds:300,cpus:1,stack_bytes:67108864}));
  c("fourteen_code_hashes",R.code_files.length===14&&Object.keys(R.approved_code_sha256).length===14);
  for(const p of R.code_files)c("code_pin:"+p,map.get(p)?.sha256===R.approved_code_sha256[p]);
  c("old13code_identity_except_current",R.code_files.filter(p=>p!=="run_gate.py"&&p!=="history/diagnostic59_actual/run_gate.py").every(p=>map.get(p)?.sha256===old.files[p]));
  c("archived_controller_code",map.get("history/diagnostic59_actual/run_gate.py")?.sha256===old.files["run_gate.py"]);


  c("current_candidate",eq(C.candidate,V.candidate)&&eq(B.candidate,V.candidate)&&C.candidate.commit==="cbc0e5f16bcdbdf4ecae4a09042dcf630aba67f4");
  c("candidate_four_keys",eq(Object.keys(V.candidate).sort(),["commit","packet_tree","root","whole_tree"]));
  c("current_source_review",C.review_commit==="16ef8c685adee57d987e12c6ca0cbd46492b49f7"&&P.after.diagnostic_source_review_commit===C.review_commit&&V.status==="PASS_UNCOMPILED");
  c("current_Root_authority",C.Root_authentication_commit==="8eb96edd6b50ee80cc378a78526a06c473408979"&&P.after.diagnostic_root_source_authentication===C.Root_authentication_commit);
  c("current_source_body",samePin(C.source,source)&&eq(C.source,V.source)&&T.source_sha256===C.source.sha256&&T.source_bytes===108056);
  c("current_literal_audit",samePin(C.audit,audit)&&eq(C.audit,V.audit)&&T.audit_sha256===C.audit.sha256&&T.audit_bytes===13914);
  const short=T.endpoints[0].split(".").pop(),st=source.split("theorem "+short)[1].split(" := by")[0],at=audit.split("\nexample")[1].split(" :=")[0];
  c("complete_source_type",st===V.complete_source_type&&st===V.full_type);
  c("complete_literal_audit_type",at===V.complete_literal_audit_type&&at===V.full_literal_type);
  c("complete17_14_five",V.original_binders===17&&V.original_premises===14&&V.original_conclusion_implications===5&&V.conclusion_implications===5);
  c("no_new_premises",eq(V.additional_public_premises,[])&&eq(V.new_public_premises,[]));
  c("current_review_actual_flags",V.native_acceptance===false&&V.control_approval===false&&V.new_object===null&&V.compiled===false);
  c("current_review_private_only",V.private_proof_changed===true&&V.public_proof_changed===false&&V.instrumentation_only===false&&V.instrumentation_unchanged===true&&V.entire_public_suffix_unchanged===true);
  c("current_declaration_counts",eq(V.declarations,{total:49,headers_unchanged:49,other_bodies_unchanged:48,changed_private_declaration:"future_eighteen_eighteen_scalar",changed_declaration_index:39,new_declarations:0,physical_markers_unchanged:50}));
  c("current_scope60_97_5",eq(V.scope,{accepted_inputs:59,pending_inputs:0,new_modules:1,endpoints:1,total_nodes:60,project_edges:97,standard_edges:5}));
  const d=J("repair_source/SOURCE_DELTA.json"),op=d.operations[0];
  c("single_private_operation",d.operations.length===1&&op.declaration==="future_eighteen_eighteen_scalar"&&eq(B.exact_private_delta,d));
  c("private_body_forward",before.split(op.before).length===2&&before.replace(op.before,op.after)===source);
  c("private_body_inverse",source.split(op.after).length===2&&source.replace(op.after,op.before)===before);
  c("private_header_exact",op.before.split(":= by")[0]===op.after.split(":= by")[0]);
  c("private_before_pin",eq(fp(op.before),op.before_pin));
  c("private_after_pin",eq(fp(op.after),op.after_pin));
  const M=J("repair_source/PHYSICAL_MARKERS.json"),DB=J("repair_source/DECLARATION_BINDINGS.json");
  c("49_declarations_50_markers",DB.declarations.length===49&&B.declaration_span_bindings.length===49&&M.markers.length===50);
  for(let i=0;i<49;i++){
    const a=DB.declarations[i],b=B.declaration_span_bindings[i];
    c("declaration_semantics:"+i,a.index===i+1&&b.index===i+1&&a.name===b.name&&a.name===M.markers[i].name&&a.body_changed===(i===38)&&b.same===(i!==38));
    for(const[v,t]of [["before",before],["after",source]]){
      const l=M.markers[i].text,r=M.markers[i+1].text,part=t.slice(t.indexOf(l)+l.length,t.indexOf(r));
      c("exact_author_reviewer_boundary:"+i+":"+v,t.split(l).length===2&&t.split(r).length===2&&eq(fp(part),a[v])&&eq(fp("\n"+part),b[v]));
    }
  }
  c("public_statement_proof_exact",source.slice(source.indexOf("theorem "+short))===before.slice(before.indexOf("theorem "+short)));
  c("all_physical_markers_exact",M.markers.every(m=>source.split(m.text).length===2&&before.split(m.text).length===2)&&eq(C.expected_compile_marker_lines,M.lines));
  c("review_report_bound_not_rerun",V.static_verification.check_count===253&&V.static_verification.failed===0&&V.static_verification.author_current_check_count===516&&V.static_verification.historical_suites_rerun===0&&eq(B.author_report,V.static_verification.author_exact_report)&&eq(B.independent_report,V.static_verification.report));
  c("current_Root_fields",A.status==="PASS_ROOT_AUTHENTICATION_OF_GENUINE_DECLARATION39_SOURCE_REVIEW"&&eq(A.candidate,V.candidate)&&eq(A.source,V.source)&&eq(A.audit,V.audit)&&A.review_commit===C.review_commit&&eq(A.review_binding,C.review_main));
  c("current_Root_source_only",A.compiled===false&&A.native_acceptance===false&&A.control_approval===false&&A.performance_measured===false&&A.check_count===32&&eq(A.failed,[]));
  c("current_Root_logging_limits",eq(A.resources,R.limits)&&eq(A.logging_requirements,J("repair_source/LOGGING_REQUIREMENTS.json"))&&eq(A.logging_requirements,V.logging_requirements));
  c("source_review_readback",RB.status==="PASS_COMPLETE_GENUINE_DECLARATION39_SOURCE_REVIEW_READBACK"&&RB.review.commit===C.review_commit&&eq(RB.candidate,C.candidate));
  c("complete_review112_rows",RB.review_own_complete_reads.length+RB.review_aliases.length===112);
  for(const g of C.grafts){
    const actual=rows.filter(r=>r.path.startsWith(g.prefix+"/"));
    c("graft_inventory:"+g.prefix,actual.length===g.file_count&&g.rows.length===g.file_count);
    for(const r of g.rows)c("graft_identity:"+g.prefix+"/"+r.path,["bytes","sha256","git_blob_sha1","mode"].every(k=>map.get(g.prefix+"/"+r.path)?.[k]===r[k]));
  }
  c("companion94_exact",B.current_complete_coverage.length===94&&B.current_actual_rows.length===94&&B.current_complete_coverage.every(r=>["bytes","sha256","git_blob_sha1","mode"].every(k=>map.get("repair_source/"+r.path)?.[k]===r[k])));
  c("review112_exact",(RB.review_own_complete_reads.concat(RB.review_aliases)).every(r=>["bytes","sha256","git_blob_sha1","mode"].every(k=>map.get("diagnostic_source_review/"+r.path)?.[k]===r[k])));
  c("current_review_body_pin",eq(fp(files["diagnostic_source_review/INDEPENDENT_SOURCE_REVIEW.json"]),C.review_main));
  c("current_companion_body_pin",eq(fp(files["diagnostic_source_review/INDEPENDENT_BINDINGS.json"]),C.review_bindings));
  c("Root_body_pin",eq(fp(files["diagnostic_root_authentication/ROOT_SOURCE_AUTHENTICATION.json"]),C.Root_authentication_main));


  const fn=(text,name)=>{const a=text.indexOf("def "+name+"("),b=text.indexOf("\ndef ",a+5);return text.slice(a,b<0?text.length:b);};
  for(const n of ["validate_diagnostic_instrumentation","validate_current_diagnostic_review","validate_diagnostic_stage_logs","bind_restored"])c("unchanged_runtime_or_archived_function:"+n,fn(code,n)===fn(oldCode,n));
  const nstart='        def stage(target, stage_name, command, new_object=None):\n',nend='                                      "endpoint_axioms": axioms})\n            postcheck()\n';
  const unit=text=>text.slice(text.indexOf(nstart),text.indexOf(nend,text.indexOf(nstart))+nend.length);
  c("native4030_exact",unit(code)===unit(oldCode)&&fp(unit(code)).bytes===4030&&fp(unit(code)).sha256==="1ec35ed309c5abdca0f9231803424c0b370e59ada88cb18b1d84064147d58ed3");
  const v=fn(code,"validate_decl39_repair_authority");
  c("current_boolean_guard",v.includes('review["native_acceptance"] is False and review["new_object"] is None')&&v.includes('review["control_approval"] is False'));
  c("archived_null_guard_exact",fn(code,"validate_current_diagnostic_review").includes('review["native_acceptance"] is review["new_object"] is review["control_approval"] is None'));
  c("current_boundary_bytes_and_both_hashes",v.includes('(b"\\n"+raw,actual[version])')&&v.includes('"sha256":hashlib.sha256(data).hexdigest()')&&v.includes('"git_blob_sha1":hashlib.sha1(b"blob "+str(len(data)).encode()+b"\\0"+data).hexdigest()'));
  c("archived_validator_is_explicit",v.includes('historical = packet / "history/diagnostic59_actual"')&&v.includes("validate_diagnostic_instrumentation(historical, historical_pins, historical_pins[\"files\"]"));
  c("current_preflight_uses_current_authority",fn(code,"preflight").includes("validate_decl39_repair_authority("));
  const oldB=J("history/diagnostic59_actual/CURRENT_DIAGNOSTIC_SOURCE_BINDINGS.json");
  c("archived9eb_f67_exact",oldB.candidate.commit==="9eb31e62412a27013a7d6c1e2bf929142ac632c5"&&oldB.review_commit==="f67eb39d839c802adcfcabcd2a38657a29848604"&&samePin(oldB.source,before));
  c("archived_target_pins_exact",eq(J("history/diagnostic59_actual/TARGETS.json").targets,old.targets));
  c("archived_current_body_difference",source!==before&&T.source_file==="repair_source/"+C.source.file);
  c("all_input_providers_restore_only",eq(P.after.closure,old.closure)&&P.after.closure.expected_import_count===59&&map.get("accepted_imports.json")?.sha256==="023fe192ecf6b2234291d5ab29f62b54fd2a3adfe8c8aecd6c357bf636a529fa");
  c("runtime_pins_unchanged",eq(P.after.runtime,old.runtime)&&map.get("runtime_manifest.json")?.sha256===old.files["runtime_manifest.json"]);
  const O=J("CURRENT_ORIGINAL_INPUT_CONTRACT.json"),OO=J("history/diagnostic59_actual/CURRENT_ORIGINAL_INPUT_CONTRACT.json"),PC=J("CURRENT_PROJECTION_CONTRACT.json"),OPC=J("history/diagnostic59_actual/CURRENT_PROJECTION_CONTRACT.json");
  c("unchanged_original_receipt",O.new_route.receipt_schema===OO.new_route.receipt_schema&&O.new_route.receipt_schema==="p196-r64-eighteenth-case-declaration-progress-native-v1-receipt");
  c("unchanged_original_verifier",eq(O.original_data_verifier,OO.original_data_verifier)&&O.original_data_verifier.verifier_bytes===23223&&O.original_data_verifier.verifier_sha256==="beae7f50665f736b5616caa95c09faa2e4a71a5b4ddc6759f332ddb7d4827bc8");
  c("nine_paths_exact",PC.expected_paths.length===9&&eq(PC.expected_paths,OPC.expected_paths)&&eq(O.exact_unchanged_interface,OO.exact_unchanged_interface));
  c("strict_log_contract_exact",eq(O.diagnostic_success_log_contract,OO.diagnostic_success_log_contract)&&O.diagnostic_success_log_contract.compile_markers.length===50&&O.diagnostic_success_log_contract.replay_remainder==="");
  c("no_actual_run_object",O.new_route.actual_run===null&&O.new_route.actual_head===null&&O.new_route.actual_object===null&&O.new_route.actual_admission===null&&PC.object.bytes===null&&PC.object.sha256===null);
  c("current_original_input_authority",O.current_source_review.commit===C.review_commit&&O.current_source_review.file==="diagnostic_source_review/INDEPENDENT_SOURCE_REVIEW.json"&&O.current_source.file===T.source_file&&O.current_source.sha256===T.source_sha256);
  c("workflow_projection_source_pair",wf.includes("{'bytes': "+T.source_bytes+", 'sha256': '"+T.source_sha256+"'}")&&!wf.includes("{'bytes': 107372, 'sha256': '83ed632e6fa53f48a5e11b026f649c44257f6c7a4c6e59e746a3372b924bf8c7'}"));
  c("projection_source_exact",PC.source.bytes===T.source_bytes&&PC.source.sha256===T.source_sha256&&PC.audit.sha256===T.audit_sha256);
  c("same_resource_prefix",O.diagnostic_success_log_contract.exact_resource_line.startsWith("P196_CASE59_NATIVE_LIMITS ")&&O.diagnostic_success_log_contract.exact_resource_line.endsWith("\n"));
  const placeholder=J("INDEPENDENT_CONTROL_REVIEW.json");
  c("genuine_current_control_pending",placeholder.status==="PENDING_INDEPENDENT_DECLARATION39_ISOLATED_ARITHMETIC59_CONTROL_REVIEW"&&placeholder.approved_scope===null&&placeholder.approved_code_sha256===null&&placeholder.activation_performed===false);
  c("final_current_source_only",F.enabled===false&&F.current_independent_controls===null&&F.actual_head===null&&F.actual_run===null&&F.actual_object===null&&F.native_acceptance===null&&F.controller_executions===0&&F.native_executions===0&&F.original_requests===0&&F.ref_mutations===0);
  const priorProjection=J("history/50380_projection_source_pair/gate_pins.json");
  c("projection_parent4961_preserved",Object.entries(priorProjection.files).every(([p,sha])=>map.get(p)?.sha256===sha||map.get("history/50380_projection_source_pair/"+p)?.sha256===sha)&&samePin(map.get("history/50380_projection_source_pair/gate_pins.json"),files["history/50380_projection_source_pair/gate_pins.json"]));
  const fix=J("WORKFLOW_SOURCE_PAIR_CORRECTION.json"),prevW=files["history/50380_projection_source_pair/WORKFLOW.yml"];
  c("one_source_pair_forward_inverse",fix.groups.length===1&&prevW.split(fix.groups[0].before).length===2&&prevW.replace(fix.groups[0].before,fix.groups[0].after)===wf&&wf.replace(fix.groups[0].after,fix.groups[0].before)===prevW);
  c("source_pair_only_full_workflow_pins",eq(fp(prevW),fix.before_workflow)&&eq(fp(wf),fix.after_workflow)&&fix.source_controller_audit_unchanged===true&&fix.compact_algorithm_nine_paths_unchanged===true&&fix.verifier_unchanged===true);
  const FA=J("FENCE2_AUTHORITY_AMENDMENT.json"),f1code=files["history/fence1_projection_preparation/run_gate.py"];
  c("fence2_actual_issuance",eq(FA.task,R.current_claim)&&FA.task.fence===2&&FA.historical_fence1_issuance.fence===1&&FA.same_task_owner===true&&FA.no_native_during_lapse===true);
  c("fence2_one_literal_inverse",FA.controller_groups.length===1&&f1code.split(FA.controller_groups[0].before).length===2&&f1code.replace(FA.controller_groups[0].before,FA.controller_groups[0].after)===code&&code.replace(FA.controller_groups[0].after,FA.controller_groups[0].before)===f1code);
  c("fence2_current_controller_pin",eq(fp(code),FA.current_controller)&&eq(fp(f1code),FA.unpublished_fence1_projection_preparation.controller));
  c("fence2_preserves_workflow_source_runtime",eq(fp(wf),FA.workflow)&&FA.no_source_audit_runtime_resource_change===true&&placeholder.current_native_fence===2);
  c("current_control_required_status",R.required_status==="PASS_EIGHTEENTH_CASE_DECLARATION39_ISOLATED_ARITHMETIC59_SOURCE_CONTROL_REVIEW_INACTIVE"&&code.includes(R.required_status));
  const SC=J("DECL39_SCHEMA_CORRECTION.json");
  c("first_static_defect_preserved",SC.early_predicate_passed===false&&SC.corrected_predicate_passed===true&&SC.actual_values.native_acceptance===false&&SC.actual_values.new_object===null&&SC.actual_values.control_approval===false);
  c("second_static_defect_preserved",SC.second_static_finding.old_direct_pin_equality_passed===false&&SC.second_static_finding.current_boundary_checks.length===98&&SC.second_static_finding.current_boundary_checks.every(r=>r.pass));
  c("corrected_code_pin",eq(SC.corrected_controller,fp(code)));
  c("historical_suites_not_rerun",F.historical_suites_rerun===false&&R.historical_suites_rerun===false);
  return {schema:1,status:checks.every(x=>x.pass)?"PASS":"FAIL",check_count:checks.length,failed:checks.filter(x=>!x.pass),checks,execution:{kind:"PURE_STRUCTURAL_DATA",controller:0,helper:0,AST:0,native:0,model:0,original_requests:0,refs:0,historical_suites:0}};
}

function verifyCase38Gate(files,H){
  const checks=[];
  const check=(name,pass,details)=>checks.push({name,pass:!!pass,...(details===undefined?{}:{details})});
  const parse=p=>JSON.parse(files[p]);
  const fp=t=>H.fingerprint(t);
  const eq=(a,b)=>H.canon(a)===H.canon(b);
  const pin=(a,b)=>["bytes","sha256","git_blob_sha1","mode"].every(k=>a[k]===b[k]);
  const req=parse("CONTROL_REVIEW_REQUIREMENTS.json"), desc=parse("CURRENT_DIAGNOSTIC_SOURCE_BINDINGS.json");
  const contract=parse("CURRENT_ORIGINAL_INPUT_CONTRACT.json"), claim=parse("ACTUAL_NATIVE_CLAIM.json").task;
  const target=parse("TARGETS.json").targets[0], endpoint=parse("ENDPOINTS.json").endpoints[0];
  const review=parse("diagnostic_source_review/INDEPENDENT_SOURCE_REVIEW.json");
  const bindings=parse("diagnostic_source_review/INDEPENDENT_BINDINGS.json");
  const root=parse("diagnostic_root_authentication/ROOT_SOURCE_AUTHENTICATION.json");
  const readback=parse("declaration38_source_review_readback/SOURCE_READBACK.json");
  const oldPins=parse("history/declaration39_actual/gate_pins.json");
  const oldDesc=parse("history/declaration39_actual/CURRENT_DIAGNOSTIC_SOURCE_BINDINGS.json");
  const source=files[target.source_file], audit=files[target.audit_file];
  const rows=parse("DECL38_FILE_BINDINGS.json").rows, rowMap=new Map(rows.map(r=>[r.path,r]));
  check("core_map_unique",rowMap.size===rows.length);
  for(const [name,text]of Object.entries(files)){
    if(name==="DECL38_FILE_BINDINGS.json")continue;
    check("whole_current_text:"+name,rowMap.has(name)&&pin(fp(text),rowMap.get(name)));
  }
  const delta=parse("DECL38_CONTROLLER_DELTA.json"),wd=parse("DECL38_WORKFLOW_DELTA.json");
  for(const [kind,d,current,old]of [
    ["controller",delta,files["run_gate.py"],files["history/declaration39_actual/run_gate.py"]],
    ["workflow",wd,files["WORKFLOW.yml"],files["history/declaration39_actual/WORKFLOW.yml"]]]){
    check(kind+"_before_pin",pin(fp(old),d.baseline));check(kind+"_after_pin",pin(fp(current),d.current));
    let f=old,b=current;
    for(const [i,o]of d.operations.entries()){
      check(kind+"_unique_forward:"+i,f.split(o.before).length===2);f=f.replace(o.before,o.after);
    }
    for(const [i,o]of [...d.operations].reverse().entries()){
      check(kind+"_unique_inverse:"+i,b.split(o.after).length===2);b=b.replace(o.after,o.before);
    }
    check(kind+"_complete_forward",f===current);check(kind+"_complete_inverse",b===old);
  }
  check("exact_code_group_counts",delta.operations.length===12&&wd.operations.length===9);
  const completion=parse("CURRENT_AUTHORITY_COMPLETION_DELTA.json");let completed=files["history/declaration38_early/run_gate.py"];
  for(const [i,o]of completion.operations.entries()){check("authority_completion_unique:"+i,completed.split(o.before).length===2);completed=completed.replace(o.before,o.after);}
  check("authority_completion_complete",completed===files["run_gate.py"]&&completion.operations.length===4);
  const config=parse("DECL38_CONFIG_DELTA.json");
  check("config_count",config.groups.length===11&&req.config_inverse_groups===11);
  for(const group of config.groups){
    check("config_old:"+group.path,files["history/declaration39_actual/"+group.path]===group.before&&pin(fp(group.before),group.before_pin));
    check("config_current:"+group.path,files[group.path]===group.after&&pin(fp(group.after),group.after_pin));
  }
  const pp=parse("DECL38_PIN_PROJECTION.json");const before={...oldPins};delete before.files;
  check("exact_original_pin_header",eq(before,pp.before));
  const altered=Object.keys(pp.after).filter(k=>!eq(pp.after[k],pp.before[k])).sort();
  check("exact_pin_header_changes",eq(altered,[...pp.changed_keys].sort())&&altered.length===10);
  check("disabled_current_header",pp.after.enabled===false&&pp.after.activation_blockers.length===2);
  check("same59_scope",eq(pp.after.new_scope,{accepted_inputs:59,native_stages:3,new_endpoints:1,new_modules:1}));
  check("same_measured_limits",eq(pp.after.limits,{cpu_seconds:300,cpus:1,memory_bytes:8589934592,stack_bytes:67108864,wall_seconds:300}));
  check("same_runtime",eq(pp.after.runtime,pp.before.runtime));
  check("same_accepted59_closure",eq(pp.after.closure,pp.before.closure)&&pp.after.closure.expected_import_count===59);
  check("same_scalar_source_authorities",eq(pp.after.source_authorities,pp.before.source_authorities));
  check("source_only_operating_target",eq(pp.after.targets,[target])&&target.label==="EighteenthCaseDeclaration38LowCarry");
  check("current_claim_exact",eq(claim,{taskId:"p196-r64-eighteenth-case-declaration38-low-carry-native-59-1-1",agentNumber:64,owner:"bowen",fence:1,expiresAt:1798382217561,status:"active",resultEventId:null,updatedAt:1798381317561}));
  check("claim_snapshot_only",req.claim_is_snapshot_root_live_check_required===true&&claim.expiresAt-claim.updatedAt===900000);
  check("current_fence",pp.after.native_task_fence===claim.fence&&files["run_gate.py"].includes("NATIVE_FENCE = 1\n"));
  check("current_route",pp.after.proposed_branch==="research/f86-eighteenth-case-declaration38-low-carry-native-20261225"&&pp.after.proposed_workflow===".github/workflows/research-f86-eighteenth-case-declaration38-low-carry-native-20261225.yml");
  check("current_required_review",req.required_status==="PASS_EIGHTEENTH_CASE_DECLARATION38_LOW_CARRY59_SOURCE_CONTROL_REVIEW_INACTIVE"&&files["run_gate.py"].includes(req.required_status));
  check("current_control_approval_pending",parse("INDEPENDENT_CONTROL_REVIEW.json").status==="PENDING_GENUINE_CURRENT_DECLARATION38_CONTROL_REVIEW"&&contract.current_independent_controls===null);
  const candidate={commit:"63bbc1c3d325fb9a22dfc31024a7c9d0060d7a13",root:"research/checkpoints/f86-eighteenth-case-declaration38-low-carry-source-20261225",packet_tree:"15f45ec29eac55c100260deaaa021f23e4034c6b",whole_tree:"f42644a2ba26f79e01f78a0ed9aa9669aa8cabb2"};
  check("current_candidate",eq(candidate,desc.candidate)&&eq(candidate,review.candidate)&&eq(candidate,bindings.candidate)&&eq(candidate,root.candidate));
  check("current_review_commit",desc.review_commit==="a4db5edbc7849fc5674db89929462462b02c20fe"&&pp.after.diagnostic_source_review_commit===desc.review_commit&&root.review_commit===desc.review_commit);
  check("current_root_auth_commit",desc.Root_authentication_commit==="2a1e5621d8b9de17c9497495340c8e165aec9b72"&&pp.after.diagnostic_root_source_authentication===desc.Root_authentication_commit);
  check("current_root_pin",pin(fp(files["diagnostic_root_authentication/ROOT_SOURCE_AUTHENTICATION.json"]),desc.Root_authentication_main));
  check("current_main_pin",pin(fp(files["diagnostic_source_review/INDEPENDENT_SOURCE_REVIEW.json"]),desc.review_main)&&eq(root.review_binding,desc.review_main)&&eq(bindings.main,desc.review_main));
  check("current_companion_pin",pin(fp(files["diagnostic_source_review/INDEPENDENT_BINDINGS.json"]),desc.review_bindings));
  check("current_readback_pin",pin(fp(files["declaration38_source_review_readback/SOURCE_READBACK.json"]),desc.review_readback.main)&&eq(root.readback_binding,desc.review_readback.main));
  check("current_readback_commit",desc.review_readback.commit===root.readback_commit&&root.readback_commit==="704dbdc7efef1b5a5f4d2542a80766336f0d301f");
  check("current_source_pin",pin(fp(source),desc.source)&&eq(desc.source,review.source)&&eq(root.source,review.source)&&source.length>100000&&fp(source).bytes===target.source_bytes&&fp(source).sha256===target.source_sha256&&target.source_bytes===108458&&target.source_sha256==="6ea453186d294b648bf0af7395016574d6a90fc1c126f2f55c3c9daf3e5001f3");
  check("current_unchanged_audit",pin(fp(audit),desc.audit)&&eq(desc.audit,review.audit)&&eq(root.audit,review.audit)&&target.audit_bytes===13914&&target.audit_sha256==="9bc62dc72f641381b57726c681dbbd94d5f6d07814e5d985dda587456b58f4d9");
  check("carrier_paths",target.source_file==="repair_source/"+review.source.file&&target.audit_file==="repair_source/"+review.audit.file&&contract.current_source.file===target.source_file&&contract.audit.file===target.audit_file);
  const short=review.endpoint.split(".").at(-1),sourceType=source.split("theorem "+short)[1].split(" := by")[0],auditType=audit.split("\nexample")[1].split(" :=")[0];
  check("exact_source_type",sourceType===review.complete_source_type&&sourceType===review.full_type&&sourceType===endpoint.literal_type);
  check("exact_literal_audit",auditType===review.complete_literal_audit_type&&auditType===review.full_literal_type&&auditType===endpoint.audit_literal_type);
  check("exact_string_telescope",typeof review.public_telescope==="string"&&review.public_telescope===endpoint.public_telescope&&sourceType.startsWith(review.public_telescope)&&auditType.startsWith(review.public_telescope));
  check("full17_14_five",review.original_binders===17&&review.original_premises===14&&review.original_conclusion_implications===5&&review.conclusion_implications===5&&endpoint.explicit_arguments===17&&endpoint.proof_premises===14&&endpoint.conclusion_implications===5);
  check("no_added_public_premises",eq(review.additional_public_premises,[])&&eq(review.new_public_premises,[])&&review.additional_public_premises_count===0);
  check("current_scope",eq(review.scope,{accepted_inputs:59,pending_inputs:0,new_modules:1,endpoints:1,full_endpoints:1,native_stages:3,total_nodes:60,project_edges:97,standard_edges:5}));
  check("source_review_only",review.status==="PASS_UNCOMPILED"&&review.compiled===false&&review.native_acceptance===false&&review.new_object===null&&review.control_approval===false);
  check("private38_review_scope",eq(review.declarations,{count:49,unchanged_headers:49,unchanged_other_bodies:48,changed_index:38,changed_name:"grand_predecessor_nineteen_bound",new_declarations:0,proof_operations:5,prior_declaration39_unchanged:true}));
  check("same_public_body",review.public_statement_unchanged===true&&review.entire_public_suffix_unchanged===true&&review.public_proof_changed===false&&review.private_proof_changed===true);
  check("same_instrumentation",review.instrumentation_only===false&&review.instrumentation_unchanged===true&&review.physical_marker_count===50);
  check("same_resource_review",eq(review.resources,pp.after.limits)&&review.resource_changes===false&&review.performance_measured===false);
  check("genuine_source262_bound_not_rerun",review.static_verification.check_count===262&&review.static_verification.failed===0&&review.static_verification.historical_suites_reexecuted===0);
  check("genuine_author454_bound_not_rerun",review.static_verification.author_reproduction.check_count===454&&review.static_verification.author_reproduction.failed===0&&review.static_verification.author_reproduction.whole_report_equal===true);
  check("genuine_report_pins",pin(fp(files["diagnostic_source_review/INDEPENDENT_DATA_REPORT.json"]),review.static_verification.report)&&pin(fp(files["repair_source/AUTHOR_DATA_CHECKS.json"]),review.static_verification.author_reproduction.report_pin));
  check("root34_binding",root.status==="PASS_ROOT_AUTHENTICATION_OF_GENUINE_DECLARATION38_SOURCE_REVIEW"&&root.check_count===34&&eq(root.failed,[])&&root.independent262_rerun===false&&root.author454_rerun===false&&root.schema20_rerun===false);
  check("root_source_only",root.compiled===false&&root.native_acceptance===false&&root.control_approval===false&&root.performance_measured===false);
  check("root_public_contract",root.original_binders===17&&root.original_premises===14&&root.original_conclusion_implications===5&&eq(root.additional_public_premises,[])&&root.all_declaration_headers_unchanged===49&&root.other_declaration_bodies_unchanged===48);
  check("logging_genuine_join",eq(parse("CURRENT_LOGGING_REQUIREMENTS.json"),review.logging_requirements)&&eq(root.logging_requirements,review.logging_requirements)&&pin(fp(files["CURRENT_LOGGING_REQUIREMENTS.json"]),review.logging_requirements_binding));
  check("readback_complete51",readback.actual_git_identities.length===51&&new Set(readback.actual_git_identities.map(r=>r.path)).size===51&&readback.no_outside_root_changes.verified===true);
  check("readback_counts",eq(readback.counts,{independent:262,author_exact:454,schema:20,current_candidate_files:35,review_files:51,fresh_own_whole_reads:13,exact_whole_body_aliases:38}));
  check("graft_counts",eq(Object.fromEntries(desc.grafts.map(x=>[x.prefix,x.file_count])),{repair_source:35,diagnostic_source_review:51,diagnostic_root_authentication:1}));
  for(const graft of desc.grafts)for(const r of graft.rows)check("graft_identity:"+graft.prefix+"/"+r.path,pin(r,rowMap.get(graft.prefix+"/"+r.path)||{})&&pin(fp(files[graft.prefix+"/"+r.path]),r));
  for(const r of bindings.current_body_bindings)check("companion_source_identity:"+r.path,pin(r,rowMap.get("repair_source/"+r.path)||{}));
  for(const r of readback.actual_git_identities)check("readback_identity:"+r.path,pin(r,rowMap.get("diagnostic_source_review/"+r.path)||{}));
  const sd=parse("repair_source/SOURCE_DELTA.json");let recovered=source;
  check("five_private_proof_edits",sd.operations.length===5&&sd.declaration_index===38&&sd.declaration==="grand_predecessor_nineteen_bound"&&sd.public_statement_changed===false&&sd.public_proof_changed===false&&sd.markers_changed===false&&sd.resources_changed===false);
  for(const [i,o]of [...sd.operations].reverse().entries()){
    check("source_fragment_pin:"+i,pin(fp(o.before),o.before_pin)&&pin(fp(o.after),o.after_pin));
    check("source_inverse_unique:"+i,recovered.split(o.after).length===2);recovered=recovered.replace(o.after,o.before);
  }
  let sf=recovered;for(const [i,o]of sd.operations.entries()){check("source_forward_unique:"+i,sf.split(o.before).length===2);sf=sf.replace(o.before,o.after);}
  check("exact_source_inverse",recovered===files["history/declaration39_actual/"+target.source_file]&&pin(fp(recovered),sd.source_before)&&sf===source&&pin(fp(source),sd.source_after));
  const ms=parse("repair_source/PHYSICAL_MARKERS.json").markers,ds=parse("repair_source/DECLARATION_BINDINGS.json").declarations;
  check("same49_headers50markers",ds.length===49&&ms.length===50);
  for(let i=0;i<49;i++){
    const r=ds[i],left=ms[i].text,right=ms[i+1].text;
    check("decl_semantics:"+i,r.index===i+1&&r.name===ms[i].name&&r.body_changed===(i===37));
    const spans={};for(const [version,text]of [["before",recovered],["after",source]]){
      check("decl_markers:"+version+":"+i,text.split(left).length===2&&text.split(right).length===2);
      spans[version]=text.slice(text.indexOf(left)+left.length,text.indexOf(right));
      check("decl_full_pin:"+version+":"+i,pin(fp(spans[version]),r[version]));
    }
    check("decl_header:"+i,pin(fp(spans.before.split(":=",1)[0]),r.header)&&spans.before.split(":=",1)[0]===spans.after.split(":=",1)[0]);
    check("decl_unchanged_other:"+i,i===37||spans.before===spans.after);
  }
  const oldCode=files["history/declaration39_actual/run_gate.py"],currentCode=files["run_gate.py"];
  const between=(t,a,b)=>t.slice(t.indexOf(a),t.indexOf(b,t.indexOf(a)));
  check("archived39_validator_unchanged",between(oldCode,"def validate_decl39_repair_authority(","\ndef preflight(")===between(currentCode,"def validate_decl39_repair_authority(","\ndef validate_decl38_low_carry_authority("));
  const native=t=>between(t,"        def stage(target, stage_name, command, new_object=None):\n",'        record["diagnostic_log_validation"] = validate_diagnostic_stage_logs(packet, output, targets, helper)\n');
  check("same4030_native",native(currentCode)===native(oldCode)&&pin(fp(native(currentCode)),req.current_native_unit)&&fp(native(currentCode)).bytes===4030);
  const logs=t=>between(t,"def validate_diagnostic_stage_logs(","\ndef ");
  check("same_stage_log_validator",logs(currentCode)===logs(oldCode));
  check("strict_current_validator_selected",currentCode.includes("original_source_bytes = validate_decl38_low_carry_authority(packet, pins, files, target, source_text, audit_text)")&&currentCode.includes("CURRENT_DIAGNOSTIC_REVIEW_COMPLETE = True"));
  check("historical39_called_only_after_inverse",currentCode.includes('return validate_decl39_repair_authority(historical, historical_pins, historical_pins["files"],')&&desc.historical_diagnostic_packet==="history/declaration39_actual");
  check("archive_original_pin",pin(fp(files["history/declaration39_actual/gate_pins.json"]),desc.historical_pins)&&pin(fp(files["history/declaration39_actual/TARGETS.json"]),desc.historical_target_file));
  check("archive_original_descriptor",oldDesc.candidate.commit==="cbc0e5f16bcdbdf4ecae4a09042dcf630aba67f4"&&oldDesc.review_commit==="16ef8c685adee57d987e12c6ca0cbd46492b49f7");
  const preservation=parse("DECL38_BASELINE_PRESERVATION.json");
  check("actual5001_baseline",preservation.original_count===5001&&preservation.rows.length===5001&&new Set(preservation.rows.map(r=>r.original_path)).size===5001&&preservation.actual_head==="ca76df91ab373b27cfb9df17a0fd5221af7f7387");
  check("actual5001_pin_identity",preservation.rows.every(r=>r.original_path==="gate_pins.json"?pin(r,fp(files["history/declaration39_actual/gate_pins.json"])):oldPins.files[r.original_path]===r.sha256));
  check("actual5001_current_alias_identity",preservation.rows.every(r=>pin(r,rowMap.get(r.current_path)||{})));
  check("all15_code_hashes",req.code_files.length===15&&req.code_files.every(p=>rowMap.get(p)?.sha256===req.approved_code_sha256[p]));
  const projection=parse("CURRENT_PROJECTION_CONTRACT.json"),workflow=files["WORKFLOW.yml"];
  check("workflow_source_pair",workflow.includes("'bytes': 108458, 'sha256': '6ea453186d294b648bf0af7395016574d6a90fc1c126f2f55c3c9daf3e5001f3'"));
  check("source_contract_pair",contract.current_source.bytes===108458&&contract.current_source.sha256===target.source_sha256);
  check("same_projection_contract_paths",eq(contract.exact_unchanged_interface,parse("history/declaration39_actual/CURRENT_ORIGINAL_INPUT_CONTRACT.json").exact_unchanged_interface)&&contract.exact_unchanged_interface.expected_paths.length===9);
  check("projection_source_identity",JSON.stringify(projection).includes(target.source_sha256)&&JSON.stringify(projection).includes("108458"));
  check("same_exact_success_log_contract",eq(contract.diagnostic_success_log_contract,parse("history/declaration39_actual/CURRENT_ORIGINAL_INPUT_CONTRACT.json").diagnostic_success_log_contract));
  check("all50_literal_markers",contract.diagnostic_success_log_contract.compile_markers.length===50&&eq(contract.diagnostic_success_log_contract.compile_markers,desc.expected_compile_marker_lines));
  check("unchanged_original_verifier",contract.original_data_verifier.verifier_bytes===23223&&contract.original_data_verifier.verifier_sha256==="beae7f50665f736b5616caa95c09faa2e4a71a5b4ddc6759f332ddb7d4827bc8"&&contract.original_data_verifier.verifier_or_decoder_execution_by_gate_author===0);
  check("unchanged_receipt_schema",contract.new_route.receipt_schema==="p196-r64-eighteenth-case-declaration-progress-native-v1-receipt");
  check("actual_native_fields_pending",["actual_head","actual_run","actual_object","actual_admission"].every(k=>contract.new_route[k]===null));
  const fail=parse("DECL38_FAILURE_HISTORY.json");
  check("failure_not_timeout",fail.compile.returncode===1&&fail.compile.timeout===false&&fail.compile.seconds===72.920291684&&fail.compile.declaration_index===38&&fail.compile.markers===50);
  check("no_old_native_acceptance",fail.new_object===null&&fail.replay===null&&fail.imported_audit===null&&fail.independent_declaration_acceptance===false);
  check("no_execution_or_history_rerun",req.historical_suites_rerun===false&&req.current_target_native_approval===false&&contract.enabled===false);
  const failed=checks.filter(x=>!x.pass).length;
  return {schema:1,status:failed?"FAIL_BOUNDED_CURRENT_DECLARATION38_GATE_DATA":"PASS_BOUNDED_CURRENT_DECLARATION38_GATE_DATA",check_count:checks.length,failed,checks,execution:{pure_data_only:true,controller:0,helper:0,AST:0,project:0,Lean:0,native:0,model:0,original_requests:0,refs:0,historical_suites:0}};
}

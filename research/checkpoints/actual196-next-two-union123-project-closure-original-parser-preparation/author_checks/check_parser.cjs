/* Source/contract and synthetic parser tests. No production original is consumed. */
function checkParserPreparation(files) {
  "use strict";
  const get = key => {
    if (typeof files[key] !== "string") throw Error("Missing complete input: " + key);
    return files[key];
  };
  const evaluate = source => Function("const module={exports:{}};\n" + source +
    "\nreturn module.exports;")();
  const {H,U} = evaluate(get("source/hash_runtime.cjs"));
  const parserText = get("source/native_transcript_parser.cjs");
  const P = evaluate(parserText), F = evaluate(get("source/synthetic_fixtures.cjs"));
  const staticText = get("source/STATIC_INPUTS.json"),fixed=JSON.parse(staticText);
  const contract=JSON.parse(get("source/PARSER_CONTRACT.json"));
  const checks=[],cases=[];
  const C=(name,pass,detail)=>{const row={name,pass:pass===true};
    if(detail!==undefined)row.detail=detail;checks.push(row);};
  const stable=x=>Array.isArray(x)?x.map(stable):x&&typeof x==="object"?
    Object.fromEntries(Object.keys(x).sort().map(k=>[k,stable(x[k])])):x;
  const eq=(a,b)=>JSON.stringify(stable(a))===JSON.stringify(stable(b));
  const clone=x=>JSON.parse(JSON.stringify(x));
  C("static_pin_matches_export",eq(H(staticText),P.NEXT_TWO_STATIC_PIN));
  C("static_pin_matches_contract",eq(H(staticText),contract.static_packet_pin));
  C("parser_pin_matches_contract",eq(H(parserText),contract.parser_pin));
  C("literal_complete_baseline_parser",parserText.startsWith(get("baseline/native_transcript_parser.js")));
  C("baseline_pin_matches_export",eq(H(get("baseline/native_transcript_parser.js")),P.NEXT_TWO_BASELINE_PIN));
  C("baseline_pin_matches_contract",["bytes","sha256","git_blob"].every(k=>
    H(get("baseline/native_transcript_parser.js"))[k]===contract.baseline_parser[k]));
  C("wrapper_is_exact_append",eq(H(parserText.slice(get("baseline/native_transcript_parser.js").length)),
    contract.appended_wrapper_pin));
  C("hash_module_pin",eq(H(get("source/hash_runtime.cjs")),contract.hash_runtime_pin));
  C("fixture_builder_pin",eq(H(get("source/synthetic_fixtures.cjs")),contract.synthetic_fixture_builder_pin));
  C("actual_source_is_current_100db",fixed.source_core==="100db472c581e41edc1a23532cfb64fbcde7970c" &&
    contract.current_native_source===fixed.source_core);
  C("complete_current_scope_literal",eq(fixed.scope_template,JSON.parse(get("runtime/scope.json"))));
  C("complete_current_types_literal",eq(fixed.fullTypes,JSON.parse(get("runtime/FULL_TYPE_INVENTORY.json"))));
  C("complete_current_controller_pin",eq(fixed.controller_pin,H(get("runtime/prepare_next_history_gate.py"))));
  C("complete_current_union_pin",eq(fixed.provider_union_pin,H(get("runtime/PROVIDER_UNION123.json"))));
  const union=JSON.parse(get("runtime/PROVIDER_UNION123.json"));
  const old=Object.fromEntries(union.providers.map(p=>[p.module,{bytes:p.object.bytes,sha256:p.object.sha256}]));
  C("all123_old_object_pairs",Object.keys(old).length===123&&eq(old,fixed.expectedOldObjects));
  C("source_scope_fixed_counts",fixed.scope_template.new_module_count===2&&
    fixed.scope_template.new_endpoint_count===5&&fixed.scope_template.new_native_stages===6&&
    fixed.scope_template.old_module_count===123);
  C("full_inventory_fixed_counts",fixed.fullTypes.new_module_count===2&&
    fixed.fullTypes.new_endpoint_count===5&&fixed.fullTypes.modules.length===2);
  C("prospective_only125",fixed.fixed_counts.prospective_modules===125);
  C("only_five_freeze_fields",eq(fixed.freeze_fields,
    ["status","source_commit","activation_base","root_control_review","independent_control_review"]));
  C("official_checker_unchanged_prior_static",
    fixed.expectedCheckerSha256===JSON.parse(get("historical/PARSER_INPUT_STATIC.json")).expectedCheckerSha256);
  const controller=get("runtime/prepare_next_history_gate.py");
  const stageStart=controller.indexOf("    def stage("),stageEnd=controller.indexOf("\n    def ",stageStart+1);
  const stage=controller.slice(stageStart,stageEnd<0?undefined:stageEnd+1);
  C("strict_native_stage_literal_pin",eq(H(stage),fixed.native_stage_pin));
  C("fixed_workflow_name",get("runtime/research-serotine95-next-history.yml.txt")
    .includes("name: "+fixed.expected_workflow_name+"\n"));
  for(const [role,name]of Object.entries(fixed.expected_step_names))
    C("fixed_workflow_step_"+role,get("runtime/research-serotine95-next-history.yml.txt")
      .includes("      - name: "+name+"\n"));
  for(const tm of fixed.fullTypes.modules){
    const t=fixed.scope_template.targets.find(t=>t.module===tm.module);
    C("complete_endpoint_map_"+tm.module,["full_public_types","full_expanded_types",
      "raw_public_types","raw_expanded_types"].every(k=>eq(Object.keys(tm[k]).sort(),[...t.endpoints].sort())));
    C("numeric_imported_count_"+tm.module,Number.isInteger(t.explicit_imported_types)&&
      t.explicit_imported_types===t.endpoints.length);
    C("raw_full_type_alignment_"+tm.module,t.endpoints.every(e=>
      tm.full_public_types[e]===tm.raw_public_types[e].trim()&&
      tm.full_expanded_types[e]===tm.raw_expanded_types[e].trim()&&
      tm.full_public_types[e]===tm.full_expanded_types[e]));
  }
  C("pure_parser_no_io_calls",!/\b(?:require|fetch|XMLHttpRequest|spawn|execFile|readFile|writeFile)\s*\(/.test(parserText));
  const templateResult=P.verifyNextTwoNativeTranscript(JSON.parse(get("source/ACTUAL_INPUT_TEMPLATE.json")),staticText,U);
  C("future_identity_template_fails_closed",!templateResult.transcript_valid&&
    templateResult.accepted_module_count===0&&templateResult.accepted_authority.length===0);
  const run=(name,options,expected)=>{
    const fx=F.buildSyntheticNextTwo(fixed,U,options);
    const result=P.verifyNextTwoNativeTranscript(fx.input,staticText,U);
    C(name+"_valid",result.transcript_valid,result.blockers);
    C(name+"_accepted_count",result.accepted_module_count===expected.accepted);
    C(name+"_endpoint_count",result.accepted_endpoint_count===(expected.accepted===2?5:expected.accepted));
    C(name+"_stage_count",result.native_stage_count===expected.stages);
    C(name+"_full_flag",result.full_cohort_native_acceptance===!!expected.full);
    C(name+"_ordered_partition",eq(result.partition,{
      accepted:fixed.scope_template.targets.slice(0,expected.accepted).map(t=>t.module),
      failed:expected.failed===undefined?[]:[fixed.scope_template.targets[expected.failed].module],
      incomplete_unaccepted:expected.incomplete===undefined?[]:[fixed.scope_template.targets[expected.incomplete].module],
      unattempted:(expected.unattempted||[]).map(i=>fixed.scope_template.targets[i].module)}));
    C(name+"_retained123_no_intake",result.retained_provider_count===123&&
      result.provider_retention_performed===false&&result.original_endpoint_requests===0&&
      result.artifact_requests===0&&result.opaque_body_reads===0&&result.native_processes===0);
    cases.push({name,kind:"SYNTHETIC_POSITIVE",status:result.status,
      parser_checks:result.checks_passed,accepted:result.accepted_module_count,
      stages:result.native_stage_count,synthetic_only:true});
    return {fx,result};
  };
  const full=run("complete_success",{}, {accepted:2,stages:6,full:true});
  C("full_authority_preserves_exact_records",eq(full.result.accepted,full.fx.accepted));
  C("full_authority_preserves_six_receipts",full.result.accepted_authority.reduce(
    (n,a)=>n+a.original_stage_record_bindings.length,0)===6&&
    full.result.accepted_authority.every(a=>eq(a.original_stage_record_bindings.map(d=>
      ({name:d.name,sha256:d.receipt_sha256,status:d.status})),a.accepted_record.stage_receipts)));
  C("full_authority_preserves_all_four_type_maps",full.result.accepted_authority.every(a=>
    eq(a.full_type_inventory,fixed.fullTypes.modules.find(t=>t.module===a.module))));
  C("full_authority_preserves_context_and_object",full.result.accepted_authority.every(a=>
    eq(a.object,a.accepted_record.object)&&
    a.dependency_context_sha256===a.accepted_record.dependency_context_sha256&&a.received_carrier===null));
  C("full_authority_preserves_source_audit_origins",full.result.accepted_authority.every(a=>{
    const t=fixed.scope_template.targets.find(t=>t.module===a.module);
    return a.source_origin.commit===t.source_origin_commit&&a.source_origin.path===t.source_origin_path&&
      a.source_origin.git_blob===t.source_git_blob&&a.audit_origin.commit===t.audit_origin_commit&&
      a.audit_origin.path===t.audit_origin_path&&a.audit_origin.git_blob===t.audit_git_blob;}));
  C("original_bundle_metadata_only",full.result.original_inner_bundle.member===fixed.transport_member&&
    full.result.original_inner_bundle.mode==="standalone");
  for(let failStage=0;failStage<6;failStage++)
    run("failure_"+failStage,{failStage},{accepted:failStage<3?0:1,stages:failStage+1,
      failed:failStage<3?0:1,unattempted:failStage<3?[1]:[]});
  const sorry=run("failed_stage_sorry_not_admitted",{failStage:3,failedSorry:true},
    {accepted:1,stages:4,failed:1});
  C("failed_sorry_diagnostic_only",sorry.result.failed_stage_axiom_diagnostics.length===1&&
    sorry.result.failed_stage_axiom_diagnostics[0].contains_unapproved_axioms===true&&
    sorry.result.failed_stage_axiom_diagnostics[0].accepted===false&&
    sorry.result.verified_accepted_modules.length===1);
  run("failure_before_native",{noStages:true},{accepted:0,stages:0,unattempted:[0,1]});
  run("prefix_then_interruption",{stopAfterStages:3,conclusion:"cancelled"},
    {accepted:1,stages:3,unattempted:[1]});
  run("first_incomplete_after_compile",{stopAfterStages:1,conclusion:"timed_out"},
    {accepted:0,stages:1,incomplete:0,unattempted:[1]});
  run("first_missing_admission_marker",{omitAcceptanceFor:0},
    {accepted:0,stages:3,incomplete:0,unattempted:[1]});
  run("second_missing_admission_marker",{omitAcceptanceFor:1},
    {accepted:1,stages:6,incomplete:1});
  const later=run("all_admitted_then_collection_failure",{postNativeFailure:true},
    {accepted:2,stages:6});
  C("collection_failure_is_not_full_success",later.result.all_selected_modules_admitted&&
    !later.result.full_cohort_native_acceptance&&later.result.partial_acceptance_verified);
  const marker=(input,prefix,number,fn)=>{
    const lines=input.log.split("\n");let seen=0,found=false;
    input.log=lines.map(line=>{
      const at=line.indexOf(prefix);
      if(at<0)return line;
      if(seen++!==number)return line;
      found=true;const object=JSON.parse(line.slice(at+prefix.length));
      const value=fn(object);
      return line.slice(0,at)+prefix+(typeof value==="string"?value:JSON.stringify(value));
    }).join("\n");
    if(!found)throw Error("Synthetic marker not found");
  };
  const stagePrefix="R95_HEAD117_STAGE ",acceptPrefix="R95_HEAD117_MODULE_ACCEPTED ";
  const reject=(name,mutate,options={},staticOverride)=>{
    const fx=F.buildSyntheticNextTwo(fixed,U,options);
    mutate(fx.input,fx);
    F.refreshSyntheticTerminal(fx.input,U);
    const result=P.verifyNextTwoNativeTranscript(fx.input,staticOverride||staticText,U);
    C(name+"_rejected",!result.transcript_valid&&result.checks_failed>0);
    C(name+"_zero_authority",result.accepted_module_count===0&&result.accepted_endpoint_count===0&&
      result.accepted.length===0&&result.accepted_authority.length===0&&
      result.verified_accepted_modules.length===0);
    C(name+"_not_promoted",!result.full_cohort_native_acceptance&&
      !result.partial_acceptance_verified&&result.partition===null);
    cases.push({name,kind:"SYNTHETIC_REJECT",blockers:result.blockers,synthetic_only:true});
  };
  reject("changed_static_packet",()=>{}, {},staticText+" ");
  reject("wrong_actual_run",i=>{i.identity.run_id++;});
  reject("wrong_actual_job",i=>{i.identity.job_id++;});
  reject("wrong_actual_attempt",i=>{i.identity.run_attempt++;});
  reject("wrong_activation_head",i=>{i.identity.head="f".repeat(40);});
  reject("wrong_scope_source",i=>{i.scope.source_commit="f".repeat(40);});
  reject("cohort_expansion",i=>{i.scope.new_module_count=3;});
  reject("old_pool_count_change",i=>{i.scope.old_module_count=124;});
  reject("target_source_rebinding",i=>{i.scope.targets[0].source_sha256="f".repeat(64);});
  reject("missing_control_origin",i=>{i.scope.independent_control_review=null;});
  reject("nonterminal_metadata",i=>{i.originalMetadata.job.status="in_progress";});
  reject("wrong_workflow",i=>{i.originalMetadata.run.path=".github/workflows/other.yml";});
  reject("restoration_not_passed",i=>{i.originalMetadata.job.steps[1].conclusion="failure";});
  reject("missing_original_bundle",i=>{i.log=i.log.split("\n").filter(l=>!l.includes("R95_HEAD117_BUNDLE ")).join("\n");});
  reject("duplicate_original_bundle",i=>{i.log+=i.log.split("\n").find(l=>l.includes("R95_HEAD117_BUNDLE "))+"\n";});
  reject("malformed_bundle",i=>{i.log=i.log.replace("R95_HEAD117_BUNDLE {","R95_HEAD117_BUNDLE {bad");});
  reject("accepted_sorry_axiom",i=>marker(i,acceptPrefix,0,a=>{
    a.observed_axioms[a.endpoints[0]]=["sorryAx"];return a;}));
  reject("passed_compile_sorry_axiom",i=>{i.log=i.log.replace(
    "depends on axioms: [Classical.choice, Quot.sound, propext]","depends on axioms: [sorryAx]");});
  reject("wrong_receipt_hash",i=>marker(i,acceptPrefix,0,a=>{a.stage_receipts[0].sha256="f".repeat(64);return a;}));
  reject("accepted_object_substitution",i=>marker(i,acceptPrefix,0,a=>{a.object.sha256="f".repeat(64);return a;}));
  reject("source_after_substitution",i=>marker(i,stagePrefix,0,s=>{
    s.source_hashes_after[s.module]="f".repeat(64);return s;}));
  reject("old_dependency_substitution",i=>marker(i,stagePrefix,0,s=>{
    const key=Object.keys(s.direct_dependency_bindings)[0];s.direct_dependency_bindings[key].sha256="f".repeat(64);return s;}));
  reject("relaxed_warning_flag",i=>marker(i,stagePrefix,0,s=>{
    s.command=s.command.filter(v=>v!=="-DwarningAsError=true");return s;}));
  reject("warning_on_pass",i=>marker(i,stagePrefix,0,s=>{s.warning_seen=true;return s;}));
  reject("wrong_replay_command",i=>marker(i,stagePrefix,1,s=>{s.command[0]="/synthetic/fake-checker";return s;}));
  reject("replay_wrong_object",i=>marker(i,stagePrefix,1,s=>{
    s.object_hashes_after[s.module].sha256="f".repeat(64);return s;}));
  reject("duplicate_stage",i=>{const line=i.log.split("\n").find(l=>l.includes(stagePrefix));i.log=i.log.replace(line,line+"\n"+line);});
  reject("duplicate_acceptance",i=>{const line=i.log.split("\n").find(l=>l.includes(acceptPrefix));i.log=i.log.replace(line,line+"\n"+line);});
  reject("nonprefix_acceptance",i=>marker(i,acceptPrefix,0,a=>{
    a.module=fixed.scope_template.targets[1].module;return a;}));
  reject("duplicate_json_key",i=>marker(i,stagePrefix,0,s=>
    '{"name":"01-compile",'+JSON.stringify(s).slice(1)));
  reject("malformed_stage_json",i=>{i.log=i.log.replace(stagePrefix+"{",stagePrefix+"{broken");});
  reject("later_success_cannot_repair_failure",(i)=>{
    const complete=F.buildSyntheticNextTwo(fixed,U,{}).input.log;
    i.log=i.log.split("\n").filter(l=>!l.includes("R95_HEAD117_BUNDLE ")).join("\n")+"\n"+complete;
  },{failStage:0});
  // Authority-pin tests must change the supplied pin after the final fixture refresh.
  for(const [name,mutate]of[
    ["terminal_bytes",i=>{i.terminalPin.bytes++;}],
    ["terminal_sha",i=>{i.terminalPin.sha256="f".repeat(64);}],
    ["terminal_git_blob",i=>{i.terminalOrigin.git_blob="f".repeat(40);}],
    ["terminal_commit",i=>{i.terminalCommit.sha="f".repeat(40);}],
    ["terminal_tree",i=>{i.terminalCommit.tree.sha="f".repeat(40);}],
    ["unsafe_terminal_path",i=>{i.terminalOrigin.path="../ORIGINAL.log";}]
  ]){
    const i=F.buildSyntheticNextTwo(fixed,U,{}).input;mutate(i);
    const r=P.verifyNextTwoNativeTranscript(i,staticText,U);
    C(name+"_rejected",!r.transcript_valid&&r.checks_failed>0);
    C(name+"_zero_authority",r.accepted_module_count===0&&r.accepted_authority.length===0);
    cases.push({name,kind:"SYNTHETIC_REJECT",blockers:r.blockers,synthetic_only:true});
  }
  // Preserve Python's original 0.0 token in the stage hash; do not coerce it to 0.
  const float=F.buildSyntheticNextTwo(fixed,U,{});
  const receipt=clone(float.stageRecords[0]);delete receipt.name;receipt.elapsed_seconds=0;
  const pythonReceipt=F.syntheticPythonJSON(receipt).replace('"elapsed_seconds": 0,','"elapsed_seconds": 0.0,')+"\n";
  marker(float.input,stagePrefix,0,s=>{s.elapsed_seconds=0;return JSON.stringify(s)
    .replace('"elapsed_seconds":0,','"elapsed_seconds":0.0,');});
  marker(float.input,acceptPrefix,0,a=>{
    a.stage_receipts[0].sha256=U.sha256(U.utf8encode(pythonReceipt));return a;});
  F.refreshSyntheticTerminal(float.input,U);
  const floatResult=P.verifyNextTwoNativeTranscript(float.input,staticText,U);
  C("original_float_token_preserved",floatResult.transcript_valid&&floatResult.accepted_module_count===2,
    floatResult.blockers);
  float.input.log=float.input.log.replace('"elapsed_seconds":0.0,','"elapsed_seconds":0,');
  F.refreshSyntheticTerminal(float.input,U);
  const coerced=P.verifyNextTwoNativeTranscript(float.input,staticText,U);
  C("numeric_token_coercion_invalidates_receipt",!coerced.transcript_valid&&coerced.accepted_module_count===0);
  const unicode=F.buildSyntheticNextTwo(fixed,U,{});
  unicode.input.log="SYNTHETIC UTF-8 λ boundary\n"+unicode.input.log;
  F.refreshSyntheticTerminal(unicode.input,U);
  const unicodeResult=P.verifyNextTwoNativeTranscript(unicode.input,staticText,U);
  C("whole_utf8_bytes_and_git_pin",unicodeResult.transcript_valid&&
    unicodeResult.terminal_log_pin.bytes===U.utf8encode(unicode.input.log).length);

  const adaptation=JSON.parse(get("source/PARSER_ADAPTATION.json"));
  const priorStatic=JSON.parse(get("previous/STATIC_INPUTS.json"));
  C("retry_native_source_is_actual100db",adaptation.current_native_source===fixed.source_core&&fixed.source_core==="100db472c581e41edc1a23532cfb64fbcde7970c");
  C("exact_two_parser_frames",adaptation.parser_frames.length===2);
  C("exact_three_static_fields",adaptation.static_frames.length===3&&
    eq(adaptation.static_frames.map(x=>x.path.join(".")).sort(),["source_core","controller_pin.sha256","controller_pin.git_blob"].sort()));
  function patchJSON(input,frames,inverse=false){const result=clone(input);for(const fr of inverse?[...frames].reverse():frames){let at=result;for(const k of fr.path.slice(0,-1))at=at[k];const key=fr.path.at(-1),from=inverse?"after":"before",to=inverse?"before":"after";
    if(Object.hasOwn(at,key)!==fr[from+"_exists"]||(fr[from+"_exists"]&&!eq(at[key],fr[from])))throw Error("Exact adaptation JSON precondition");
    if(fr[to+"_exists"])at[key]=clone(fr[to]);else delete at[key];}return result;}
  for(const pair of adaptation.pairs){const before=get("previous/"+pair.file),after=get("source/"+pair.file);
    C("retry_before_pin_"+pair.file,eq(H(before),pair.before_pin));
    C("retry_after_pin_"+pair.file,eq(H(after),pair.after_pin));
    if(pair.kind==="unique-text-frames"){let a=before,b=after;for(const fr of pair.frames){C("retry_unique_before_"+pair.file,a.split(fr.before).length===2);a=a.replace(fr.before,fr.after);}for(const fr of [...pair.frames].reverse()){C("retry_unique_after_"+pair.file,b.split(fr.after).length===2);b=b.replace(fr.after,fr.before);}C("retry_whole_forward_"+pair.file,a===after);C("retry_whole_inverse_"+pair.file,b===before);}
    if(pair.kind==="json-frames"){C("retry_json_forward_"+pair.file,JSON.stringify(patchJSON(JSON.parse(before),pair.frames),null,2)+"\n"===after);C("retry_json_inverse_"+pair.file,JSON.stringify(patchJSON(JSON.parse(after),pair.frames,true),null,2)+"\n"===before);}
  }
  for(const r of adaptation.literal_files)C("retry_literal_"+r.file,eq(H(get("source/"+r.file)),{bytes:r.bytes,sha256:r.sha256,git_blob:r.git_blob}));
  C("unchanged_full_scope_and_type_inventory",eq(fixed.scope_template,priorStatic.scope_template)&&eq(fixed.fullTypes,priorStatic.fullTypes));
  C("unchanged_all123_provider_pairs",eq(fixed.expectedOldObjects,priorStatic.expectedOldObjects)&&eq(fixed.provider_union_pin,priorStatic.provider_union_pin));
  C("unchanged_strict_stage_and_checker",eq(fixed.native_stage_pin,priorStatic.native_stage_pin)&&fixed.expectedCheckerSha256===priorStatic.expectedCheckerSha256);
  C("prior_packet_latches_closed",contract.prior_parser_packet.closed_original_run===52245628387&&contract.prior_parser_packet.log_requests_closed===1&&contract.prior_parser_packet.formal_parser_invocations_closed===1&&contract.prior_parser_packet.archive_requests===0);
  reject("closed_prior_static_packet",()=>{},{},get("previous/STATIC_INPUTS.json"));
  reject("closed_prior_native_source_scope",i=>{i.scope.source_commit="72a5bd1a804d6eedb71deb38bef8d5dbe212c75e";});
  const oldParser=evaluate(get("previous/native_transcript_parser.cjs"));
  const newSynthetic=F.buildSyntheticNextTwo(fixed,U,{});
  const oldRejectsCurrent=oldParser.verifyNextTwoNativeTranscript(newSynthetic.input,staticText,U);
  C("closed_old_parser_rejects_current_static",!oldRejectsCurrent.transcript_valid&&oldRejectsCurrent.accepted_module_count===0);
  cases.push({name:"closed_old_parser_rejects_current_static",kind:"SYNTHETIC_REJECT",blockers:oldRejectsCurrent.blockers,synthetic_only:true});

  const fails=checks.filter(c=>!c.pass);
  return {schema:"p196-next-two-union123-parser-author-checks-v1",
    status:fails.length?"SYNTHETIC_AUTHOR_CHECKS_FAILED":"SYNTHETIC_AUTHOR_CHECKS_PASS",
    checks_passed:checks.length-fails.length,checks_failed:fails.length,checks,cases,
    source_core:"4fd03796875c636065c8ba3cea48ef7b264479c3",
    current_native_source:fixed.source_core,
    all_execution_inputs:"SYNTHETIC FIXTURES ONLY; no actual or old original transcript",
    actual_original_invocations:0,original_requests:0,archive_requests:0,
    opaque_body_reads:0,native_processes:0,ref_mutations:0};
}
module.exports={checkParserPreparation};

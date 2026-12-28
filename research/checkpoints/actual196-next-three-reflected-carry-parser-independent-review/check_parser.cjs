"use strict";
function checkParserReview(input,H) {
  const checks=[];
  const check=(name,pass,detail)=>{const row={name,pass:pass===true};if(detail!==undefined)row.detail=detail;checks.push(row);};
  const canon=x=>x===null||typeof x!=="object"?JSON.stringify(x):Array.isArray(x)?"["+x.map(canon).join(",")+"]":"{"+Object.keys(x).sort().map(k=>JSON.stringify(k)+":"+canon(x[k])).join(",")+"}";
  const eq=(a,b)=>canon(a)===canon(b);
  const pin=x=>({bytes:x.bytes,sha256:x.sha256,git_blob:x.git_blob});
  const refs=Object.fromEntries(input.references.map(r=>[r.role,r]));
  const text=r=>refs[r].content, json=r=>JSON.parse(text(r));
  const C=input.constants;
  check("unique_complete_reference_roles",Object.keys(refs).length===input.references.length);
  for(const ref of input.references){
    check("whole_reference_pin:"+ref.role,eq(H(ref.content),pin(ref)));
    check("immutable_reference_origin:"+ref.role,/^[0-9a-f]{40}$/.test(ref.commit)&&typeof ref.path==="string"&&ref.path.startsWith("research/checkpoints/")&&!ref.path.split("/").includes(".."));
  }
  const parser=text("current:native_transcript_parser.cjs"),old=text("baseline:parser");
  const delta=json("current:PARSER_DELTA.json"),S=json("current:STATIC_INPUTS.json"),oldS=json("baseline:static");
  const A=json("current:binding/API_BINDINGS.json"),A0=json("current:API_BINDINGS.json");
  const contract=json("current:binding/PARSER_CONTRACT.json"),contract0=json("current:PARSER_CONTRACT.json");
  const binding=json("current:ACTUAL_PARSER_BINDING.json");
  const prior=json("baseline:genuine"),runtimeBinding=json("runtime:binding/ACTUAL_SOURCE_BINDING.json");
  const scope=json("runtime:scope.json"),types=json("runtime:FULL_TYPE_INVENTORY.json"),union=json("runtime:PROVIDER_UNION126.json");
  const cache=json("runtime:ORIGIN_CACHE_BINDING.json"),controller=text("runtime:prepare_next_history_gate.py");
  const workflow=text("runtime:research-serotine95-next-history.yml.txt"),template=json("current:ACTUAL_INPUT_TEMPLATE.json");
  check("exact_three_parser_frames",delta.parser_frames.length===3&&eq(delta.parser_frames.map(f=>f.id),["retry-wrapper-identification","current-complete-static-pin","fixed-repaired-runtime"]));
  const apply=(source,frames,reverse)=>{
    let result=source;const ordered=reverse?[...frames].reverse():frames;
    for(const f of ordered){const from=reverse?f.after:f.before,to=reverse?f.before:f.after;
      const hits=result.split(from).length-1;
      check((reverse?"inverse":"forward")+"_frame_count:"+f.id,hits===f.count&&f.count===1);
      result=result.split(from).join(to);
    }return result;
  };
  check("complete_parser_forward",apply(old,delta.parser_frames,false)===parser);
  check("complete_parser_inverse",apply(parser,delta.parser_frames,true)===old);
  check("exact_parser_size_delta",H(parser).bytes-H(old).bytes===22);
  check("current_parser_pin",eq(H(parser),delta.current_parser_pin));
  check("current_static_pin",eq(H(text("current:STATIC_INPUTS.json")),delta.current_static_pin));
  check("baseline_parser_pin",eq(pin(refs["baseline:parser"]),pin(delta.baseline_parser)));
  check("baseline_static_pin",eq(pin(refs["baseline:static"]),pin(delta.baseline_static)));
  const generic=parser.slice(0,25151);
  check("literal_generic_complete_prefix",generic===old.slice(0,25151));
  check("generic_all_three_pins",eq(H(generic),delta.generic_prefix_pin)&&eq(H(generic),binding.generic_prefix_pin)&&eq(H(generic),contract.generic_prefix_pin));
  check("generic_exact_known_authority",eq(H(generic),{bytes:25151,sha256:"5bf976e42cf9ede69ad4d98a908ea1a163a062224d9beb86c333e3cd314159e5",git_blob:"30c6a501955854458c77529902222c84b7fa877c"}));
  check("generic_support_function_inventory",eq([...parser.matchAll(/^function\s+([A-Za-z_]\w*)\(/gm)].map(m=>m[1]),["nativeTranscriptSupport","nativeTranscriptSetup","nativeTranscriptStage","nativeTranscriptAccept","verifyNativeTranscript","verifyNextThreeFifteenFourNativeTranscript"]));
  for(const path of ["hash_runtime.cjs","run_parser.mjs","ACTUAL_INPUT_TEMPLATE.json"])check("literal_support:"+path,text("current:"+path)===text("baseline:"+path));
  check("exact_static_property_frames",eq(delta.static_json_frames.map(f=>f.path),["/source_core","/controller_pin","/scope_template"]));
  const applyStatic=(start,reverse)=>{const out=JSON.parse(JSON.stringify(start));
    for(const f of delta.static_json_frames){const key=f.path.slice(1);check((reverse?"inverse":"forward")+"_static_preimage:"+key,eq(out[key],reverse?f.after:f.before));out[key]=reverse?f.before:f.after;}return out;};
  const forward=applyStatic(oldS,false),inverse=applyStatic(S,true);
  check("whole_static_forward_object",eq(forward,S));check("whole_static_inverse_object",eq(inverse,oldS));
  check("whole_static_forward_serialization",JSON.stringify(forward,null,2)+"\n"===text("current:STATIC_INPUTS.json"));
  check("whole_static_inverse_serialization",JSON.stringify(inverse,null,2)+"\n"===text("baseline:static"));
  check("static_top_level_keys_preserved",eq(Object.keys(S).sort(),Object.keys(oldS).sort()));
  for(const key of Object.keys(S).filter(k=>!["source_core","controller_pin","scope_template"].includes(k)))check("literal_static_field:"+key,eq(S[key],oldS[key]));
  const counts={modules:3,endpoints:7,native_stages:9,retained_providers:126,prospective_modules:129};
  for(const [label,obj] of [["static",S],["contract",contract],["api",A],["binding",binding]])check("current_fixed_counts:"+label,eq(obj.fixed_counts,counts));
  check("actual_runtime_source",S.source_core===C.runtime&&contract.current_native_source===C.runtime&&A.runtime_source.commit===C.runtime&&binding.runtime_source.commit===C.runtime);
  check("actual_runtime_binding",contract.current_native_binding===C.runtime_binding&&A.runtime_binding.commit===C.runtime_binding&&binding.runtime_binding.commit===C.runtime_binding);
  check("whole_current_controller_pin",eq(S.controller_pin,H(controller)));
  check("whole_current_scope_exact",eq(S.scope_template,scope));
  check("scope_actual_prepared_status",scope.status==="PREPARED_CURRENT_CONTROLS_PENDING");
  check("scope_unfrozen_actual_fields",scope.source_commit===null&&scope.activation_base===null&&scope.root_control_review===null&&scope.independent_control_review===null);
  check("scope_fixed_counts",scope.new_module_count===3&&scope.new_endpoint_count===7&&scope.new_native_stages===9&&scope.old_module_count===126);
  check("scope_old_proofs_not_scheduled",scope.old_builds===0&&scope.old_replays===0&&scope.new_tool_builds===0&&scope.new_trace_files===0&&scope.new_ledger_entries===0&&scope.canonical_verifier_invoked===false);
  check("scope_no_pending_provider_append",scope.provider_append_required===false&&scope.provider_pool_decision_pending===false&&scope.pending126_dependencies.length===0);
  check("separate_task33_and_task42_excluded",scope.task33_selected_or_imported===false&&scope.task42_selected_or_imported===false&&scope.task42_acceptance_separate===true);
  check("exact_five_freeze_fields",eq(S.freeze_fields,["status","source_commit","activation_base","root_control_review","independent_control_review"]));
  check("complete_actual_data_binding",eq(scope.actual_data_binding,cache));
  check("actual_data_count_and_origin",cache.address_count===542&&cache.original_api_commit_count===134&&cache.opaque_member_count===48&&cache.snapshot_commit==="7dca06b389990f66f771c98d2bf56c413d3bad0a");
  check("current_target_descriptor_all_bindings",binding.target_descriptor_sha256===runtimeBinding.target_descriptor_sha256&&contract.target_descriptor_sha256===runtimeBinding.target_descriptor_sha256&&delta.target_descriptor_sha256===runtimeBinding.target_descriptor_sha256&&controller.includes('TARGET_DESCRIPTOR_SHA="'+runtimeBinding.target_descriptor_sha256+'"'));
  check("other_two_targets_literal",eq(scope.targets.slice(1),oldS.scope_template.targets.slice(1)));
  const currentFirst=scope.targets[0],oldFirst=oldS.scope_template.targets[0];
  check("first_target_exact_repaired_source",currentFirst.source_origin_commit==="7182dcd1ab6e36be04c38455d69b1af4a08c69b0"&&currentFirst.source_bytes===22200&&currentFirst.source_git_blob==="cfda8c4617ba3db7a2cfe2d8d0fac5c5ad02f256"&&currentFirst.source_sha256==="39f10a6fb12dc61022052ad8c1566aabe1e2615f22df7b98a5777ce220cefeb5");
  check("first_target_current_distinct_genuine",currentFirst.original_source_review.commit==="648308d8bf57f4763e562c8bb51da1c97eae6549"&&currentFirst.source_review_final==="bf685295fbc4809bd94edde271d33a66e979f52f"&&currentFirst.original_source_review.git_blob==="1305d53e5a61ded30770d8b63755900cc4f2d3c7");
  for(const key of ["audit_origin_commit","audit_origin_path","audit_path","audit_bytes","audit_sha256","audit_git_blob","endpoints","imports","argument_order","explicit_argument_counts"])check("literal_first_target_api_audit:"+key,eq(currentFirst[key],oldFirst[key]));
  check("whole_full_type_inventory_runtime",eq(S.fullTypes,types));
  check("whole_full_type_inventory_api",eq(A.full_type_inventory,types));
  check("whole_full_type_inventory_prior",eq(S.fullTypes,oldS.fullTypes));
  check("complete_three_module_seven_endpoint_order",types.modules.length===3&&types.new_module_count===3&&types.new_endpoint_count===7&&eq(types.modules.map(t=>t.module),scope.targets.map(t=>t.module)));
  const expectedBytes=[[947,1165,1902],[197,211,222],[1924]], expectedCalls=[[9,9,9],[7,8,9],[9]];
  for(let i=0;i<types.modules.length;i++){const tm=types.modules[i],target=scope.targets[i];check("target_type_order:"+i,eq(tm.endpoints,target.endpoints));
    for(const role of ["full_public_types","full_expanded_types","raw_public_types","raw_expanded_types"])check("complete_map:"+i+":"+role,eq(Object.keys(tm[role]).sort(),[...tm.endpoints].sort()));
    for(let j=0;j<tm.endpoints.length;j++){const e=tm.endpoints[j];check("full_type_equality:"+e,tm.raw_public_types[e]===tm.raw_expanded_types[e]&&tm.full_public_types[e]===tm.raw_public_types[e].trim()&&tm.full_expanded_types[e]===tm.raw_expanded_types[e].trim());
      check("raw_type_exact_bytes:"+e,H(tm.raw_public_types[e]).bytes===expectedBytes[i][j]);
      check("complete_callers:"+e,tm.explicit_argument_counts[e]===expectedCalls[i][j]&&tm.argument_order[e].length===expectedCalls[i][j]&&eq(tm.argument_order[e],target.argument_order[e]));
    }
  }
  check("union126_whole_pin",eq(S.provider_union_pin,H(text("runtime:PROVIDER_UNION126.json"))));
  check("union126_count",union.provider_count===126&&union.providers.length===126&&Object.keys(S.expectedOldObjects).length===126);
  check("union126_object_names",eq(Object.keys(S.expectedOldObjects).sort(),union.providers.map(p=>p.module).sort()));
  for(const row of union.providers)check("retained_object:"+row.module,eq(S.expectedOldObjects[row.module],{bytes:row.object.bytes,sha256:row.object.sha256}));
  check("old_objects_not_selected",scope.targets.every(t=>!Object.hasOwn(S.expectedOldObjects,t.module)));
  const stage=controller.slice(controller.indexOf("    def stage("),controller.indexOf("    def execute("));
  check("strict_stage_exact_current_body",eq(H(stage),S.native_stage_pin)&&H(stage).bytes===5290);
  check("official_checker_literal",S.expectedCheckerSha256==="4265f596843b1f2e9cce8bcd0a3d2015f1f6dbe4ef578b40fc6489317e2eabf9"&&S.expectedCheckerSha256===oldS.expectedCheckerSha256);
  check("workflow_name_literal",workflow.split("\n")[0]==="name: "+S.expected_workflow_name);
  check("workflow_job_literal",workflow.includes("\n  "+S.expected_job_name+":\n"));
  for(const [role,name]of Object.entries(S.expected_step_names))check("workflow_step:"+role,workflow.includes("      - name: "+name+"\n"));
  check("workflow_path_fixed",S.expected_workflow_path===".github/workflows/research-serotine95-next-history.yml");
  check("bounded_log_and_markers",eq(S.parser_limits,{max_log_bytes:33554432,max_marker_bytes:1048576}));
  check("actual_input_null_log_and_scope",template.log===null&&template.scope===null&&template.originalMetadata.run===null&&template.originalMetadata.job===null);
  check("actual_input_null_identity",Object.values(template.identity).every(x=>x===null));
  check("terminal_pin_exact_two_fields",eq(Object.keys(template.terminalPin).sort(),["bytes","sha256"]));
  check("terminal_git_origin_separate",eq(Object.keys(template.terminalOrigin).sort(),["bytes","commit","git_blob","path","sha256","tree"])&&template.terminalCommit.sha===null&&template.terminalCommit.tree.sha===null);
  check("api_complete_template",eq(A.complete_input_template,template));
  check("api_exports_preserved",eq(A.exports,["verifyNextThreeFifteenFourNativeTranscript","NEXT_THREE_FIFTEEN_FOUR_STATIC_PIN","NEXT_THREE_FIFTEEN_FOUR_BASELINE_PIN"]));
  check("api_signature_preserved",A.signature==="verifyNextThreeFifteenFourNativeTranscript(input, staticText, U)"&&parser.includes("function "+A.signature+" {"));
  check("api_input_schema_preserved",A.input_schema===template.schema&&A.input_schema===prior.input_schema);
  check("api_result_schema_preserved",A.result_schema===prior.result_schema&&parser.includes('schema:"'+A.result_schema+'"'));
  check("api_static_schema_preserved",A.static_schema===S.schema&&parser.includes('fixed.schema === "'+S.schema+'"'));
  check("module_exports_literal",parser.slice(parser.lastIndexOf("module.exports ="))===old.slice(old.lastIndexOf("module.exports =")));
  check("bound_source_identity",binding.source_commit===C.core&&A.source_commit===C.core&&contract.current_parser_source_commit===C.core);
  check("bound_sources_no_pending_identity",binding.binding_pending===false&&A.source_binding_pending===false&&contract.current_parser_binding_pending===false);
  for(const [name,origin,role]of [["parser",binding.source_origin,"current:native_transcript_parser.cjs"],["static",binding.static_origin,"current:STATIC_INPUTS.json"]]){
    check("exact_actual_origin:"+name,origin.commit===C.core&&origin.path===C.prefix+"/"+(name==="parser"?"native_transcript_parser.cjs":"STATIC_INPUTS.json")&&eq(pin(origin),pin(refs[role])));
  }
  check("api_origins_match_binding",eq(A.source_origin,binding.source_origin)&&eq(A.static_origin,binding.static_origin));
  check("contract_origins_match_binding",eq(contract.current_parser_source_origin,binding.source_origin)&&eq(contract.current_static_origin,binding.static_origin));
  check("api_source_paths_match",A.source_path===binding.source_origin.path&&A.static_path===binding.static_origin.path);
  for(const [path,entry]of Object.entries(binding.source_files))check("source_file_binding:"+path,eq(pin(entry),pin(refs["current:"+path])));
  check("source_status_no_acceptance",contract.acceptance_claimed===false&&contract.activation_ready===false&&contract.independent_approval===false&&contract.peer_review_required===true);
  check("zero_parser_or_synthetic_author_invocations",contract.current_actual_original_invocations===0&&contract.current_synthetic_parser_invocations===0&&binding.actual_parser_invocations===0&&binding.synthetic_parser_invocations===0);
  check("zero_old_transcript_or_suite_replay",contract.previous_original_logs_read_or_reparsed===false&&contract.old_synthetic_suites_replayed===false&&Object.values(binding.operations).every(x=>x===0));
  check("prior_genuine_exact_source_and_status",prior.schema==="p196-independent-original-parser-source-review-v1"&&prior.status==="SOURCE_REVIEW_PASS_ACTUAL_INPUT_PENDING"&&prior.source_commit===delta.baseline_parser.commit&&prior.independent===true);
  check("prior_genuine_pin",eq(pin(refs["baseline:genuine"]),pin(contract.prior_parser_genuine))&&contract.prior_parser_genuine.rerun===false);
  check("api_runtime_complete_controller_and_scope_pins",eq(A.runtime_source.controller,H(controller))&&eq(A.runtime_source.scope,H(text("runtime:scope.json"))));
  check("binding_runtime_complete_controller_and_scope_pins",eq(binding.runtime_source.controller,H(controller))&&eq(binding.runtime_source.scope,H(text("runtime:scope.json"))));
  check("binding_runtime_complete_types_union_workflow_pins",eq(binding.runtime_source.full_types,H(text("runtime:FULL_TYPE_INVENTORY.json")))&&eq(binding.runtime_source.provider_union,H(text("runtime:PROVIDER_UNION126.json")))&&eq(binding.runtime_source.workflow,H(workflow)));
  check("binding_runtime_identity_complete_pin",eq(binding.runtime_binding.identity,H(text("runtime:binding/ACTUAL_SOURCE_BINDING.json"))));
  check("binding_runtime_contract_pin_matches_actual_identity",eq(binding.runtime_binding.contract,pin(runtimeBinding.bound_contract))&&eq(A.runtime_binding.contract,binding.runtime_binding.contract));
  const semantic=[
    ["duplicate_and_unsafe_json_rejected",'if(seen.has(k))throw Error("Duplicate JSON key: "+k)','if(!Number.isFinite(out)||(!/[.eE]/.test(m[0])&&!Number.isSafeInteger(out)))throw Error("Unsafe JSON number")'],
    ["python_original_numeric_tokens",'numbers[path]=m[0]','if(!(path in numbers))throw Error("Missing original number token")'],
    ["bounded_depth",'if(depth>64)throw Error("Record nesting exceeds 64")'],
    ["standard_axioms_only",'const allowed=["Classical.choice","Quot.sound","propext"]','C(tag+"_only_standard_axioms",ax.allowed)'],
    ["ordered_failure_boundary",'C(tag+"_not_after_failure",!S.explicitFailure)','C(tag+"_prior_module_accepted",!!S.acceptedMap[S.targets[expected.index-2].module])'],
    ["strict_command",'const flags=["-j1","-DautoImplicit=false","-DElab.async=false","-DwarningAsError=true"]','C(tag+"_exact_strict_command",eq(s.command,cmd))'],
    ["same_object_stages",'C(tag+"_same_object",eq(after,S.expectedObjects)&&binding(after[expected.module]))','C(tag+"_same_accepted_object"'],
    ["same_three_pass_stages",'C(tag+"_exact_three_pass_stages"','s.kind===["compile","replay","audit"][i]&&s.status==="PASS"'],
    ["same_receipt_and_context",'C(tag+"_three_original_receipt_hashes"','C(tag+"_same_dependency_context"'],
    ["failure_axioms_diagnostic_only",'S.failedAxiomDiagnostics.push','contains_unapproved_axioms:!ax.allowed,accepted:false'],
    ["all_errors_fail_closed",'const verifiedNames = valid ? base.verified_accepted_modules : []','const accepted = valid ? base.accepted.filter(row => verifiedNames.includes(row.module)) : []'],
    ["full_vs_partial_prefix",'partial_acceptance_verified:valid && accepted.length > 0 && !full','partition:valid ? base.partition : null'],
    ["exact_terminal_pair",'H.eq(input.terminalPin,\n      {bytes:terminal.bytes,sha256:terminal.sha256})'],
    ["complete_saved_origin",'check("saved_original_complete_origin"','suppliedCommit.tree.sha === suppliedOrigin?.tree'],
    ["actual_complete_metadata",'C("original_metadata_completed"','M.run?.status==="completed"&&M.job?.status==="completed"'],
    ["five_field_freeze_only",'check("only_five_activation_fields_changed"','H.eq(stripFreeze(scope), stripFreeze(fixed.scope_template))'],
    ["distinct_actual_control_origins",'check("actual_current_control_origins"','scope.root_control_review.path !== scope.independent_control_review.path'],
    ["preflight_before_native",'check("native_events_require_completed_preflight_and_restoration"','nativeLines.length === 0 || (cleanStep(preflight) && cleanStep(prepare))'],
    ["inner_bundle_exact_pin_shape",'H.eq(H.keys(value), ["bytes","mode","sha256"])','bundle = {member:fixed.transport_member, ...value}'],
    ["native_result_not_custody",'received_carrier:null','provider_retention_performed:false'],
    ["pure_parser_external_latch",'one_shot_assurance:"Root owns the external original-acquisition/parser latch.','actual_original_invocation_claimed_by_this_source:false']
  ];
  for(const [name,...fragments]of semantic)check("preserved_semantic_guard:"+name,fragments.every(f=>parser.includes(f)));
  check("current_parser_no_io_require_eval",!/\b(?:require|fetch|eval|XMLHttpRequest|child_process)\s*\(/.test(parser));
  check("runner_separate_saved_original",text("current:run_parser.mjs").includes('if (input.log !== null && input.log !== undefined) throw Error')&&text("current:run_parser.mjs").includes('input.log = decode(args[1]);'));
  check("runner_exclusive_output",text("current:run_parser.mjs").includes('flag:"wx"'));
  const meta=input.metadata;
  for(const name of ["core","binding","runtime"]){const m=meta[name],parts=(name==="runtime"?C.runtime_prefix:C.prefix).split("/");let sha=m.commit.tree.sha;
    check("actual_metadata_not_truncated:"+name,m.tree.truncated===false);
    check("actual_path_chain_length:"+name,m.chain.length===parts.length);
    for(let i=0;i<m.chain.length;i++){const e=m.chain[i];check("actual_path_chain:"+name+":"+i,e.parent_tree===sha&&e.path===parts[i]&&e.type==="tree"&&e.mode==="040000");sha=e.sha;}
    check("actual_path_subtree:"+name,sha===m.subtree&&m.tree.sha===m.subtree);
  }
  check("actual_core_tree_and_parent",meta.core.commit.sha===C.core&&meta.core.commit.tree.sha==="dae68d1c138cf2224bde223e20fa7fa1381778ff"&&eq(meta.core.commit.parents.map(p=>p.sha),[C.runtime_binding]));
  check("actual_binding_tree_and_parent",meta.binding.commit.sha===C.binding&&eq(meta.binding.commit.parents.map(p=>p.sha),[C.core]));
  check("source_binding_actual_tree",binding.source_tree===meta.core.commit.tree.sha&&binding.source_actual_commit.sha===C.core);
  const coreLeaves=meta.core.tree.tree.filter(e=>e.type==="blob"),boundLeaves=meta.binding.tree.tree.filter(e=>e.type==="blob");
  check("actual_nine_core_files",coreLeaves.length===9&&eq(coreLeaves.map(e=>e.path).sort(),Object.keys(binding.source_files).sort()));
  for(const e of coreLeaves)check("actual_core_leaf:"+e.path,e.mode==="100644"&&e.size===refs["current:"+e.path].bytes&&e.sha===refs["current:"+e.path].git_blob);
  check("binding_only_three_additions",boundLeaves.length===12&&eq(boundLeaves.filter(e=>!coreLeaves.some(x=>x.path===e.path)).map(e=>e.path).sort(),["ACTUAL_PARSER_BINDING.json","binding/API_BINDINGS.json","binding/PARSER_CONTRACT.json"]));
  for(const e of boundLeaves)check("actual_bound_leaf:"+e.path,e.mode==="100644"&&e.size===refs["current:"+e.path].bytes&&e.sha===refs["current:"+e.path].git_blob);
  check("core_nine_leaves_preserved_in_binding",coreLeaves.every(e=>boundLeaves.some(x=>x.path===e.path&&x.sha===e.sha&&x.size===e.size&&x.mode===e.mode)));
  check("runtime_actual_commit",meta.runtime.commit.sha===C.runtime&&meta.runtime.commit.tree.sha==="10bd2121d43e067d4ef57389ee678995de9a3c24");
  for(const r of input.references.filter(r=>r.commit===C.runtime&&r.path.startsWith(C.runtime_prefix+"/"))){const path=r.path.slice(C.runtime_prefix.length+1),leaf=meta.runtime.tree.tree.find(e=>e.path===path);check("runtime_actual_leaf:"+path,!!leaf&&leaf.type==="blob"&&leaf.mode==="100644"&&leaf.size===r.bytes&&leaf.sha===r.git_blob);}
  const author=json("author:author_checks/AUTHOR_REPORT.json"),receipt=json("author:PUBLICATION_READBACK.json");
  check("actual_author_final_lineage",meta.authorFinal.commit.sha===C.author_final&&eq(meta.authorFinal.commit.parents.map(p=>p.sha),[C.author_commit])&&eq(meta.authorCommit.parents.map(p=>p.sha),[C.binding]));
  check("author_core_and_binding_current",author.source_core===C.core&&author.binding===C.binding&&author.runtime_source===C.runtime&&author.runtime_binding===C.runtime_binding);
  check("author_counts_separately_reported",author.checks_passed===268&&author.checks_failed===0&&author.independent_approval===false&&author.actual_native_acceptance===false);
  check("author_operations_zero",Object.values(author.operations).every(v=>v===0));
  const finalLeaves=meta.authorFinal.tree.tree.filter(e=>e.type==="blob");
  check("author_final_exact_twenty_three_files",finalLeaves.length===23);
  check("all_twelve_reviewed_source_binding_files_preserved",boundLeaves.every(e=>finalLeaves.some(x=>x.path===e.path&&x.sha===e.sha&&x.size===e.size&&x.mode===e.mode)));
  for(const r of input.references.filter(r=>r.role.startsWith("author:"))){const path=r.path.slice(C.prefix.length+1),leaf=finalLeaves.find(e=>e.path===path);check("actual_author_document_leaf:"+path,!!leaf&&leaf.type==="blob"&&leaf.mode==="100644"&&leaf.size===r.bytes&&leaf.sha===r.git_blob);}
  const failures=checks.filter(c=>!c.pass);
  return{schema:"p196-native117-current-parser-delta-checks-v1",status:failures.length?"FAIL":"PASS",checks_passed:checks.length-failures.length,checks_failed:failures.length,checks,blockers:failures.map(x=>x.name),operations:{parser_function_evaluations:0,actual_parser_invocations:0,synthetic_parser_invocations:0,historical_suite_replays:0,original_requests:0,archive_requests:0,opaque_body_reads:0,native_processes:0,ref_mutations:0}};
}
module.exports={checkParserReview};

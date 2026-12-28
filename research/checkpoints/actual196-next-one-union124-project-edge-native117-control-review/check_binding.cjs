"use strict";
function checkEdgeBinding(input,H,U){
 const checks=[],check=(id,p)=>checks.push({id,pass:Boolean(p)}),eq=(a,b)=>JSON.stringify(U.stable(a))===JSON.stringify(U.stable(b)),pin=p=>Object.fromEntries(["bytes","sha256","git_blob"].map(k=>[k,p[k]]));
 const F=input.current,BF=input.binding,PF=input.parser,AF=input.author,M=input.metadata;
 const B=JSON.parse(BF["binding/ACTUAL_SOURCE_BINDING.json"]),C=JSON.parse(BF["CONTROL_REVIEW_CONTRACT.json"]),R=JSON.parse(BF["READINESS.json"]),S=JSON.parse(F["scope.json"]),PC=JSON.parse(PF["PARSER_CONTRACT.json"]),PA=JSON.parse(PF["PARSER_ADAPTATION.json"]),PS=JSON.parse(PF["STATIC_INPUTS.json"]),PT=JSON.parse(PF["ACTUAL_INPUT_TEMPLATE.json"]),receipt=JSON.parse(AF["PUBLICATION_READBACK.json"]),manifest=JSON.parse(AF["INPUTS.json"]),authorChecks=JSON.parse(AF["CHECKS.json"]);
 const source=input.source_core,prefix=input.prefix,parts=prefix.split("/"),counts={modules:1,endpoints:4,native_stages:3,retained_providers:124,prospective_modules:125},currentLeaves=Object.fromEntries(M.leaves.current.map(x=>[x.path,x])),finalLeaves=Object.fromEntries(M.final_runtime.tree.filter(x=>x.type==="blob").map(x=>[x.path,x])),parserLeaves=Object.fromEntries(M.final_parser.tree.filter(x=>x.type==="blob").map(x=>[x.path,x]));
 const roleRelative=p=>p.path.slice(prefix.length+1),leafMatches=(l,p)=>l&&l.type==="blob"&&l.mode==="100644"&&l.sha===p.git_blob&&l.size===p.bytes;
 check("binding.schema-status",B.schema==="p196-next-one-union124-actual-source-binding-v1"&&B.status==="ACTUAL_SOURCE_AND_DATA_BOUND_CONTROLS_PENDING");
 check("binding.actual-core",B.source_commit===source&&B.source_tree===M.core.tree.sha&&B.source_subtree===M.subtrees.current&&eq(B.source_actual_metadata,M.core));
 check("binding.prefix",B.source_prefix===prefix);
 check("binding.actual-path-chain",B.source_path_chain.length===3&&B.source_path_chain[0].parent_tree_sha===M.core.tree.sha&&B.source_path_chain.at(-1).sha===M.subtrees.current&&B.source_path_chain.every((x,i)=>x.path===parts[i]&&x.type==="tree"&&x.mode==="040000"&&(i===0||x.parent_tree_sha===B.source_path_chain[i-1].sha)));
 check("binding.fixed-counts",eq(B.fixed_counts,counts));
 check("binding.no-acceptance",B.current_native_acceptance===false&&B.root_control_pending===true&&B.independent_control_pending===true);
 check("binding.operations",Object.values(B.operations).every(x=>x===0));
 check("binding.72-role-map",Object.keys(B.roles).length===72&&eq(B.roles,C.roles));
 check("binding.controller-workflow",eq(B.controller,C.roles.controller)&&eq(B.workflow,C.roles.workflow));
 check("binding.scope",eq(B.scope_pin,H(F["scope.json"])));
 check("binding.69-inputs",Object.keys(B.input_pins).length===69&&eq(B.input_pins,U.pyJSON(U.pyAssignment(F["prepare_next_history_gate.py"],"INPUT_PINS").raw)));
 check("binding.stage",eq(B.strict_stage,H(U.methods(F["prepare_next_history_gate.py"])["stage"]))&&B.strict_stage.bytes===5290);
 check("binding.data-current",B.data_core===S.actual_data_snapshot&&B.data_core===C.actual_data_core&&eq(B.data_cache_binding,JSON.parse(F["ORIGIN_CACHE_BINDING.json"])));
 check("binding.selected-proof-review",eq(B.source_api_authority,S.targets[0].original_source_review));
 check("binding.task32-descriptor",eq(B.task32_descriptor,S.received_task32_descriptor));
 for(const [name,p]of Object.entries(B.roles)){
  const rel=roleRelative(p),body=F[rel],a=B.unchanged_role_body_provenance[name];
  check("binding.role."+name,typeof body==="string"&&eq(pin(p),H(body))&&leafMatches(currentLeaves[rel],p)&&leafMatches(finalLeaves[rel],p));
  check("binding.role-origin."+name,a&&typeof a.path==="string"&&a.path.startsWith("research/checkpoints/")&&!a.path.includes("..")&&eq(pin(a),pin(p))&&a.complete_body_previously_returned===true&&a.current_leaf_authenticated_at===source&&/^[a-f0-9]{40}$/.test(a.commit));
 }
 check("binding.exact-provenance-keys",eq(Object.keys(B.unchanged_role_body_provenance).sort(),Object.keys(B.roles).sort()));
 check("binding.76-role-and-target-leaves",B.actual_role_leaves.length===76&&B.actual_role_leaves.filter(x=>x.kind==="role").length===72);
 for(const [i,r]of B.actual_role_leaves.entries()){
  let rel;
  if(r.kind==="role")rel=roleRelative(B.roles[r.role]);
  else if(r.kind==="scope")rel="scope.json";
  else if(r.kind==="target_source")rel=S.targets[0].source_path.slice(prefix.length+1);
  else if(r.kind==="target_audit")rel=S.targets[0].audit_path.slice(prefix.length+1);
  else if(r.kind==="target_genuine")rel=S.targets[0].original_source_review.local_file;
  const l=rel&&currentLeaves[rel];
  check("binding.published-leaf."+i,Boolean(rel)&&r.current_commit===source&&leafMatches(l,r.pin)&&leafMatches(r.leaf,r.pin)&&r.leaf.path===rel.split("/").at(-1)&&eq(pin(r.pin),H(F[rel])));
 }
 check("binding.ten-source-core-readbacks",B.actual_core_whole_readbacks.length===10);
 for(const [i,r]of B.actual_core_whole_readbacks.entries()){
  const rel=r.path.slice(prefix.length+1);
  check("binding.core-readback."+i,r.commit===source&&r.full_text_returned===true&&typeof F[rel]==="string"&&eq(pin(r),H(F[rel]))&&leafMatches(currentLeaves[rel],r));
 }
 const beforeContract=JSON.parse(F["CONTROL_REVIEW_CONTRACT.json"]),changed=Object.keys(C).filter(k=>!eq(C[k],beforeContract[k]));
 check("contract.four-binding-fields-only",eq(changed.sort(),["reviewed_commit","source_identity_binding_pending","actual_installer_core","status"].sort()));
 check("contract.actual-source",C.reviewed_commit===source&&C.actual_installer_core===source&&C.source_identity_binding_pending===false);
 check("contract.current-schema-counts",C.schema==="p196-next-one-union124-review-contract-v1"&&C.required_report_schema==="p196-next-one-union124-control-review-v1"&&C.required_status==="CONTROL_SOURCE_PASS_NATIVE_PENDING"&&C.new_module_count===1&&C.new_endpoint_count===4&&C.old_module_count===124&&C.new_native_stages===3);
 check("contract.strict-current-reviewers",eq(C.controls_required,["root","independent"])&&C.distinct_reviewer_strings_required===true&&C.current_approval===null&&C.future_activation_base===null);
 check("contract.supersedes-old-controls",C.superseded_controls.independent==="46ab62ebdbfcc0d6e0b51582f4fa6aa036e56d21"&&C.superseded_controls.failed_source==="549d16c6e3aa80c066ee9dddf926cd9277bf301e");
 check("readiness.current-source",R.current_source_core===source&&R.native_ready===false&&R.actual_data_core===B.data_core&&eq(R.actual_task32_descriptor,B.task32_descriptor));
 check("readiness.intermediate-not-acceptance",R.status==="ACTUAL_SOURCE_BOUND_AUTHOR_AND_CONTROLS_PENDING"&&R.historical_author_checks.current_authority===false&&R.author_checks===0);
 check("lineage.binding",M.binding.sha===input.binding_commit&&M.binding.parents.length===1&&M.binding.parents[0].sha===source);
 check("lineage.author",M.author.parents.length===1&&M.author.parents[0].sha===M.binding.sha);
 check("lineage.adapter",M.adapter.parents.length===1&&M.adapter.parents[0].sha===M.author.sha);
 check("lineage.final",M.final.sha===input.author_final&&M.final.parents.length===1&&M.final.parents[0].sha===M.adapter.sha);
 check("final.path-authentication",M.final_chains.final[0].parent_tree_sha===M.final.tree.sha&&M.final_chains.final.at(-1).sha===M.final_runtime.sha&&M.final_chains.final.every((x,i)=>x.path===parts[i]&&x.type==="tree"&&(i===0||x.parent_tree_sha===M.final_chains.final[i-1].sha)));
 check("final.parser-path",M.final_parser_path.sha===M.final_parser.sha&&M.final_parser_path.path===input.parser_prefix.split("/").at(-1));
 check("final.nontruncated",M.final_runtime.truncated===false&&M.final_parser.truncated===false);
 const changedExisting=Object.keys(currentLeaves).filter(p=>currentLeaves[p].sha!==finalLeaves[p]?.sha).sort();
 check("final.only-four-existing-documents-changed",eq(changedExisting,["CHECKPOINT.md","CONTROL_REVIEW_CONTRACT.json","READINESS.json","binding/ACTUAL_SOURCE_BINDING.json"].sort()));
 const parserChanged=M.parser_author_leaves.filter(x=>parserLeaves[x.name]?.sha!==x.sha).map(x=>x.name).sort();
 check("final.parser-only-readonly-adapter-changed",eq(parserChanged,["run_returned_runner.cjs"]));
 check("final.documentary-runtime-delta",eq(M.author_final_runtime_delta.map(x=>x.path).sort(),["project-edge-retry/AUTHOR_CORRECTION.json","project-edge-retry/PUBLICATION_READBACK.json","project-edge-retry/author_checks/portable_eval_support.cjs","project-edge-retry/author_checks/run_returned_runner.cjs"].sort()));
 for(const [name,body]of Object.entries(BF))check("final.binding-file."+name,leafMatches(finalLeaves[name],H(name==="READINESS.json"?AF["FINAL_READINESS.json"]:body)));
 const FR=JSON.parse(AF["FINAL_READINESS.json"]);
 check("final.readiness-author-snapshot",FR.current_source_core===source&&FR.status==="AUTHOR_SOURCE_CHECKED_CURRENT_CONTROLS_PENDING"&&FR.native_ready===false&&FR.author_checks===1020&&FR.author_failures===0&&eq(FR.pending,["Fresh Root and independent controls"]));
 for(const [name,body]of Object.entries(PF))check("final.parser-file."+name,leafMatches(parserLeaves[name],H(body)));
 check("receipt.final-file",leafMatches(finalLeaves["project-edge-retry/PUBLICATION_READBACK.json"],H(AF["PUBLICATION_READBACK.json"])));
 check("receipt.actual-lineage",eq(receipt.source,M.core)&&eq(receipt.binding,M.binding)&&eq(receipt.author,M.author)&&eq(receipt.current_author,M.adapter));
 check("receipt.status-no-approval",receipt.status==="AUTHOR_SOURCE_CHECKED_CONTROLS_PENDING"&&receipt.fresh_controls_still_required===true&&receipt.current_native_acceptance===false&&receipt.future_original_identity_filled===false);
 check("receipt.author-only-counts",receipt.current_author_checks.passed===1020&&receipt.current_author_checks.failed===0&&receipt.source_binding_checks.passed===221&&receipt.source_binding_checks.failed===0);
 check("receipt.returned-author-attributed",receipt.returned_author_reproduction.result.checks_passed===1020&&receipt.returned_author_reproduction.result.checks_failed===0&&receipt.returned_author_reproduction.exitCode===0&&receipt.returned_author_reproduction.mjs_whole_body_evaluated===true&&receipt.returned_author_reproduction.actual_filesystem_or_native_execution===false);
 check("receipt.returned-parser-attributed",receipt.returned_parser_reproduction.result.checks_passed===77&&receipt.returned_parser_reproduction.result.checks_failed===0&&receipt.returned_parser_reproduction.exitCode===0&&receipt.returned_parser_reproduction.synthetic_only===true&&receipt.returned_parser_reproduction.actual_original_calls===0);
 check("receipt.81-input-manifest",manifest.files.length===81&&manifest.source_core===source&&receipt.complete_input_manifest.files===81&&eq(pin(receipt.complete_input_manifest),H(AF["INPUTS.json"])));
 check("receipt.author-checks-literal",eq(authorChecks,receipt.returned_author_reproduction.result));
 check("receipt.receiving-and-runtime-counts",receipt.full_provider_rows_literal===124&&receipt.project_nodes===125&&receipt.internal_edges===240&&receipt.input_pins===69&&receipt.actual_roles===72&&eq(receipt.strict_native_stage,B.strict_stage));
 check("receipt.prior-omission",receipt.prior_author_and_controls_superseded===true);
 for(const k of ["actual_original_calls","original_reacquisitions","archive_requests","opaque_body_reads","native_processes","accepted_proof_replays","ref_mutations","workflow_mutations"])check("receipt.operation."+k,receipt[k]===0);
 check("parser.actual-binding",PC.current_native_source===source&&PC.current_native_source_tree===M.core.tree.sha&&PC.source_parent===source&&PA.current.source===source&&PS.source_core===source);
 check("parser.fixed-counts",eq(PC.fixed_counts,counts)&&eq(PS.fixed_counts,counts));
 check("parser.current-runtime-pin",eq(PS.controller_pin,H(F["prepare_next_history_gate.py"]))&&eq(PC.native_stage_pin,B.strict_stage));
 check("parser.full-pins",eq(PC.parser_pin,H(PF["native_transcript_parser.cjs"]))&&eq(PC.static_packet_pin,H(PF["STATIC_INPUTS.json"]))&&eq(PA.current.parser,PC.parser_pin)&&eq(PA.current.static,PC.static_packet_pin));
 check("parser.baseline-full-pins",eq(PA.baseline.parser,H(input.old_parser))&&eq(PA.baseline.static,H(input.old_static)));
 let forward=input.old_parser,inverse=PF["native_transcript_parser.cjs"];
 check("parser.two-identity-frames",PA.parser_frames.length===2);
 for(const [i,f]of PA.parser_frames.entries()){check("parser.unique-forward."+i,forward.split(f.before).length===2);forward=forward.replace(f.before,f.after);}
 for(const [i,f]of [...PA.parser_frames].reverse().entries()){check("parser.unique-inverse."+i,inverse.split(f.after).length===2);inverse=inverse.replace(f.after,f.before);}
 check("parser.complete-forward-inverse",forward===PF["native_transcript_parser.cjs"]&&inverse===input.old_parser);
 check("parser.literal-generic",PF["native_transcript_parser.cjs"].slice(0,25151)===input.old_parser.slice(0,25151)&&eq(H(PF["native_transcript_parser.cjs"].slice(0,25151)),PA.generic_prefix_pin));
 const oldStatic=JSON.parse(input.old_static),staticChanged=Object.keys(PS).filter(k=>!eq(PS[k],oldStatic[k]));
 check("parser.only-two-static-fields",eq(staticChanged.sort(),["controller_pin","source_core"])&&PA.static_fields.length===2);
 check("parser.exact-static-forward",eq({...oldStatic,source_core:source,controller_pin:H(F["prepare_next_history_gate.py"])},PS));
 check("parser.literal-scope-and-types",eq(PS.scope_template,S)&&eq(PS.fullTypes,oldStatic.fullTypes)&&eq(PS.expectedOldObjects,oldStatic.expectedOldObjects));
 const nullLeaves=v=>v===null||(v&&typeof v==="object"&&Object.values(v).every(nullLeaves));
 check("parser.future-identities-pending",PT.schema==="p196-next-one-union124-original-input-v1"&&Object.entries(PT).filter(([k])=>k!=="schema").every(([,v])=>nullLeaves(v)));
 check("parser.root-only-intake",PC.one_shot_owner==="Root"&&PC.current_actual_original_invocations===0&&PC.future_original_read===false&&PC.future_original_parsed===false&&PC.previous_original_logs_read_or_reparsed===false);
 check("parser.old-latches-closed",PC.prior_parser_packet.closed_original_run===52263498556&&PC.prior_parser_packet.closed_original_job===161622857683&&PC.prior_parser_packet.log_requests_closed===1&&PC.prior_parser_packet.formal_parser_invocations_closed===1&&PC.prior_parser_packet.archive_requests_closed===0);
 check("parser.intermediate-binding-qualified",PC.current_runtime_author_final===input.binding_commit&&input.author_final!==input.binding_commit);
 return {schema:"p196-native117-project-edge-current-binding-checks-v1",source_core:source,checks_passed:checks.filter(x=>x.pass).length,checks_failed:checks.filter(x=>!x.pass).length,checks,author_counts_attributed_only:true,parser_executed:false,original_requests:0,opaque_body_reads:0,native_processes:0,accepted_proof_replays:0};
}
module.exports={checkEdgeBinding};

function buildRemaining11Stage1(I,H,U){
  const {clone,json,editText,pyBlock}=U, cfg=I.config,P=cfg.package, old=I.caller, ctx=I.context, b=I.base, bh=I.baselineHandoff;
  const files={},pin=(name,text,path=P+"/"+name)=>{const q={path,...H.pinText(text)};files[path]={...q,text};return q;};
  const alias=q=>{const r={path:q.path,blob:q.blob,sha256:q.sha256,bytes:q.bytes};const prior=files[r.path];if(prior&&JSON.stringify([prior.blob,prior.sha256,prior.bytes])!==JSON.stringify([r.blob,r.sha256,r.bytes]))throw Error("alias collision "+r.path);files[r.path]=prior||r;return r;};
  for(const p of I.closedAliases)alias(p);
  const source=pin("sources/P196/UniformSixRelaxationProbe/Query22C0LaterBoundaryCore.lean",I.source02);
  const revision={
    source,
    author_handoff:pin("source_revision/AUTHOR_HANDOFF.json",I.sourceHandoff),
    delta:pin("source_revision/DELTA.json",I.sourceDelta),
    baseline_source:pin("source_revision/FAILED_SOURCE01.lean",I.sourceFailed),
    measured_strict_log:pin("source_revision/ORIGINAL_STRICT_BUILD4.log",I.sourceLog),
    peer:pin("source_revision/HISTORY_SOURCE_PEER.md",I.sourcePeer),
    peer_handoff:pin("source_revision/HISTORY_SOURCE_PEER_HANDOFF.json",I.peerHandoff),
    peer_evidence:pin("source_revision/HISTORY_SOURCE_PEER_EVIDENCE.json",I.peerEvidence),
    native_audit:clone(b.source_records.targets[4].audit),
    source_archive:"633bbf3f56a4232fe2d77c8f5f5d8dffed3abbbe",
    peer_archive:"b3b479f3033f214b5882775d1a7c6ea1b4a06984",
    baseline_target_index:4,current_target_index:0,
    actual_original_intake_closed:true,
    qualification:"One explicit definitional transport normalizes the shifted L15,8 hypothesis before the unchanged rewrite. All four theorem types, all other proof bytes, four imports and three audits are unchanged. Native acceptance is pending."
  };
  const closed={handoff:I.closedHandoffPin,...clone(I.closedPins),closed_state:I.closedStatePin,archive:I.closedArchive,archive_tree:I.closedTree,archive_readback:I.closedReadback,receipt:cfg.parent,accepted_modules:clone(I.group.modules),audits:14,original_acquisitions:{log:1,carrier:4,decode:4,closed:true},qualification:"Only the four completed targets are accepted. The failed LaterBoundaryCore and ten blocked suffix outputs are excluded. All prior369 records and both local original warning-flag qualifications remain exact.",root_adoption:pin("accepted373/ROOT_ADOPTION.json",I.adoption)};
  const baseline={...clone(bh.controls),plan:bh.plan,copy_plan:bh.copy_plan,sources:bh.source_records,inventory:bh.source_inventory,targets:bh.target_spec,closure:bh.closure,runtime:bh.runtime_index,file_table:bh.file_table,handoff:I.baselineHandoffPin,controller_deltas:bh.deltas,frontier_peer:I.baselinePeer};
  for(const q of Object.values(baseline)){if(q&&q.path&&q.blob)alias(q);}
  for(const q of Object.values(bh.deltas))alias(q);
  const counts=clone(I.counts),order=old.target_order.slice(4),rows=clone(b.source_records.targets.slice(4));
  rows.forEach((r,i)=>{r.order=i;});
  rows[0].source=source;rows[0].source_peers=[revision.peer];rows[0].measured_repair={source_revision:revision,failed_baseline_source:clone(b.source_records.targets[4].source),baseline_target_index:4};
  const targets=Object.fromEntries(order.map(m=>[m,clone(old.targets[m])]));
  Object.assign(targets[order[0]],{source_blob:source.blob,source_sha256:source.sha256,source_bytes:source.bytes,public_source_path:source.path});
  const scope="Exact mixed373/926:371 hosted accepted pairs plus2 qualified local originals. Compile only remaining11/32, beginning LaterBoundaryCore SOURCE02; all10 other target records remain exact. The four original completed pairs are copied under their complete original records. No accepted module is rebuilt, replayed or re-audited. Local originals retain their recorded commands without warningAsError. No hosted local receipt is fabricated. Mandatory public-file integrity hashing and the existing bounded local carrier-copy helper are unchanged.";
  const records={scope,source_order:order,targets:rows,audit_count:32,accepted_prefix_copy_only:closed,baseline_source_records:bh.source_records};
  const recordPin=pin("SOURCE_RECORDS.json",json(records));
  const inventory=clone(b.source_inventory);
  Object.assign(inventory,{source_order:order,targets:rows.map(r=>({order:r.order,module:r.module,source:r.source,audit:r.audit,imports:r.imports,endpoints:r.endpoints,source_peers:r.source_peers,new_compilation:true,native_acceptance:false})),counts:{targets:11,audits:32},baseline_source_records:bh.source_records,accepted_prefix_copy_only:closed,repair:revision});
  const inventoryPin=pin("SOURCE_INVENTORY.json",json(inventory));
  const closure={...clone(b.closure),context:I.closedPins.context,target_order:order,target_imports:Object.fromEntries(rows.map(r=>[r.module,r.imports])),accepted_order:I.graph.accepted,accepted_modules:Object.fromEntries(I.graph.accepted.map(m=>[m,ctx.modules[m]])),edges:I.graph.edges,topological:I.graph.topo,accepted_import_count:I.graph.accepted.length,new_target_count:11,unbound_project_modules:I.graph.unbound};
  const closurePin=pin("IMPORT_CLOSURE.json",json(closure));
  const copy=clone(b.copy_plan);
  Object.assign(copy,{context:I.closedPins.context,baseline_copy_plan:bh.copy_plan,base369:bh.context,accepted_after322_groups:[...clone(old.accepted_after322_groups),clone(I.group)],additional_modules:[...b.copy_plan.additional_modules,...I.group.modules],counts,native_targets:order,newly_added_hosted_prefix:clone(I.group.modules),original_hosted_group:I.closedPins.group,original_hosted_custody:closed,all369_complete_mixed_rows_preserved:true,only_one_original_accepted_pair_added:false,only_four_original_accepted_pairs_added:true,previous_prefix_custody_preserved_in_baseline:true});
  const copyPin=pin("COPY_PLAN.json",json(copy));
  const newList=json(order).trimEnd(), oldList=json(old.target_order).trimEnd();
  const oldWrapper=I.texts.wrapper;
  const prefixLiteral=json(I.group.modules).trimEnd();
  const wrapperSpecs=[
    ["scope_docstring",'"""Copy-only369: 367 hosted pairs plus two qualified local original pairs; only15 remaining C0 sources are new."""','"""Copy-only373: 371 hosted pairs plus two qualified local original pairs; only11 remaining C0 sources are new."""'],
    ["current_and_prior_context","CONTEXT_SHA = '"+bh.context.sha256+"'","CONTEXT_SHA = '"+I.closedPins.context.sha256+"'\nBASE369_SHA = '"+bh.context.sha256+"'"],
    ["four_added_hosted_modules",'  "P196.UniformSixRelaxationProbe.Query22C0ZeroPairEleventhProfile"\n])','  "P196.UniformSixRelaxationProbe.Query22C0ZeroPairEleventhProfile",\n'+I.group.modules.map(m=>"  "+JSON.stringify(m)).join(",\n")+'\n])'],
    ["current_target_list_and_closed_prefix","NEW = "+oldList,"C0PREFIX4 = set("+prefixLiteral+")\nNEW = "+newList],
    ["prior369_context_read","    context_raw = public(c['accepted_context'])\n","    context_raw = public(c['accepted_context'])\n    base369_raw = public(c['base369_context'])\n    assert digest(base369_raw) == BASE369_SHA\n    base369 = json.loads(base369_raw)\n    assert len(base369['modules']) == 369 and len(base369['files']) == 918\n"],
    ["current_module_count","assert ctx['modules'] == c['modules'] and len(ctx['modules']) == 369","assert ctx['modules'] == c['modules'] and len(ctx['modules']) == 373"],
    ["current_file_count","assert len(ctx['files']) == 918","assert len(ctx['files']) == 926"],
    ["base365_exact_relation","(ADDED - LATER1 - ZERO1)","(ADDED - LATER1 - ZERO1 - C0PREFIX4)"],
    ["new_context_exact_relation","    assert set(ctx['modules']) == set(base368['modules']) | ZERO1","    assert set(base369['modules']) == set(base368['modules']) | ZERO1\n    assert not C0PREFIX4 & set(base369['modules'])\n    assert set(ctx['modules']) == set(base369['modules']) | C0PREFIX4"],
    ["prior369_complete_row_preservation","base357, base365, base367, base368):","base357, base365, base367, base368, base369):"],
    ["twentieth_original_group","len(c['accepted_after322_groups']) == 19","len(c['accepted_after322_groups']) == 20",2],
    ["copy_and_staging_comments","# All45 hosted additions and both separately qualified local pairs are now restored.\n    # Stage only the15 frozen reviewed remaining C0 sources.","# All49 hosted additions and both separately qualified local pairs are now restored.\n    # Stage only the11 frozen reviewed remaining C0 sources."],
    ["staged_file_count","len(expected_files) == 933","len(expected_files) == 937"],
    ["recovery_status","EXACT_367_HOSTED_PLUS_2_LOCAL_PAIRS_RESTORED_NO_PROOF_CALLS","EXACT_371_HOSTED_PLUS_2_LOCAL_PAIRS_RESTORED_NO_PROOF_CALLS"],
    ["prior369_recovery_hash","        'base368_context_sha256': digest(base368_raw),","        'base369_context_sha256': digest(base369_raw),\n        'base368_context_sha256': digest(base368_raw),"],
    ["hosted_recovery_count","'hosted_accepted_pairs': 367","'hosted_accepted_pairs': 371"],
    ["recovery_filename","accepted369-mixed-recovery.json","accepted373-mixed-recovery.json"]
  ];
  const w=editText(oldWrapper,wrapperSpecs,"copy369_to_copy373_exact_closed_four_pair_addition");
  const wrapper=pin("restore_accepted373.py",w.text),wrapperDelta=pin("WRAPPER_DELTA.json",json(w.delta));
  const oldGate=I.texts.gate,ns=Object.fromEntries(order.map(m=>[m,targets[m].audit_namespace]));
  const replacementBlocks={
    TARGET_SOURCE_PINS:Object.fromEntries(order.map(m=>[m,targets[m].source_sha256])),
    TARGET_ENDPOINTS:Object.fromEntries(order.map(m=>[m,targets[m].endpoints])),
    TARGET_AUDIT_NAMESPACES:ns,
    LANE_TARGETS:{chain:order}
  };
  const names=["TARGET_SOURCE_PINS","TARGET_ENDPOINTS","TARGET_AUDIT_NAMESPACES","LANE_TARGETS"];
  const gateSpecs=[
    ["scope_docstring",'"""Remaining15 C0 sources only; 367 hosted and two qualified local pairs remain copy-only."""','"""Remaining11 C0 sources only; 371 hosted and two qualified local pairs remain copy-only."""'],
    ["package",bh.package,P],
    ["accepted_context_hash",bh.context.sha256,I.closedPins.context.sha256],
    ...names.map((n,i)=>["current_"+n,pyBlock(oldGate,n+" = ",i<3?names[i+1]+" = ":"def sha("),n+" = "+json(replacementBlocks[n])]),
    ["validate_plan_count","c['verified_dependency_count'] == 369","c['verified_dependency_count'] == 373"],
    ["output_directory",I.oldOutput,cfg.output_prefix],
    ["copy_only_namespace","copy_only_accepted367_plus_local2","copy_only_accepted371_plus_local2"],
    ["recovery_field","accepted369_mixed_recovery=recovery","accepted373_mixed_recovery=recovery"],
    ["receipt_dependency_count","'verified_dependency_count': 369","'verified_dependency_count': 373"]
  ];
  const g=editText(oldGate,gateSpecs,"remaining15_to_remaining11_gate_bindings_only");
  const gate=pin("gate.py",g.text);
  const r=editText(I.texts.report,[["output_directory",I.oldOutput,cfg.output_prefix],["report_prefix",I.oldReport,cfg.report_prefix],["package",bh.package,P],["recovery_filename","accepted369-mixed-recovery.json","accepted373-mixed-recovery.json"]],"report_current_cohort_bindings_only");
  const report=pin("make_report.py",r.text);
  const p=editText(I.texts.publisher,[["branch",bh.branch,cfg.branch],["report_prefix",I.oldReport,cfg.report_prefix],["receipt_message","Record actual Query22 C0 remaining15 HighPair SOURCE03 verification ","Record actual Query22 C0 remaining11 LaterBoundary SOURCE02 verification "],["output_directory",I.oldOutput,cfg.output_prefix]],"publisher_current_cohort_bindings_only");
  const publisher=pin("publish_lane.py",p.text);
  const controllerDelta=pin("CONTROLLER_DELTA.json",json({schema:"p196.exact-controller-deltas.v1",controls:{gate:g.delta,report:r.delta,publisher:p.delta},all_whole_forward_inverse_exact:true,proof_routines_unchanged:true,local_original_copy_helper_unchanged:true}));
  const spec={...clone(b.target_spec),target_order:order,targets,context:I.closedPins.context,counts,source_inventory:inventoryPin,source_records:recordPin,source_revision:revision,accepted_prefix_copy_only:closed};
  const specPin=pin("TARGET_SPEC.json",json(spec));
  const baselinePin=pin("BASELINE_BINDINGS.json",json({schema:"p196.remaining11.exact-baseline.v1",controls:baseline,actual_context:I.closedPins.context,closed_original:closed,source_revision:revision,source_changes:1,unchanged_other_targets:10}));
  const plan={...clone(b.plan),schema:"p196.c0-remaining11-later-boundary-source02.plan.v1",status:"PREPARED_INERT_NATIVE_PENDING",repository:cfg.repository,package:P,branch:cfg.branch,parent:cfg.parent,parent_tree:cfg.parent_tree,original_source_commit:bh.candidate,guard_label_only:cfg.guard_label_only,guard_created:false,activation_owner:"Root",counts,accepted_context:I.closedPins.context,baseline_mixed_context:bh.context,closed_current_prefix:closed,closed_prior_hosted_intake:bh.closed_original_prefix,source_inventory:inventoryPin,source_records:recordPin,target_spec:specPin,closure:closurePin,copy_plan:copyPin,baseline,wrapper,gate,report,publisher,wrapper_delta:wrapperDelta,controller_delta:controllerDelta,source_revision:revision,scope,syntax_qualification:"Executor offline. Exact reversible text edits and static lexical/control checks only; no fresh Python AST or YAML parser invocation is claimed. Prior exact baseline syntax receipts remain historical.",all369_old_complete_rows_preserved:true,all10_unstarted_target_records_preserved:true,original_provider_calls:0,proof_calls:0,ref_actions:0};
  const planPin=pin("PLAN.json",json(plan));
  return{config:cfg,files,counts,baseline,closed,revision,scope,records,recordPin,inventory,inventoryPin,closure,closurePin,copy,copyPin,targets,order,controls:{wrapper,gate,report,publisher,local_helper:bh.controls.local_helper},deltas:{wrapper:wrapperDelta,controllers:controllerDelta},targetSpec:spec,targetSpecPin:specPin,baselinePin,plan,planPin,editCounts:{wrapper:w.delta.edits.length,gate:g.delta.edits.length,report:r.delta.edits.length,publisher:p.delta.edits.length}};
}

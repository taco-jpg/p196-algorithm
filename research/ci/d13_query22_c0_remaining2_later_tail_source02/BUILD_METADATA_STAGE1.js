function buildRemaining2Stage1(I,H,U){
  const {clone,json,editText,pyBlock}=U, cfg=I.config,P=cfg.package, old=I.caller, ctx=I.context, b=I.base, bh=I.baselineHandoff;
  const files={},pin=(name,text,path=P+"/"+name)=>{const q={path,...H.pinText(text)};files[path]={...q,text};return q;};
  const alias=q=>{const r={path:q.path,blob:q.blob,sha256:q.sha256,bytes:q.bytes};const prior=files[r.path];if(prior&&JSON.stringify([prior.blob,prior.sha256,prior.bytes])!==JSON.stringify([r.blob,r.sha256,r.bytes]))throw Error("alias collision "+r.path);files[r.path]=prior||r;return r;};
  for(const p of I.closedAliases)alias(p);
  const source=pin("sources/P196/UniformSixRelaxationProbe/Query22C0LaterTailPropagation.lean",I.source02);
  const revision={
    source,
    author_handoff:pin("source_revision/AUTHOR_HANDOFF.json",I.sourceHandoff),
    delta:pin("source_revision/DELTA.json",I.sourceDelta),
    baseline_source:pin("source_revision/FAILED_SOURCE01.lean",I.sourceFailed),
    measured_strict_log:pin("source_revision/ORIGINAL_STRICT_BUILD5.log",I.sourceLog),
    peer:pin("source_revision/HISTORY_SOURCE_PEER.json",I.sourcePeer),
    peer_evidence:pin("source_revision/HISTORY_SOURCE_PEER_EVIDENCE.json",I.peerEvidence),
    native_audit:clone(b.source_records.targets[5].audit),
    source_archive:"c88c4ea8e29f3c6d4eaadb9d8da26b29b340ff68",
    peer_archive:"b77bc9273d3aec10b1c4136056c3a18d96928d5b",
    baseline_target_index:5,current_target_index:0,
    actual_original_intake_closed:true,
    qualification:"Two exact regions rename an unused private binder and normalize three shifted equalities before the original omega proof. All contracts, other proof bytes, imports/options and two audits remain exact. Native acceptance is pending."
  };
  const closed={handoff:I.closedHandoffPin,...clone(I.closedPins),closed_state:I.closedStatePin,archive:I.closedArchive,archive_tree:I.closedTree,archive_readback:I.closedReadback,receipt:cfg.parent,accepted_modules:clone(I.group.modules),audits:18,original_acquisitions:{log:1,carrier:5,decode:5,closed:true},qualification:"Only the five original completed targets are accepted after separately authenticated transport recovery. LaterTail failed and KOne was blocked. All377 prior records and both local original warning-flag qualifications remain exact. Original hosted publication failure remains explicit.",root_adoption:I.adoption?pin("accepted382/ROOT_ADOPTION.json",I.adoption):null};
  const baseline={...clone(bh.controls),plan:bh.plan,copy_plan:bh.copy_plan,sources:bh.source_records,inventory:bh.source_inventory,targets:bh.target_spec,closure:bh.closure,runtime:bh.runtime,file_table:bh.file_table,handoff:I.baselineHandoffPin,controller_deltas:bh.deltas,frontier_peer:I.baselinePeer};
  for(const q of Object.values(baseline)){if(q&&q.path&&q.blob)alias(q);}
  for(const q of Object.values(bh.deltas))alias(q);
  const counts=clone(I.counts),order=old.target_order.slice(5),rows=clone(b.source_records.targets.slice(5));
  rows.forEach((r,i)=>{r.order=i;});
  rows[0].source=source;rows[0].source_peers=[revision.peer];rows[0].measured_repair={source_revision:revision,failed_baseline_source:clone(b.source_records.targets[5].source),baseline_target_index:5};
  const targets=Object.fromEntries(order.map(m=>[m,clone(old.targets[m])]));
  Object.assign(targets[order[0]],{source_blob:source.blob,source_sha256:source.sha256,source_bytes:source.bytes,public_source_path:source.path});
  const scope="Exact mixed382/944:380 hosted proof originals plus2 qualified local originals. Compile only remaining2/5, beginning LaterTailPropagation SOURCE02; KOne is unchanged. The five original completed pairs are copied with their complete original records and separate transport-recovery provenance. No accepted module is rebuilt, replayed or re-audited. Local originals retain their recorded commands without warningAsError. No hosted local receipt is fabricated. No original hosted publication manifest is fabricated. The canonical report directory satisfies the existing publication helper.";
  const records={scope,source_order:order,targets:rows,audit_count:5,accepted_prefix_copy_only:closed,baseline_source_records:bh.source_records};
  const recordPin=pin("SOURCE_RECORDS.json",json(records));
  const inventory=clone(b.source_inventory);
  Object.assign(inventory,{schema:"p196-c0-remaining2-current-source-inventory-v1",source_order:order,targets:rows.map(r=>({order:r.order,module:r.module,source:r.source,audit:r.audit,imports:r.imports,endpoints:r.endpoints,source_peers:r.source_peers,new_compilation:true,native_acceptance:false})),counts:{targets:2,audits:5},baseline_source_records:bh.source_records,accepted_prefix_copy_only:closed,repair:revision});
  const inventoryPin=pin("SOURCE_INVENTORY.json",json(inventory));
  const closure={...clone(b.closure),schema:"p196-c0-remaining2-import-closure-v1",context:I.closedPins.context,target_order:order,target_imports:Object.fromEntries(rows.map(r=>[r.module,r.imports])),accepted_order:I.graph.accepted,accepted_modules:Object.fromEntries(I.graph.accepted.map(m=>[m,ctx.modules[m]])),edges:I.graph.edges,topological:I.graph.topo,accepted_import_count:I.graph.accepted.length,new_target_count:2,unbound_project_modules:I.graph.unbound};
  const closurePin=pin("IMPORT_CLOSURE.json",json(closure));
  const copy=clone(b.copy_plan);
  Object.assign(copy,{schema:"p196-c0-remaining2-copy382-plan-v1",status:"INERT_COPY_ONLY_382_BASIS_READY_NATIVE_PENDING",context:I.closedPins.context,baseline_copy_plan:bh.copy_plan,base377:bh.accepted_context,accepted_after322_groups:[...clone(old.accepted_after322_groups),clone(I.group)],additional_modules:[...b.copy_plan.additional_modules,...I.group.modules],counts,native_targets:order,newly_added_hosted_prefix:clone(I.group.modules),original_hosted_group:I.closedPins.group,original_hosted_custody:closed,all377_complete_mixed_rows_preserved:true,only_one_original_accepted_pair_added:false,only_two_original_accepted_pairs_added:false,only_four_original_accepted_pairs_added:false,only_five_original_accepted_pairs_added:true,previous_prefix_custody_preserved_in_baseline:true,transport_recovery_qualification:I.group.recovered_transport});
  const copyPin=pin("COPY_PLAN.json",json(copy));
  const newList=json(order).trimEnd(), oldList=json(old.target_order).trimEnd();
  const oldWrapper=I.texts.wrapper;
  const prefixLiteral=json(I.group.modules).trimEnd();
  const wrapperSpecs=I.wrapperSpecs;
  const w=editText(oldWrapper,wrapperSpecs,"copy377_to_copy382_exact_recovered_five_pair_addition");
  const wrapper=pin("restore_accepted382.py",w.text),wrapperDelta=pin("WRAPPER_DELTA.json",json(w.delta));
  const oldGate=I.texts.gate,ns=Object.fromEntries(order.map(m=>[m,targets[m].audit_namespace]));
  const replacementBlocks={
    TARGET_SOURCE_PINS:Object.fromEntries(order.map(m=>[m,targets[m].source_sha256])),
    TARGET_ENDPOINTS:Object.fromEntries(order.map(m=>[m,targets[m].endpoints])),
    TARGET_AUDIT_NAMESPACES:ns,
    LANE_TARGETS:{chain:order}
  };
  const names=["TARGET_SOURCE_PINS","TARGET_ENDPOINTS","TARGET_AUDIT_NAMESPACES","LANE_TARGETS"];
  const gateSpecs=[
    ["scope_docstring",'"""Remaining7 C0 sources only; 375 hosted and two qualified local pairs remain copy-only."""','"""Remaining2 C0 sources only; 380 hosted and two qualified local pairs remain copy-only."""'],
    ["package",bh.package,P],
    ["accepted_context_hash",bh.accepted_context.sha256,I.closedPins.context.sha256],
    ...names.map((n,i)=>["current_"+n,pyBlock(oldGate,n+" = ",i<3?names[i+1]+" = ":"def sha("),n+" = "+json(replacementBlocks[n])]),
    ["validate_plan_count","c['verified_dependency_count'] == 377","c['verified_dependency_count'] == 382"],
    ["output_directory",I.oldOutput,cfg.output_prefix],
    ["copy_only_namespace","copy_only_accepted375_plus_local2","copy_only_accepted380_plus_local2"],
    ["recovery_field","accepted377_mixed_recovery=recovery","accepted382_mixed_recovery=recovery"],
    ["receipt_dependency_count","'verified_dependency_count': 377","'verified_dependency_count': 382"]
  ];
  const g=editText(oldGate,gateSpecs,"remaining7_to_remaining2_gate_bindings_only");
  const gate=pin("gate.py",g.text);
  const r=editText(I.texts.report,[["output_directory",I.oldOutput,cfg.output_prefix],["report_prefix",I.oldReport,cfg.report_prefix],["package",bh.package,P],["recovery_filename","accepted377-mixed-recovery.json","accepted382-mixed-recovery.json"]],"report_current_cohort_bindings_only");
  const report=pin("make_report.py",r.text);
  const p=editText(I.texts.publisher,[["branch",bh.branch,cfg.branch],["report_prefix",I.oldReport,cfg.report_prefix],["receipt_message", "Record actual Query22 C0 remaining7 TenArm SOURCE02 verification ","Record actual Query22 C0 remaining2 LaterTail SOURCE02 verification "],["output_directory",I.oldOutput,cfg.output_prefix]],"publisher_current_cohort_bindings_only");
  const publisher=pin("publish_lane.py",p.text);
  const controllerDelta=pin("CONTROLLER_DELTA.json",json({schema:"p196.exact-controller-deltas.v1",controls:{gate:g.delta,report:r.delta,publisher:p.delta},all_whole_forward_inverse_exact:true,proof_routines_unchanged:true,local_original_copy_helper_unchanged:true}));
  const spec={...clone(b.target_spec),schema:"p196-c0-remaining2-later-tail-source02-target-spec-v1",target_order:order,targets,context:I.closedPins.context,counts,source_inventory:inventoryPin,source_records:recordPin,source_revision:revision,accepted_prefix_copy_only:closed};
  const specPin=pin("TARGET_SPEC.json",json(spec));
  const baselinePin=pin("BASELINE_BINDINGS.json",json({schema:"p196.remaining2.exact-baseline.v1",controls:baseline,actual_context:I.closedPins.context,closed_original:closed,source_revision:revision,source_changes:1,unchanged_other_targets:1}));
  const plan={...clone(b.plan),schema:"p196.c0-remaining2-later-tail-source02.plan.v1",status:"PREPARED_INERT_NATIVE_PENDING",repository:cfg.repository,package:P,branch:cfg.branch,parent:cfg.parent,parent_tree:cfg.parent_tree,original_source_commit:bh.candidate,guard_label_only:cfg.guard_label_only,guard_created:false,activation_owner:"Root",counts,accepted_context:I.closedPins.context,baseline_mixed_context:bh.accepted_context,closed_current_prefix:closed,closed_prior_hosted_intake:bh.closed_original_prefix,source_inventory:inventoryPin,source_records:recordPin,target_spec:specPin,closure:closurePin,copy_plan:copyPin,baseline,wrapper,gate,report,publisher,wrapper_delta:wrapperDelta,controller_delta:controllerDelta,source_revision:revision,scope,syntax_qualification:"Executor offline. Exact reversible text edits and static lexical/control checks only; no fresh Python AST or YAML parser invocation is claimed. Prior exact baseline syntax receipts remain historical.",all377_old_complete_rows_preserved:true,all1_unstarted_target_records_preserved:true,exclusions:["No accepted target is recompiled","No union with independent bridge or literal cohorts","No source outside the fixed remaining2 order","No changes to original compiler/checker/validator/resource caps"],original_provider_calls:0,proof_calls:0,ref_actions:0};
  delete plan.all10_unstarted_target_records_preserved;
  delete plan.all8_unstarted_target_records_preserved;
  delete plan.all6_unstarted_target_records_preserved;
  const planPin=pin("PLAN.json",json(plan));
  return{config:cfg,files,counts,baseline,closed,revision,scope,records,recordPin,inventory,inventoryPin,closure,closurePin,copy,copyPin,targets,order,controls:{wrapper,gate,report,publisher,local_helper:bh.controls.local_helper},deltas:{wrapper:wrapperDelta,controllers:controllerDelta},targetSpec:spec,targetSpecPin:specPin,baselinePin,plan,planPin,editCounts:{wrapper:w.delta.edits.length,gate:g.delta.edits.length,report:r.delta.edits.length,publisher:p.delta.edits.length}};
}


const cfg=load("UniversalCoreConfig"),base=load("UniversalBaseCenterPairPacketParsed");
const files={...base.files},baseMap={};
const hist="history/accepted-centers-r1/";
function put(path,body){
 if(path in base.files && body!==base.files[path]) files[hist+path]=base.files[path];
 files[path]=body;
}
function moveHistorical(path){files[hist+path]=base.files[path];delete files[path];}
put("prepare_packet.py",load("UniversalPrepare").source);
moveHistorical("q1127161716_exit_centers_gate.py");
put(cfg.driver,load("UniversalDriver").source);
put("publish_evidence.py",load("UniversalPublisher").source);
put("workflow.template.yml",load("UniversalWorkflowTemplate").source);
put("input.json",jsonText(load("UniversalSpec")));
put("source-review.json",jsonText(load("UniversalSpec").source_review));
put("workflow_scope.json",jsonText(load("UniversalScope")));
put("adapters/restore_center_batch_acceptances.py.txt",load("UniversalCenterAdapter").source);
put("adapters/restore_phase5_core_acceptance.py.txt",load("UniversalPhaseAdapter").source);
const short=cfg.module.split(".").pop();
put("sources/"+short+".lean.txt",load("UniversalOwner:source").structuredContent.content);
put("audits/"+short+".lean.txt",load("UniversalOwner:audit").structuredContent.content);
const ownerPrefix="owner-material/"+short+"/";
for(const [p,s]of Object.entries(load("UniversalCoreSourcePacket").files))put(ownerPrefix+p,s);
put(ownerPrefix+"ENDPOINTS.json",load("UniversalOwner:metadata").structuredContent.content);
put("reviews/"+short+"/support_source_review.json",load("UniversalOwner:review").structuredContent.content);
put("original-intakes/ExitCentersR1.json",load("UniversalOrdinaryOriginalLedgerBody"));
put("original-intakes/Phase5CCenterCore.json",load("PhaseFiveCoreActualDurableBody"));
const spec=load("UniversalSpec"),centers=spec.center_batch_acceptances,phase=spec.phase5_core_acceptances[0];
put("dependency_union.json",jsonText({
 schema:"p196-r91-"+cfg.slug+"-original-union-v1",
 expected_prepared_dependencies:spec.expected_all_dependencies,
 original_center_dependencies:spec.expected_center_original_dependencies,
 original_center_order:centers[0].original_module_order,
 original_center_prefixes:centers.map(x=>({index:x.original_batch_index,prior:x.expected_prior_targets})),
 restoration_mode:"ORIGINAL_BATCH_CONTEXT_WITH_ACCEPTED_PREFIX",
 semantic_dependencies:spec.semantic_dependency_modules,
 restoration_only_modules:spec.restoration_only_modules,
 restoration_order:[cfg.foundation,cfg.nine,cfg.mirror,cfg.mirror_center,cfg.ordinary_center,cfg.phase],
 context_counts:{nine:1,mirror:1,centers:3,phase:1},
 old_module_count:6,old_native_processes:0,new_module_count:1,
 semantic_closure_count:5,staged_module_count:7,
 accepted_imports_verbatim:{nine:spec.nine_tail_acceptances,mirror:spec.mirrored_acceptances,centers,phase:[phase]},
 original_ledgers:{
 centers:{commit:"cf92c63a065d266663b90fc5cf9f06af7ad78000",path:"research/checkpoints/serotine91-original-intakes-20261224/q1127161716-exit-centers-r1-a239c8e8.json",...textPin(load("UniversalOrdinaryOriginalLedgerBody")),payload_path:"original-intakes/ExitCentersR1.json"},
 phase:{commit:"a79096cd708c296305b28ca53479da6f1318ddf8",path:"research/checkpoints/serotine91-original-intakes-20261224/after-four-phase5-c-center-core-c192f277.json",...textPin(load("PhaseFiveCoreActualDurableBody")),payload_path:"original-intakes/Phase5CCenterCore.json"}
 },
 full_original_intake_not_reduced_to_dependency_copy_subset:true
}));
put("source_materials.json",jsonText([{
 module:cfg.module,owner:cfg.source_owner,directory:cfg.source_directory,
 source:spec.modules[0].source,audit:spec.modules[0].audit,
 metadata:{path:ownerPrefix+"ENDPOINTS.json",...textPin(load("UniversalOwner:metadata").structuredContent.content)},
 full_source_packet:{git_blob:cfg.source_packet_blob,...textPin(load("UniversalCoreSourcePacketRaw").structuredContent.content),files:Object.keys(load("UniversalCoreSourcePacket").files).map(p=>ownerPrefix+p)},
 independent_review:spec.modules[0].source_review,
 source_and_audit_owner_readbacks_exact:true
}]));
put("README.md","# Universal second-center core verification\n\n"+
 cfg.scope_text+"\n\n"+
 "The only new target is "+cfg.module+". Its original source owner is "+cfg.source_owner+". The complete expanded full1 audit is frozen byte-for-byte. Source author: Direct; independent source reviewer: Support; controller author: verification_route; independent controller reviewer and activation owner: Root.\n\n"+
 "Dependency accounting: six accepted old modules are staged. The semantic closure contains the new target, Foundation, NineTailStep, OrdinaryExitCenter and Phase5C. MirroredNineTailStep and MirroredExitCenter are restoration-only: they preserve the original center batch's three-import context, original target order, and index-1 accepted prefix. Their accepted objects are copied, never compiled or replayed.\n\n"+
 "The original batch root result, both original module results, complete literal types, all three receipts/logs, runtime, original dependency map, exact shared carrier/run, and prior-prefix identities are checked before the copied batch objects can be used. The Phase5C single-target acceptance is independently restored against the exact original Foundation context. All original intake ledgers remain verbatim.\n\n"+
 "The unchanged runtime uses one thread, the existing resource limits and accepted strict compilation / same-object replay / full imported-type-and-axiom audit helper. Only the new target can launch three native processes. Existing sources, audit bytes, runtime and 168 baseline bodies are retained, with changed current metadata archived under history/accepted-centers-r1/. Owner diagnostics are historical evidence only and are not controller entry points.\n\n"+
 "This packet is an inactive author freeze. It requires Root's independent controller review and fresh branch/run guards before a canonical original execution. No source/native/controller execution or ref mutation was performed by this author.\n");
store("UniversalPayloadInitial",files);
return {files:Object.keys(files).length,current_input:textPin(files["input.json"]),source:textPin(files["sources/"+short+".lean.txt"]),audit:textPin(files["audits/"+short+".lean.txt"])};

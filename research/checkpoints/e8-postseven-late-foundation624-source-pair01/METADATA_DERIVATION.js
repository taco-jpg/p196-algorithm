function deriveSourcePairMetadata(I){
 const clone=x=>JSON.parse(JSON.stringify(x));
 const eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
 const post=clone(I.post),late=clone(I.late),foundation=I.foundation.module;
 const targets=[post.module,late.module],nulls={map:null,intake_receipt:null,intake_plan:null,transport_manifest:null,packed_archive:null,source_commit:null,source_tree:null,source_freeze:null,source_plan:null,source_bundle:null};
 post.schema="p196.postseven.accepted-foundation-source-api.v1";
 post.scope.accepted_dependencies=102;
 post.scope.original_crop_dependencies=101;
 post.scope.pending_provider=null;
 post.scope.accepted_provider=foundation;
 post.scope.provider_status="ROOT_ACCEPTED_INPUT_ONLY";
 post.scope.provider_acceptance=I.foundationAcceptance;
 post.projection_repair_scope.foundation_acceptance="ROOT_ACCEPTED_INPUT_ONLY";
 post.projection_repair_scope.foundation_acceptance_record=I.foundationRecord;
 for(const d of post.complete_supplier_declarations){
  if(d.role==="prefix_foundation")d.qualification="Unchanged Foundation provider, root-accepted under "+I.foundationAcceptance.git_blob+". Accepted input only; its proof and object are reused without rebuild or replay.";
  else d.qualification="Unchanged accepted supplier reused through the exact root-accepted Foundation physical PrefixTrace adapter. Original Crop623 source/object authority is preserved; no source modification or proof replay.";
 }
 const currentSupplier=post.declarations.find(x=>x.name==="returning_phase_eight_fifteen_prefix_late_profile");
 const oldSupplier=late.complete_supplier_declarations.find(x=>x.name===currentSupplier.name);
 if(!eq(oldSupplier.header,currentSupplier.header)||!eq(oldSupplier.definition,currentSupplier.definition))throw Error("Late public supplier body changed");
 const oldSource=oldSupplier.source;
 for(const k of Object.keys(currentSupplier))oldSupplier[k]=clone(currentSupplier[k]);
 oldSupplier.source=clone(post.source);
 oldSupplier.qualification="Exact same-cohort pending PostSeven public supplier. Complete current b18 source body is bound; public type and full theorem proof are identical to the historical supplier. Only source identity and declaration offsets change.";
 for(const x of late.supplier_source_files)if(x.role==="prior_source"){
  if(!eq(x.pin,oldSource))throw Error("Unexpected Late source-file supplier");
  x.pin=clone(post.source);
 }
 late.schema="p196.late-fifteen.repaired-postseven-source-api.v1";
 const context={
  ordered_target_modules:targets,endpoint_counts:[2,2],source_edits:0,
  accepted_foundation_record:I.foundationRecord,
  accepted_foundation_source:I.foundation.source,accepted_foundation_object:I.foundation.object,
  accepted_foundation_role:"INPUT_ONLY_NEVER_BUILD_OR_REPLAY",
  original_crop_required_records:I.requiredPin,
  original_crop_required_count:101,accepted_logical_supplier_count:102,
  actual_successor:clone(nulls),
  reuse:{postseven_repair_genuine:I.postGenuine,late_original_source_genuine:I.lateGenuine,late_exact_normalization_genuine:I.normalizationGenuine},
  native_status:"TWO_TARGETS_UNCOMPILED",
  runtime_map_created:false
 };
 post.source_pair_binding=clone(context);post.source_pair_binding.pending_ancestors=[];
 late.source_pair_binding=clone(context);late.source_pair_binding.pending_ancestors=[post.module];
 const records=clone(I.requiredRecords);
 const own=new Map([[post.module,post],[late.module,late]]);
 const foundationImports=I.foundation.complete_original_source_binding.imports;
 const importsFor=n=>n===foundation?foundationImports:own.has(n)?own.get(n).imports:records[n]?.imports;
 const fullOrder=[],active=new Set(),done=new Set();
 const visit=n=>{
  if(done.has(n))return;
  if(active.has(n))throw Error("Cyclic source dependency "+n);
  const im=importsFor(n);if(!Array.isArray(im))throw Error("Unresolved project import "+n);
  active.add(n);for(const m of im)if(m.startsWith("P196."))visit(m);
  active.delete(n);done.add(n);fullOrder.push(n);
 };
 targets.forEach(visit);
 const original=fullOrder.filter(n=>n!==foundation&&!own.has(n));
 if(original.length!==101||Object.keys(records).length!==101||!original.every(n=>records[n]))throw Error("Original closure is not exact101");
 const ancestors=n=>{const a=new Set();const walk=m=>{for(const x of importsFor(m)||[]){if(own.has(x))a.add(x);if(x.startsWith("P196."))walk(x);}};walk(n);return fullOrder.filter(x=>a.has(x));};
 const accepted=fullOrder.filter(n=>!own.has(n));
 const deps=clone(I.previousDependencies);
 deps.schema="p196.postseven-late.accepted-foundation-source-pair-dependencies.v1";
 deps.status="EXACT_SOURCE_PAIR_LOGICAL_CLOSURE_PENDING_RUNTIME_SUCCESSOR";
 deps.original_required_records=records;
 deps.accepted_foundation={...deps.accepted_foundation,role:"ACCEPTED_INPUT_ONLY",complete_record:I.foundationRecord,complete_original_source_binding:clone(I.foundation.complete_original_source_binding),complete_original_target_receipt:clone(I.foundation.complete_original_target_receipt),proof_rebuilds:0,proof_replays:0,runtime_map_record:null};
 deps.future_targets=[post,late].map(a=>({module:a.module,source:clone(a.source),imports:clone(a.imports),endpoints:clone(a.printed_endpoints),complete_public_types:clone(a.public_types),accepted_dependencies:accepted,pending_ancestors:ancestors(a.module),source_only:true}));
 deps.topological_order=fullOrder;
 deps.actual_successor=clone(nulls);
 deps.no_input_union=true;
 deps.qualification="Exact two-source closure only: all101 original Crop623 required records are unchanged, Foundation is separately root-accepted input, and PostSeven followed by LateFifteen are uncompiled targets. No new runtime map, intake output, transport, or frozen source identity is asserted.";
 const scope={
  schema:"p196.postseven-late.source-pair-scope.v1",status:"SOURCE_ONLY_UNCOMPILED",
  fixed_parent:I.parent,ordered_targets:deps.future_targets.map(x=>({module:x.module,source:x.source,imports:x.imports,endpoints:x.endpoints,pending_ancestors:x.pending_ancestors})),
  target_count:2,endpoint_counts:[2,2],endpoint_count:4,
  accepted_inputs:{original_crop_required_count:101,original_crop_required_records:I.requiredPin,accepted_foundation:I.foundationRecord,accepted_foundation_root:I.foundationAcceptance,logical_supplier_count:102},
  existing_intake_authority:I.pendingIntakeHandoff,intake_status:"AUTHOR_CLOSED_PENDING_GENUINE_ACTIVATION_AND_ACTUAL_OUTPUT",
  actual_successor:clone(nulls),accepted_proof_rebuilds:0,accepted_proof_replays:0,
  source_changes:0,public_type_changes:0,source_native_status:"UNCOMPILED",
  companions_selected:[],source_pair_only:true,runtime_map_created:false,
  historical_failed_cohort:{master:I.master,overall_status:"failed",completed_targets:[foundation],failed_source:I.failedPost,failed_module:post.module,unrun_module:late.module},
  P196:"UNDECIDED"
 };
 return {post,late,dependencies:deps,scope};
}

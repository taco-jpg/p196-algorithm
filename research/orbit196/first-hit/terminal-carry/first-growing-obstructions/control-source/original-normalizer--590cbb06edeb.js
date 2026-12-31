async function normalize133(inputTargets){
 const H=eval("("+load("RootHFunction")+")"),getContent=eval("("+load("getContentFunction")+")"),fetchExact=eval("("+load("rootFetchRawUnverifiedFunction")+")"),pub=eval("("+load("CP162CloudPublishTextFunction")+")");
 const basis=load("basis132"),by=new Map(basis.map(x=>[x.module,x])),ts=new Map(inputTargets.map(x=>[x.module,x])),order=new Map(inputTargets.map((x,i)=>[x.module,i])),union=new Map(),per=[];
 for(const t of inputTargets){
  const accepted=new Map(),pending=new Map(),visiting=new Set();
  function visit(m){if(!m.startsWith("P196.")||accepted.has(m)||pending.has(m))return;if(visiting.has(m))throw Error("cycle "+m);visiting.add(m);const r=by.get(m)||ts.get(m);if(!r)throw Error("unknown import "+m);r.imports.forEach(visit);visiting.delete(m);if(by.has(m)){accepted.set(m,r);union.set(m,r);}else{if(order.get(m)>=order.get(t.module))throw Error("non-earlier dependency "+m);pending.set(m,{module:r.module,source:r.source,imports:r.imports,object:null,status:"EARLIER_CURRENT_TARGET_REQUIRES_ALL_THREE_PASS",independent_source_peer:r.independent_source_peer});}}
  t.imports.forEach(visit);per.push({module:t.module,source:t.source,accepted_modules:[...accepted.keys()],pending:[...pending.values()]});
 }
 await pub("Native133OriginalQualifiedPlans",{schema:"p196.native133.original-qualified-plans.v1",targets:inputTargets,qualification:"Historical source/API authority retained byte-for-byte in this record. Current accepted bindings supersede older pending metadata only; no source/audit or theorem change."});
 const manifest={schema:"p196.native133.current-dependency-overlay.v1",accepted_basis:load("basis132Pins"),accepted_ledger:load("ledger132Pins"),accepted:[...union.values()],target_closures:per,original_qualified_plans:load("Native133OriginalQualifiedPlansPins"),current_parent_admissions:load("Native132AdmissionsPins"),current_parent_validation:load("Native132ValidationPins"),frozen_source_selection:load("Native133FrozenSelectionPins"),preentry_unentered_source_hashes:["33e3abe0c7438b4fc660dccd4191aba0b9c3d5ab","a27f55055bdd0d4f4eb1cd6b91ea462213774c66"],failed_source_replay:false,new_source_native_entries:0,source_or_audit_changes:0};
 await pub("Native133CurrentDependencyOverlay",manifest);
 const out=inputTargets.map((old,i)=>{
  const p=per[i],t=JSON.parse(JSON.stringify(old));
  for(const k of ["latest_authority_overlay","current_verified_closure","historical_author_binding","current_parent_observation"])delete t[k];
  t.historical_qualified_plan={pin:load("Native133OriginalQualifiedPlansPins"),index:i,module:old.module,source:old.source};
  t.accepted_basis=load("basis132Pins");t.accepted_ledger=load("ledger132Pins");t.accepted_provider_manifest=load("Native133CurrentDependencyOverlayPins");t.accepted_parent_modules=p.accepted_modules;t.accepted_parent_count=p.accepted_modules.length;t.accepted_provider_count=p.accepted_modules.length;
  t.pending_external_sources=[];t.pending_dependencies=p.pending;t.pending_supplier_modules=[];t.earlier_new_modules=p.pending.map(x=>x.module);t.current_packet_prerequisites=p.pending.map(x=>x.module);
  t.current_import_bindings=t.imports.filter(m=>m.startsWith("P196.")).map(m=>{const r=by.get(m)||ts.get(m);return{module:m,source:r.source,object:by.has(m)?r.object:null,kind:by.has(m)?"ACCEPTED_PARENT_REUSE":"EARLIER_CURRENT_TARGET_REQUIRES_PASS"};});
  t.current_binding_authority=load("Native133CurrentDependencyOverlayPins");t.current_source_invocations=0;t.prior_source_invocation_count=0;t.current_source_native_entries=0;t.current_operation_native_entries=0;t.expected_object=null;
  t.source_peer_status="CLOSED_CURRENT_SOURCE_API_NATIVE_PENDING";return t;
 });
 store("Native133NormalizedTargets",out);return{targets:out.length,exports:out.reduce((s,t)=>s+t.ordered_public_endpoints.length,0),parents:union.size,overlay:load("Native133CurrentDependencyOverlayPins")};
}
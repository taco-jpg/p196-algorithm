async function normalize135(inputTargets){
 const H=eval("("+load("RootHFunction")+")"),getContent=eval("("+load("getContentFunction")+")"),fetchExact=eval("("+load("rootFetchRawUnverifiedFunction")+")"),pub=eval("("+load("CP162CloudPublishTextFunction")+")");
 const auditPins=new Map();
 for(const t of inputTargets){
  const body=await fetchExact(t.source),imports=[...body.matchAll(/^import\s+(\S+)\s*$/gm)].map(m=>m[1]);
  if(JSON.stringify(imports)!==JSON.stringify(t.imports))throw Error("Complete literal imports mismatch "+t.module);
  const a=t.literal_type_audit,pin=typeof a==="string"?(t.literal_imported_audit?.pin||t.literal_imported_audit):a;
  if(!pin?.blob||!pin?.sha256||!Number.isSafeInteger(pin.bytes))throw Error("Literal audit pin missing "+t.module);
  const textAudit=typeof a==="string"?a:await fetchExact(pin);
  if(JSON.stringify(H(textAudit))!==JSON.stringify(pin))throw Error("Literal audit exact bytes mismatch "+t.module);
  auditPins.set(t.module,pin);
 }
 const basis=load("basis134"),by=new Map(basis.map(x=>[x.module,x])),ts=new Map(inputTargets.map(x=>[x.module,x])),order=new Map(inputTargets.map((x,i)=>[x.module,i])),union=new Map(),per=[];
 for(const t of inputTargets){
  const accepted=new Map(),pending=new Map(),visiting=new Set();
  function visit(m){if(!m.startsWith("P196.")||accepted.has(m)||pending.has(m))return;if(visiting.has(m))throw Error("cycle "+m);visiting.add(m);const r=by.get(m)||ts.get(m);if(!r)throw Error("unknown import "+m);r.imports.forEach(visit);visiting.delete(m);if(by.has(m)){accepted.set(m,r);union.set(m,r);}else{if(order.get(m)>=order.get(t.module))throw Error("non-earlier dependency "+m);pending.set(m,{module:r.module,source:r.source,imports:r.imports,object:null,status:"EARLIER_CURRENT_TARGET_REQUIRES_ALL_THREE_PASS",independent_source_peer:r.independent_source_peer});}}
  t.imports.forEach(visit);per.push({module:t.module,source:t.source,accepted_modules:[...accepted.keys()],pending:[...pending.values()]});
 }
 await pub("Native135OriginalQualifiedPlans",{schema:"p196.native135.original-qualified-plans.v1",targets:inputTargets,qualification:"Historical source/API authority retained byte-for-byte in this record. Current accepted bindings supersede older pending metadata only; no source/audit or theorem change."});
 const manifest={schema:"p196.native135.current-dependency-overlay.v1",accepted_basis:load("basis134Pins"),accepted_ledger:load("ledger134Pins"),accepted:[...union.values()],target_closures:per,original_qualified_plans:load("Native135OriginalQualifiedPlansPins"),current_parent_admissions:load("Native134AdmissionsPins"),current_parent_validation:load("Native134ValidationPins"),frozen_source_selection:load("Native135FrozenSelectionPins"),preentry_unentered_source_hashes:["33e3abe0c7438b4fc660dccd4191aba0b9c3d5ab","a27f55055bdd0d4f4eb1cd6b91ea462213774c66","16cbb18d1c9ff41dfb3b86dbd56bc0ada24f65d2","aadca7fd9c0c6c205d1256beea31d06488c97e22"],failed_sources_never_replayed:["29fa38a7f45b26549476913d1f1ba4e3cc18e192","0807aabe91fad3ef435772a9d389b29ec79e5e21","748892fa662e75ace8d1f14c5500b201076c7f78","55acea3f48ef41acbb78651bf022604f0503e047","db075006902e7c061bc38e22e06091bccb355d40"],previous_blocked_sources_first_entry:["84f825af17ef8231d3ff5009ccfc463ddf193e02"],failed_source_replay:false,new_source_native_entries:0,source_or_audit_changes:0};
 await pub("Native135CurrentDependencyOverlay",manifest);
 const out=inputTargets.map((old,i)=>{
  const p=per[i],t=JSON.parse(JSON.stringify(old));
  for(const k of ["latest_authority_overlay","current_verified_closure","historical_author_binding","current_parent_observation"])delete t[k];
  t.literal_type_audit=auditPins.get(t.module);
  t.historical_qualified_plan={pin:load("Native135OriginalQualifiedPlansPins"),index:i,module:old.module,source:old.source};
  t.accepted_basis=load("basis134Pins");t.accepted_ledger=load("ledger134Pins");t.accepted_provider_manifest=load("Native135CurrentDependencyOverlayPins");t.accepted_parent_modules=p.accepted_modules;t.accepted_parent_count=p.accepted_modules.length;t.accepted_provider_count=p.accepted_modules.length;
  t.pending_external_sources=[];t.pending_dependencies=p.pending;t.pending_supplier_modules=[];t.earlier_new_modules=p.pending.map(x=>x.module);t.current_packet_prerequisites=p.pending.map(x=>x.module);
  t.current_import_bindings=t.imports.filter(m=>m.startsWith("P196.")).map(m=>{const r=by.get(m)||ts.get(m);return{module:m,source:r.source,object:by.has(m)?r.object:null,kind:by.has(m)?"ACCEPTED_PARENT_REUSE":"EARLIER_CURRENT_TARGET_REQUIRES_PASS"};});
  t.current_binding_authority=load("Native135CurrentDependencyOverlayPins");t.current_source_invocations=0;t.prior_source_invocation_count=0;t.current_source_native_entries=0;t.current_operation_native_entries=0;t.expected_object=null;
  t.source_peer_status="CLOSED_CURRENT_SOURCE_API_NATIVE_PENDING";return t;
 });
 store("Native135NormalizedTargets",out);return{targets:out.length,exports:out.reduce((s,t)=>s+t.ordered_public_endpoints.length,0),parents:union.size,overlay:load("Native135CurrentDependencyOverlayPins")};
}

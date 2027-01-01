function buildNative25Manifest(d,H){
 const same=(a,b)=>H.equal(a,b),must=(v,m)=>{if(!v)throw Error(m)},at=(v,p)=>p.reduce((x,k)=>x[k],v);
 must(d.targets.length===5,"Exactly the fixed five fresh sources");
 const old=d.prior_manifest.data,providers=d.actual164.data.providers,ids=d.current1084.data.excluded_source_ids;
 must(providers.length===164&&providers.reduce((n,p)=>n+p.object.bytes,0)===84910496,"Exact current164 baseline");
 must(ids.length===1084&&new Set(ids).size===1084,"Exact current1084 exclusion set");
 const available=new Set(providers.map(p=>p.module)),build=[],drivers={};
 for(const [index,x] of d.targets.entries()){
  const a=x.API.data,p=x.peer.data,module=a.subject.module,pc=x.peer_findings_check;
  must(["SUBJECT","TOP_LEVEL"].includes(x.peer_identity_layout),"Explicit exact peer identity layout");
  const ps=x.peer_identity_layout==="TOP_LEVEL"?p:p.subject;
  for(const w of [x.source,x.driver,x.API,x.peer])must(same(H.textPin(w.raw),w.pin),"Complete immutable target");
  must(same(a.subject.source,x.source.pin)&&same(a.subject.driver,x.driver.pin),"Whole API subject identity");
  must(at(a,x.api_source_text_path)===x.source.raw&&at(a,x.api_driver_text_path)===x.driver.raw,"Whole source and driver bytes");
  must(["COMPLETE_SOURCE_AND_IMPORTED_TYPE_PEER_CLOSED_NATIVE_PENDING","CLOSED_SOURCE_TYPE_API_REVIEW_PENDING_NATIVE"].includes(p.status)&&same(at(p,pc.path),pc.expected)&&same(ps.source,x.source.pin)&&same(ps.driver,x.driver.pin)&&same(ps.API,x.API.pin),"Closed exact source/type/API peer");
  must(!ids.includes(x.source.pin.git_blob)&&!available.has(module),"Fresh unconsumed subject");
  const imports=[...x.source.raw.matchAll(/^import ([^\n]+)$/gm)].flatMap(m=>m[1].trim().split(/\s+/));
  must(imports.every(i=>available.has(i)||old.official_sdk_modules.includes(i)),"Topological current import closure");
  const audits=at(a,x.api_ordered_audits_path),namespace=a.subject.namespace||module;
  must(a.public_types.length>0,"Complete public type packet");
  const sourceAudits=[...x.source.raw.matchAll(/^#print axioms\s+(\S+)$/gm)].map(m=>m[1].includes(".")?m[1]:namespace+"."+m[1]);
  const driverAudits=[...x.driver.raw.matchAll(/^#print axioms\s+(\S+)$/gm)].map(m=>m[1]);
  must(same(sourceAudits,audits)&&same(driverAudits,audits),"Exact ordered source/driver audits");
  const audit={module,source:x.driver.pin,relative_source:module.replaceAll(".","/")+"ImportedPublicTypes.lean",public_type_count:a.public_types.length,structure_field_count:a.public_types.filter(t=>["STRUCTURE_FIELD","GENERATED_STRUCTURE_PROJECTION"].includes(t.kind)).length,audits};
  const row={index,module,relative_source:module.replaceAll(".","/")+".lean",source:x.source.pin,role:"new_guard_source",imports,audits,namespace,api:x.API.pin,peer:x.peer.pin,public_type_audit:audit,evidence_kind:"WHOLE_SOURCE_FULL_IMPORTED_PUBLIC_TYPES_DISTINCT_PEER_NATIVE_PENDING",api_source_text_path:x.api_source_text_path,api_driver_text_path:x.api_driver_text_path,api_ordered_audits_path:x.api_ordered_audits_path,peer_status:p.status,peer_findings_check:pc,peer_identity_layout:x.peer_identity_layout};
  build.push(row);drivers[module]=audit;available.add(module);
 }
 const verified=validateNative24Authority(d,H),ad=verified.adoption,m=JSON.parse(JSON.stringify(old));
 m.schema="P196_FINITE196_NATIVE25_MANIFEST_V1";m.status="FIXED_FRESH_SOURCES_READY_FOR_DISTINCT_CONTROL_REVIEW";
 m.checkpoint_root="research/checkpoints/494839-finite196-native25";m.workflow_path=".github/workflows/research-494839-finite196-native25-once.yml";m.activation_path=m.checkpoint_root+"/ACTIVATE.json";
 m.baseline.actual164=d.actual164.pin;m.baseline.native24_adoption=d.native24_adoption.pin;m.baseline.current1084=d.current1084.pin;m.baseline.native24_ratification=d.native24_ratification.pin;
 m.baseline.native24_member_readback=ad.binary_full_readback;m.baseline.native24_raw_evidence_checkpoint=ad.physical_checkpoint.commit;
 m.baseline.native24_raw_evidence_checkpoint_readback=d.prior_physical_readback.pin;
 m.baseline.native24_adoption_checkpoint=d.authority_checkpoint;m.baseline.native24_adoption_checkpoint_readback=d.authority_checkpoint_readback.pin;
 m.baseline.native24_adopter_actual_receipt=d.native24_adopter_receipt.pin;m.baseline.native24_adopter_resolved_history=d.native24_resolved_history.pin;m.baseline.native24_adopter_initial_uncertainty=d.native24_initial_uncertainty.pin;
 m.current_consumption={authority:d.current1084.pin,count:1084,excluded_source_ids:ids};m.build_order=build;m.public_type_audits_by_module=drivers;
 m.counts={copied_providers:providers.length,copied_object_bytes:providers.reduce((n,p)=>n+p.object.bytes,0),new_sources:build.length,source_bytes:build.reduce((n,t)=>n+t.source.bytes,0),drivers:build.length,driver_bytes:build.reduce((n,t)=>n+t.public_type_audit.source.bytes,0),public_types:build.reduce((n,t)=>n+t.public_type_audit.public_type_count,0),ordered_audits:build.reduce((n,t)=>n+t.audits.length,0)};
 must(same(m.counts,{"copied_providers":164,"copied_object_bytes":84910496,"new_sources":5,"source_bytes":70465,"drivers":5,"driver_bytes":6728,"public_types":12,"ordered_audits":12}),"Exact PrimitiveTwo, Eighteen, NineRight, RootLocal, NineReturnSigns fixed cohort");
 m.current_parent_qualification=d.current_parent_qualification.pin;
 m.qualification="Only the fixed five distinct peer-closed fresh sources and their complete imported-type drivers may execute. All164 admitted providers are copied with their complete original scopes; first163 rows and held BaseSafety separate source/type origins remain literal. Native24 admitted corrected TwoCell2a6, consumed all four entered identities, and rejected Primitive7306, Eighteen13ab and NineRightf84c, with zero uninvoked sources. Native24 had two completed data-builder evaluations and one distinct immutable result after host-reset recovery; the initial uncertainty and resolved receipt are both retained. One original native activation, one actual observer and one original log request occurred. Native23 publisher2/native1 and Native16 observer2/complete1 remain distinct historical facts. Fresh order: PrimitiveTwo, EighteenObstruction, NineRightDefect, NineLocalSignFlip, NineReturnSigns. All current dependency owners match exact admitted or selected sources without historical source overrides. Original source/type/runtime/object/axiom gates remain literal; no accepted source, provider, type driver or original endpoint is replayed.";
 return m;
}

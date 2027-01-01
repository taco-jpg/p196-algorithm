function buildNative11Manifest(d,H){
 const same=(a,b)=>H.equal(a,b),must=(v,m)=>{if(!v)throw Error(m)},at=(v,p)=>p.reduce((x,k)=>x[k],v);
 must(d.targets.length>0,"Nonempty explicitly selected fresh source list");
 const old=d.prior_manifest.data,providers=d.actual127.data.providers,ids=d.current1033.data.excluded_source_ids;
 must(providers.length===127&&providers.reduce((n,p)=>n+p.object.bytes,0)===70841304,"Exact current127 baseline");
 must(ids.length===1033&&new Set(ids).size===1033,"Exact current1033 exclusion set");
 const available=new Set(providers.map(p=>p.module)),build=[],drivers={};
 for(const [index,x] of d.targets.entries()){
  const a=x.API.data,p=x.peer.data,module=a.subject.module,pc=x.peer_findings_check;
  for(const w of [x.source,x.driver,x.API,x.peer])must(same(H.textPin(w.raw),w.pin),"Complete immutable target");
  must(same(a.subject.source,x.source.pin)&&same(a.subject.driver,x.driver.pin),"Whole API subject identity");
  must(at(a,x.api_source_text_path)===x.source.raw&&at(a,x.api_driver_text_path)===x.driver.raw,"Whole source and driver bytes");
  must(p.status==="COMPLETE_SOURCE_AND_IMPORTED_TYPE_PEER_CLOSED_NATIVE_PENDING"&&same(at(p,pc.path),pc.expected)&&same(p.subject.source,x.source.pin)&&same(p.subject.driver,x.driver.pin)&&same(p.subject.API,x.API.pin),"Closed exact source/type/API peer");
  must(!ids.includes(x.source.pin.git_blob)&&!available.has(module),"Fresh unconsumed subject");
  const imports=[...x.source.raw.matchAll(/^import ([^\n]+)$/gm)].flatMap(m=>m[1].trim().split(/\s+/));
  must(imports.every(i=>available.has(i)||old.official_sdk_modules.includes(i)),"Topological current import closure");
  const audits=at(a,x.api_ordered_audits_path),namespace=a.subject.namespace||module;
  must(a.public_types.length>0,"Complete public type packet");
  const sourceAudits=[...x.source.raw.matchAll(/^#print axioms\s+(\S+)$/gm)].map(m=>m[1].includes(".")?m[1]:namespace+"."+m[1]);
  const driverAudits=[...x.driver.raw.matchAll(/^#print axioms\s+(\S+)$/gm)].map(m=>m[1]);
  must(same(sourceAudits,audits)&&same(driverAudits,audits),"Exact ordered source/driver audits");
  const audit={module,source:x.driver.pin,relative_source:module.replaceAll(".","/")+"ImportedPublicTypes.lean",public_type_count:a.public_types.length,structure_field_count:a.public_types.filter(t=>["STRUCTURE_FIELD","GENERATED_STRUCTURE_PROJECTION"].includes(t.kind)).length,audits};
  const row={index,module,relative_source:module.replaceAll(".","/")+".lean",source:x.source.pin,role:"new_guard_source",imports,audits,namespace,api:x.API.pin,peer:x.peer.pin,public_type_audit:audit,evidence_kind:"WHOLE_SOURCE_FULL_IMPORTED_PUBLIC_TYPES_DISTINCT_PEER_NATIVE_PENDING",api_source_text_path:x.api_source_text_path,api_driver_text_path:x.api_driver_text_path,api_ordered_audits_path:x.api_ordered_audits_path,peer_status:p.status,peer_findings_check:pc};
  build.push(row);drivers[module]=audit;available.add(module);
 }
 const m=JSON.parse(JSON.stringify(old));
 m.schema="P196_FINITE196_NATIVE11_MANIFEST_V1";
 m.status="FIXED_FRESH_SOURCES_READY_FOR_DISTINCT_CONTROL_REVIEW";
 m.checkpoint_root="research/checkpoints/494839-finite196-native11";
 m.workflow_path=".github/workflows/research-494839-finite196-native11-once.yml";
 m.activation_path=m.checkpoint_root+"/ACTIVATE.json";
 m.baseline.actual127=d.actual127.pin;
 m.baseline.native10_adoption=d.native10_adoption.pin;
 m.baseline.current1033=d.current1033.pin;
 m.baseline.native10_ratification=d.native10_ratification.pin;
 m.baseline.native10_member_readback=d.native10_ratification.data.verification.member_readback;
 m.baseline.native10_raw_evidence_checkpoint=d.native10_ratification.data.original.physical_commit;
 must(/^[0-9a-f]{40}$/.test(d.native10_adoption_checkpoint),"Exact Root Native10 authority checkpoint");
 m.baseline.native10_adoption_checkpoint=d.native10_adoption_checkpoint;
 m.current_consumption={authority:d.current1033.pin,count:1033,excluded_source_ids:ids};
 m.build_order=build;m.public_type_audits_by_module=drivers;
 m.counts={copied_providers:providers.length,copied_object_bytes:providers.reduce((n,p)=>n+p.object.bytes,0),new_sources:build.length,source_bytes:build.reduce((n,t)=>n+t.source.bytes,0),drivers:build.length,driver_bytes:build.reduce((n,t)=>n+t.public_type_audit.source.bytes,0),public_types:build.reduce((n,t)=>n+t.public_type_audit.public_type_count,0),ordered_audits:build.reduce((n,t)=>n+t.audits.length,0)};
 m.current_parent_qualification=d.current_parent_qualification.pin;
 m.qualification="Only the explicitly selected fresh sources and their complete imported public-type drivers may execute. All127 admitted provider rows retain their complete original source/object/evidence scopes and are copied without source or type replay. Native10 original routes remain closed. Source/type counts are derived from the exact selected API list; no optional source is added by the controller. Original definitions/checker unchanged; the actual196 certificate and unrestricted no-finite-DFA goals remain open.";
 return m;
}

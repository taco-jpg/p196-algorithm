function buildNative30Manifest(d,H){
 const same=(a,b)=>H.equal(a,b),must=(v,m)=>{if(!v)throw Error(m)},at=(v,p)=>p.reduce((x,k)=>x[k],v);
 must(d.targets.length===6,"Exactly the fixed six fresh sources");
 const old=d.prior_manifest.data,providers=d.actual180.data.providers,ids=d.current1108.data.excluded_source_ids;
 must(providers.length===180&&providers.reduce((n,p)=>n+p.object.bytes,0)===94689880,"Exact current180 baseline");
 must(ids.length===1108&&new Set(ids).size===1108,"Exact current1108 exclusion set");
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
 const verified=validateNative29Authority(d,H),ad=verified.adoption,m=JSON.parse(JSON.stringify(old));
 m.schema="P196_FINITE196_NATIVE30_MANIFEST_V1";m.status="FIXED_FRESH_SOURCES_READY_FOR_DISTINCT_CONTROL_REVIEW";
 m.checkpoint_root="research/checkpoints/494839-finite196-native30";m.workflow_path=".github/workflows/research-494839-finite196-native30-once.yml";m.activation_path=m.checkpoint_root+"/ACTIVATE.json";
 m.baseline.actual180=d.actual180.pin;m.baseline.native29_adoption=d.native29_adoption.pin;m.baseline.current1108=d.current1108.pin;m.baseline.native29_ratification=d.native29_ratification.pin;
 m.baseline.native29_member_readback=ad.binary_full_readback;m.baseline.native29_raw_evidence_checkpoint=ad.physical_checkpoint.commit;
 m.baseline.native29_raw_evidence_checkpoint_readback=d.prior_physical_readback.pin;
 m.baseline.native29_adoption_checkpoint=d.authority_checkpoint;m.baseline.native29_adoption_checkpoint_readback=d.authority_checkpoint_readback.pin;
 m.baseline.native29_adopter_actual_receipt=d.native29_adopter_receipt.pin;m.baseline.native29_observer_actual_receipt=d.native29_observer_receipt.pin;
 m.baseline.native29_custody=d.prior_custody.pin;
 m.current_consumption={authority:d.current1108.pin,count:1108,excluded_source_ids:ids};m.build_order=build;m.public_type_audits_by_module=drivers;
 m.counts={copied_providers:providers.length,copied_object_bytes:providers.reduce((n,p)=>n+p.object.bytes,0),new_sources:build.length,source_bytes:build.reduce((n,t)=>n+t.source.bytes,0),drivers:build.length,driver_bytes:build.reduce((n,t)=>n+t.public_type_audit.source.bytes,0),public_types:build.reduce((n,t)=>n+t.public_type_audit.public_type_count,0),ordered_audits:build.reduce((n,t)=>n+t.audits.length,0)};
 must(same(m.counts,d.expected_counts)&&m.counts.copied_providers===180&&m.counts.copied_object_bytes===94689880&&m.counts.new_sources===6&&m.counts.drivers===6&&m.counts.source_bytes===92593&&m.counts.driver_bytes===11401&&m.counts.public_types===14&&m.counts.ordered_audits===14,"Exact fixed six-source Native30 cohort");
 m.current_parent_qualification=d.current_parent_qualification.pin;
 m.source_packet_checkpoint={commit:d.source_checkpoint,readback:d.source_checkpoint_readback.pin};
 m.historical_native29_pre_entry_comment_successor=old.pre_entry_comment_successor;delete m.pre_entry_comment_successor;
 m.historical_native29_peer_status_qualification=old.peer_status_qualification;delete m.peer_status_qualification;
 m.historical_native29_parent_owner_qualification=old.parent_owner_qualification;
 m.parent_owner_qualification=d.flatdebt_parent_join.pin;
 m.qualification="Only the fixed six closed fresh source/type packets may execute in their declared topological order. All180 qualified providers retain complete original scopes, including the first173 literal rows and held BaseSafety distinct source/type origins. Native29 admitted seven sources with23 complete types/audits; nine sources were consumed, LongCap and GrowthDebt were rejected, and FlatDebt was explicitly uninvoked. Exact Root ratification,121 whole original members and one observer/one data-adopter/one original log remain authoritative. Native29 publisher2/native1 records the first read-only canonical-path404 separately. Native24 data2/completions2/distinct-result1 and Native25 zero-entry/no-adoption stay literal. The sole FlatDebt historical GrowthDebt owner resolves only through the pinned exact dad09 successor adjunct; own source/driver/API stay literal. Source/type/runtime/object/axiom gates remain literal. Root alone activates and evaluates actual evidence.";

 return m;
}

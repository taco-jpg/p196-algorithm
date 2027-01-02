function buildNative29Manifest(d,H){
 const same=(a,b)=>H.equal(a,b),must=(v,m)=>{if(!v)throw Error(m)},at=(v,p)=>p.reduce((x,k)=>x[k],v);
 must(d.targets.length===10,"Exactly the fixed ten fresh sources");
 const old=d.prior_manifest.data,providers=d.actual173.data.providers,ids=d.current1099.data.excluded_source_ids;
 must(providers.length===173&&providers.reduce((n,p)=>n+p.object.bytes,0)===90506944,"Exact current173 baseline");
 must(ids.length===1099&&new Set(ids).size===1099,"Exact current1099 exclusion set");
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
 const verified=validateNative28Authority(d,H),ad=verified.adoption,m=JSON.parse(JSON.stringify(old));
 m.schema="P196_FINITE196_NATIVE29_MANIFEST_V1";m.status="FIXED_FRESH_SOURCES_READY_FOR_DISTINCT_CONTROL_REVIEW";
 m.checkpoint_root="research/checkpoints/494839-finite196-native29";m.workflow_path=".github/workflows/research-494839-finite196-native29-once.yml";m.activation_path=m.checkpoint_root+"/ACTIVATE.json";
 m.baseline.actual173=d.actual173.pin;m.baseline.native28_adoption=d.native28_adoption.pin;m.baseline.current1099=d.current1099.pin;m.baseline.native28_ratification=d.native28_ratification.pin;
 m.baseline.native28_member_readback=ad.binary_full_readback;m.baseline.native28_raw_evidence_checkpoint=ad.physical_checkpoint.commit;
 m.baseline.native28_raw_evidence_checkpoint_readback=d.prior_physical_readback.pin;
 m.baseline.native28_adoption_checkpoint=d.authority_checkpoint;m.baseline.native28_adoption_checkpoint_readback=d.authority_checkpoint_readback.pin;
 m.baseline.native28_adopter_actual_receipt=d.native28_adopter_receipt.pin;m.baseline.native28_observer_actual_receipt=d.native28_observer_receipt.pin;
 m.current_consumption={authority:d.current1099.pin,count:1099,excluded_source_ids:ids};m.build_order=build;m.public_type_audits_by_module=drivers;
 m.counts={copied_providers:providers.length,copied_object_bytes:providers.reduce((n,p)=>n+p.object.bytes,0),new_sources:build.length,source_bytes:build.reduce((n,t)=>n+t.source.bytes,0),drivers:build.length,driver_bytes:build.reduce((n,t)=>n+t.public_type_audit.source.bytes,0),public_types:build.reduce((n,t)=>n+t.public_type_audit.public_type_count,0),ordered_audits:build.reduce((n,t)=>n+t.audits.length,0)};
 must(same(m.counts,{"copied_providers":173,"copied_object_bytes":90506944,"new_sources":10,"source_bytes":146674,"drivers":10,"driver_bytes":24466,"public_types":32,"ordered_audits":32}),"Exact fixed ten-source Native29 cohort");
 m.current_parent_qualification=d.current_parent_qualification.pin;
 m.baseline.native28_custody=d.prior_custody.pin;
 m.source_packet_checkpoint={commit:d.source_checkpoint,readback:d.source_checkpoint_readback.pin};
 m.pre_entry_comment_successor={old_source:d.normalized_comment_inverse.data.before,new_source:d.normalized_comment_peer.data.subject.source,driver:d.normalized_comment_peer.data.subject.driver,API:d.normalized_comment_peer.data.subject.API,peer:d.normalized_comment_peer.pin,inverse:d.normalized_comment_inverse.pin,finding:d.normalized_comment_finding.pin,old_source_entered:false,new_source_entered:false,scope:"CP732 preserves the prior source. Only one ordinary comment word changes; all declarations/proofs/types/driver and runtime gates remain literal."};
 m.parent_owner_qualification=d.flatdebt_parent_join.pin;m.peer_status_qualification=d.peer_status_adapter.pin;
 m.qualification="Only the fixed ten closed fresh source/type packets may execute in their declared topological order. All173 admitted providers retain complete original scopes, including the first171 literal rows and held BaseSafety distinct source/type origins. Native28 admitted repaired SixTwelveAliasSeam and ScalarSuffixGrowth with two complete types and audits; six sources were consumed, four rejected, none uninvoked or unresolved. Its exact Root ratification, whole-member byte custody and one observer/one data-adopter/one original log histories are bound without rewriting actual evidence labels. Prior Native24 data evaluations2/completions2/distinct-result1 and Native25 zero-entry/no-adoption remain separate. The sole FlatDebt historical GrowthDebt owner is qualified by the exact Root parent successor and status-only peer successor; all original APIs and closures remain literal. Source/type/runtime/object/axiom gates remain literal. Root alone activates and evaluates actual evidence.";

 return m;
}

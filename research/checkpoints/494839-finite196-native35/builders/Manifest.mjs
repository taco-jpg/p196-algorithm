function buildNative35Manifest(d,H){
 const same=(a,b)=>H.equal(a,b),must=(v,m)=>{if(!v)throw Error(m)},at=(v,p)=>p.reduce((x,k)=>x[k],v);
 must(d.selection_closed===true&&d.targets.length===9,"Exactly the fixed nine final peer-closed fresh sources");
 const old=d.prior_manifest.data,providers=d.actual195.data.providers,ids=d.current1130.data.excluded_source_ids;
 must(providers.length===195&&providers.reduce((n,p)=>n+p.object.bytes,0)===105690600,"Exact current195 baseline");
 must(ids.length===1130&&new Set(ids).size===1130,"Exact current1130 exclusion set");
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
 const verified=validateNative34Authority(d,H);must(verified.findings.length===0,"Actual Native34 authority verified");
 const m=JSON.parse(JSON.stringify(old));
 m.schema="P196_FINITE196_NATIVE35_MANIFEST_V1";m.status="FIXED_FRESH_SOURCES_READY_FOR_DISTINCT_CONTROL_REVIEW";
 m.checkpoint_root="research/checkpoints/494839-finite196-native35";m.workflow_path=".github/workflows/research-494839-finite196-native35-once.yml";m.activation_path=m.checkpoint_root+"/ACTIVATE.json";
 const bp={
 actual195:"actual195",current1130:"current1130",native34_adoption:"native34_adoption",native34_ratification:"native34_ratification",
 native34_member_readback:"prior_member_readback",native34_custody:"prior_custody",native34_raw_evidence_checkpoint_readback:"prior_physical_readback",
 native34_adoption_checkpoint_readback:"authority_checkpoint_readback",native34_adopter_actual_receipt:"native34_adopter_receipt",native34_adopter_entry:"native34_adopter_entry",
 native34_adopter_result:"native34_adopter_result",native34_adopter_peer:"native34_adopter_peer",native34_observer:"prior_observation",native34_observer_plan:"prior_observer_plan",
 native34_observer_input:"prior_observer_input",native34_observer_peer:"prior_observer_peer",native34_observer_actual_receipt:"prior_observer_receipt",native34_observer_entry:"prior_observer_entry",
 native34_original_log_receipt:"prior_log_receipt",native34_publication_receipt:"prior_publication_receipt",native34_publisher_entry:"prior_publisher_entry",
 native34_publisher_result:"prior_publisher_result",native34_original_manifest:"prior_manifest"};
 for(const [k,v]of Object.entries(bp))m.baseline[k]=d[v].pin;
 m.baseline.native34_raw_evidence_checkpoint=d.prior_member_readback.data.checkpoint_commit;
 m.baseline.native34_adoption_checkpoint=d.authority_checkpoint;
 m.current_consumption={authority:d.current1130.pin,count:1130,excluded_source_ids:ids};m.build_order=build;m.public_type_audits_by_module=drivers;
 m.counts={copied_providers:providers.length,copied_object_bytes:providers.reduce((n,p)=>n+p.object.bytes,0),new_sources:build.length,source_bytes:build.reduce((n,t)=>n+t.source.bytes,0),drivers:build.length,driver_bytes:build.reduce((n,t)=>n+t.public_type_audit.source.bytes,0),public_types:build.reduce((n,t)=>n+t.public_type_audit.public_type_count,0),ordered_audits:build.reduce((n,t)=>n+t.audits.length,0)};
 must(same(m.counts,d.expected_counts)&&m.counts.copied_providers===195&&m.counts.copied_object_bytes===105690600&&m.counts.new_sources===9&&m.counts.drivers===9&&m.counts.source_bytes===173535&&m.counts.driver_bytes===17402&&m.counts.public_types===28&&m.counts.ordered_audits===28,"Exact fixed nine-source Native35 cohort");
 m.historical_native34_current_parent_qualification=old.current_parent_qualification;
 m.current_parent_qualification=d.current_parent_qualification.pin;
 m.source_packet_checkpoint={commit:d.source_checkpoint,readback:d.source_checkpoint_readback.pin};
 m.current_source_metadata_adjuncts=(d.metadata_adjuncts||[]).map(w=>w.pin);
 m.qualification="Only the fixed nine full source/type packets may execute once in the declared order. All195 complete qualified provider rows and held BaseSafety distinct source/type origins are reused literally; no accepted source or type replay is authorized. Native34 actually admitted Contraction27b7, Returnedba4d and Peel507f with seven full types and seven audits; all five identities were consumed, Inward95f and Anchor763f rejected, none uninvoked or unresolved. First192 provider rows remain literal and current1130 is the exact exclusion union. Native34 publisher1/native1, observer1/complete1/valid1, data-adopter1 and original-log1 are exact. Native32 observer2/complete2/valid1 with both immutable outcomes, Native33 zero-entry/no-adoption, Native24 data2/complete2/distinct-result1 and Native25 zero-entry remain separate retained history. The outer current binary custody is prior192 plus native34; older nested keys remain literal. MinimumStockReset precedes Normalization; corrected CapWindow79471 precedes one-site repaired Resetf4d077. Fresh Inward9865 and Anchorcbab retain original measured rejections separately. Literal native311-runtime paths, all original source/type/object/axiom/partition gates, flat Root release and canonical uppercase publication paths are preserved. Root alone publishes activation and evaluates actual original evidence.";
 return m;
}

function buildFinite196Native5Manifest(){
 const IO=new Function("tools","store","load",load("io_raw")+";return{H,raw,get,put};")(tools,store,load),H=IO.H(),prior=load("native4_qualified106"),ready=new Set(prior.providers.map(x=>x.module));
 const path=(o,p)=>p.reduce((v,k)=>v[k],o),specs=load("finite196_native5_target_specs");
 const targets=specs.map((s,index)=>{
  const a=load(s.apiKey),peer=load(s.peerKey);if(!a||!peer)throw Error("Pending tuple "+s.name);
  const source=a.subject.source,driver=a.subject.driver,sourceRaw=path(a,s.sourcePath),driverRaw=path(a,s.driverPath),module=a.subject.module;
  if(!H.equal(H.textPin(sourceRaw),source)||!H.equal(H.textPin(driverRaw),driver))throw Error("Whole subject bytes "+s.name);
  if(!H.equal(peer.subject.source,source)||!H.equal(peer.subject.driver,driver)||!H.equal(peer.subject.API,load(s.apiKey+"_pin"))||!H.equal(path(peer,s.findingsPath),s.findingsExpected))throw Error("Independent peer tuple "+s.name);
  const imports=[...sourceRaw.matchAll(/^import\s+([^\r\n]+)/gm)].flatMap(x=>x[1].trim().split(/\s+/));
  if(ready.has(module)||imports.some(x=>!ready.has(x)&&!["Std","Lean"].includes(x)))throw Error("Fresh topological scope "+module);
  if(load("native4_current1006").excluded_source_ids.includes(source.git_blob))throw Error("Consumed source");
  const namespace=s.namespace,audits=path(a,s.auditsPath),driverAudits=[...driverRaw.matchAll(/^#print axioms\s+(\S+)/gm)].map(x=>x[1]),sourceAudits=[...sourceRaw.matchAll(/^#print axioms\s+(\S+)/gm)].map(x=>x[1].includes(".")?x[1]:namespace+"."+x[1]);
  if(!H.equal(sourceAudits,audits)||!H.equal(driverAudits,audits))throw Error("Ordered audits "+module);
  const forbidden=/\b(?:sorry|admit|native_decide)\b|^\s*(?:axiom|constant)\b/m;
  if(forbidden.test(sourceRaw)||forbidden.test(driverRaw))throw Error("Forbidden proof construct");
  const type={module:module+"ImportedPublicTypes",source:driver,relative_source:module.replaceAll(".","/")+"ImportedPublicTypes.lean",public_type_count:a.public_types.length,structure_field_count:0,audits};
  const target={index,module,relative_source:module.replaceAll(".","/")+".lean",source,role:"new_guard_source",imports,audits,namespace,api:load(s.apiKey+"_pin"),peer:load(s.peerKey+"_pin"),public_type_audit:type,evidence_kind:"WHOLE_SOURCE_FULL_IMPORTED_PUBLIC_TYPES_DISTINCT_PEER_NATIVE_PENDING",api_source_text_path:s.sourcePath,api_driver_text_path:s.driverPath,api_ordered_audits_path:s.auditsPath,peer_status:peer.status,peer_findings_check:{path:s.findingsPath,expected:s.findingsExpected}};
  store("finite196_native5_"+s.name,{api:a,api_pin:target.api,peer,peer_pin:target.peer,source:{raw:sourceRaw,pin:source},driver:{raw:driverRaw,pin:driver}});ready.add(module);return target;
 });
 const counts={copied_providers:prior.providers.length,copied_object_bytes:prior.providers.reduce((n,x)=>n+x.object.bytes,0),new_sources:targets.length,source_bytes:targets.reduce((n,x)=>n+x.source.bytes,0),drivers:targets.length,driver_bytes:targets.reduce((n,x)=>n+x.public_type_audit.source.bytes,0),public_types:targets.reduce((n,x)=>n+x.public_type_audit.public_type_count,0),ordered_audits:targets.reduce((n,x)=>n+x.audits.length,0)};
 if(!H.equal(counts,load("native5_expected_counts")))throw Error("Frozen counts mismatch "+JSON.stringify(counts));
 const old=load("finite196_native4_manifest"),root="research/checkpoints/494839-finite196-native5";
 return{schema:"P196_FINITE196_NATIVE5_MANIFEST_V1",status:"FIXED_FRESH_SOURCES_READY_FOR_DISTINCT_CONTROL_REVIEW",repository:old.repository,checkpoint_root:root,workflow_path:".github/workflows/research-494839-finite196-native5-once.yml",activation_path:root+"/ACTIVATE.json",baseline:{qualified106:load("native4_qualified106_pin"),actual98:load("native3_actual98_pin"),adoption:load("native3_adoption_pin"),current1004:load("native3_current1004_pin"),native4_adoption:load("native4_adoption_pin"),current1006:load("native4_current1006_pin"),binary_full_readback:prior.binary_full_readback,checkpoint:load("cp656_publish_result").commit},current_consumption:{authority:load("native4_current1006_pin"),count:1006,excluded_source_ids:load("native4_current1006").excluded_source_ids},runtime:old.runtime,limits:old.limits,build_order:targets,public_type_audits_by_module:Object.fromEntries(targets.map(x=>[x.module,x.public_type_audit])),counts,source_checkpoints:[{commit:load("cp656_publish_result").commit,readback:load("cp656_stage_verification_pin")}],preservation:old.preservation,qualification:"Fresh source and full-type compilation only. Literal98 adopted providers plus eight exact historical suppliers retain original qualification. No prior provider or type proof execution. Original definitions/checker unchanged. Actual196 and unrestricted no-DFA remain open."};
}

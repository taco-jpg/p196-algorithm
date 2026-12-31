function buildGuard13Targets(specs,H){
const id=p=>({git_blob:p.git_blob,bytes:p.bytes,sha256:p.sha256}),resolve=(o,p)=>p.reduce((v,k)=>v[k],o),targets=[],types=[],bundle=[],rawDrivers=[];
for(let i=0;i<specs.length;i++){
 const x=specs[i],u=x.subject,source=x.source,p=x.driver,driver=p.source_text,peer=x.peer;
 if(!H.equal(H.textPin(source),id(u.source))||!H.equal(H.textPin(driver),id(p.source)))throw Error("bytes "+u.module);
 const audits=p.ordered_audits||p.audits,decls=x.publicDeclarations,starts=[...driver.matchAll(/^example\b/gm)].map(m=>m.index);
 const examples=starts.map((s,k)=>{let e=k+1<starts.length?starts[k+1]:driver.length;const q=/^(?:#print|end\b)/m.exec(driver.slice(s,e));if(q)e=s+q.index;return driver.slice(s,e).trimEnd()+"\n";});
 if(examples.length!==decls.length||examples.length!==(p.public_type_count??p.public_types))throw Error("types "+u.module);
 if(!H.equal(resolve(x.api,x.apiSourcePath),u.source)||!H.equal(resolve(peer,x.peerSourcePath),u.source)||!H.equal(resolve(peer,x.peerDriverPath),p.source))throw Error("authority "+u.module);
 const module=p.module||u.module+".PublicTypeAudit",desc={module,relative_source:module.replace(/\./g,"/")+".lean",source:p.source,audits,public_type_count:decls.length},imports=[...source.matchAll(/^import ([A-Za-z0-9_.]+)/gm)].map(m=>m[1]);
 const t={index:i,new_subject_index:i,module:u.module,relative_source:u.module.replace(/\./g,"/")+".lean",source:u.source,role:"new_guard_source",partition:"new_original_target_source",status:"FRESH_NEW_SOURCE_UNCOMPILED",imports,options:source.split("\n").filter(s=>s.startsWith("set_option ")),literal_ordered_audits:source.split("\n").filter(s=>s.startsWith("#print axioms ")),audits,public_type_audit:desc,public_type_count:desc.public_type_count,author_api:x.apiPin,independent_peer:x.peerPin,source_authority_binding:{api_source_path:x.apiSourcePath,peer_source_path:x.peerSourcePath,peer_status:peer.status},driver_authority:{independent_peer:x.peerPin,peer_driver_path:x.peerDriverPath,peer_status:peer.status},evidence_kind:"LEAN_THEOREM_AND_DEFINITION_SOURCE"};
 if(/^\s*#eval\b/m.test(source)||/\b(?:sorry|admit|native_decide|unsafe)\b|^\s*axiom\b/m.test(source))throw Error("source command "+u.module);
 if(!H.equal([...driver.matchAll(/^#print axioms (.+)$/gm)].map(m=>m[1]),audits)||t.literal_ordered_audits.length!==audits.length)throw Error("audits "+u.module);
 targets.push(t);bundle.push({module:t.module,source:t.source,role:t.role,full_source:source});rawDrivers.push({descriptor:desc,whole_source:driver});
 types.push({module:t.module,source:t.source,rows:decls.map((d,k)=>({module:t.module,name:d.qualified_name||d.name,kind:d.kind,full_type:d.full_type||d.full_header||d.header,source_start_utf16:d.source_start_utf16??d.start??d.start_utf16,expected_type:null,example:examples[k],author_declaration:d}))});
}
return{targets,types,bundle,rawDrivers};}
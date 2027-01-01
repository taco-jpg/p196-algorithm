function buildGuard27Intake(input,H){
 const clone=x=>JSON.parse(JSON.stringify(x));const old=input.manifest;
 const targets=clone(old.build_order.slice(1)),rows=clone(input.bundle.rows.slice(1));
 targets.forEach((t,i)=>{t.index=t.new_subject_index=i;rows[i].index=i;});
 const pa=input.profile_api,pp=input.profile_peer;
 Object.assign(targets[0],{source:pa.subject.source,author_api:input.profile_api_pin,independent_peer:input.profile_peer_pin,
 source_authority_binding:{api_source_path:["subject","source"],peer_source_path:["subject","source"],peer_status:pp.status},
 type_authority:{declarations_path:["own_declarations"],public_predicate:"NOT_PRIVATE"}});
 rows[0].source=pa.subject.source;rows[0].full_source=pa.whole_source_utf8;
 const types=input.types.rows.filter(x=>x.source_index>0).map(x=>({...clone(x),source_index:x.source_index-1}));
 for(const x of types.filter(x=>x.source_index===0)){const n=pa.own_declarations.findIndex(d=>d.name===x.source_declaration_name),d=pa.own_declarations[n];Object.assign(x,{source:pa.subject.source,api:input.profile_api_pin,source_declaration_path:["own_declarations",n],source_declaration_text_key:"full_declaration",complete_source_declaration:d.full_declaration,complete_source_header:d.full_header,source_header_identity:H.textPin(d.full_header),source_header_start_utf16:d.start_utf16,source_header_end_utf16:d.start_utf16+d.full_header.length});}
 for(const key of ["lineage","mass"]){
 const a=input[key+"_api"],p=input[key+"_peer"],ap=input[key+"_api_pin"],pr=input[key+"_peer_pin"],i=targets.length;
 const source=a.whole_source_utf8,driverField=key==="lineage"?"full_text":"full_source",driverText=a.complete_public_type_driver[driverField];
 if(!H.equal(H.textPin(source),a.subject.source)||!H.equal(H.textPin(driverText),a.subject.driver))throw Error(key+" byte identity");
 const literal=s=>[...s.matchAll(/^#print axioms (\S+)$/gm)].map(m=>m[1]);
 const mod=a.subject.module,ns=a.subject.namespace,driver={module:mod+"ImportedPublicTypes",relative_source:(mod+"ImportedPublicTypes").replaceAll(".","/")+".lean",source:a.subject.driver,public_type_count:a.public_types.length,audits:a.ordered_audits,literal_ordered_audits:literal(driverText)};
 const target={index:i,new_subject_index:i,module:mod,relative_source:mod.replaceAll(".","/")+".lean",source:a.subject.source,role:"new_guard_source",partition:"new_original_proof",status:"FRESH_NEW_SOURCE_UNCOMPILED",imports:[...source.matchAll(/^import (.+)$/gm)].map(m=>m[1]),options:source.split("\n").filter(l=>l.startsWith("set_option ")),audit_namespace:ns,literal_ordered_audits:literal(source),audits:a.ordered_audits,public_type_audit:driver,public_type_count:a.public_types.length,author_api:ap,independent_peer:pr,source_authority_binding:{api_source_path:["subject","source"],peer_source_path:["subject","source"],peer_status:p.status},driver_authority:{api:ap,independent_peer:pr,peer_driver_path:["subject","driver"],peer_status:p.status,api_driver_path:["subject","driver"],api_driver_text_path:["complete_public_type_driver",driverField]},type_authority:{declarations_path:["own_declarations"],public_predicate:"VISIBILITY_PUBLIC"},evidence_kind:"LEAN_THEOREM_AND_DEFINITION_SOURCE"};
 targets.push(target);rows.push({index:i,module:mod,source:a.subject.source,role:target.role,full_source:source,driver,full_driver:driverText});
 a.public_types.forEach((t,j)=>{
 const q=t.qualified_name||t.name;const n=a.own_declarations.findIndex(d=>d.qualified_name===q),d=a.own_declarations[n];if(n<0||d.visibility!=="public")throw Error("Own declaration "+q);
 const example=t.full_example||t.imported_example;const at=driverText.indexOf(example);if(at<0||driverText.indexOf(example,at+1)>=0)throw Error("Unique full example "+q);
 const hs=source.indexOf(d.full_declaration);if(hs<0||source.indexOf(d.full_declaration,hs+1)>=0)throw Error("Unique full declaration "+q);
 types.push({source_index:i,type_index:j,module:mod,namespace:ns,qualified_name:q,source:a.subject.source,driver:a.subject.driver,api:ap,type_api:ap,source_declaration_path:["own_declarations",n],source_declaration_text_key:"full_declaration",source_declaration_name_key:"name",source_declaration_name:d.name,type_contract_path:["public_types",j],type_header_key:"full_header",kind:d.kind,complete_source_declaration:d.full_declaration,complete_source_header:d.full_header,complete_source_type:t.full_type,source_header_identity:H.textPin(d.full_header),source_header_start_utf16:hs,source_header_end_utf16:hs+d.full_header.length,complete_imported_example:example,imported_example_identity:H.textPin(example),driver_example_start_utf16:at,driver_example_end_utf16:at+example.length});
 });}
 const source_bytes=targets.reduce((n,t)=>n+t.source.bytes,0),driver_bytes=targets.reduce((n,t)=>n+t.public_type_audit.source.bytes,0),audits=targets.reduce((n,t)=>n+t.audits.length,0);
 if(targets.length!==7||source_bytes!==108207||driver_bytes!==39235||types.length!==91||audits!==44)throw Error("Exact seven-source totals");
 const modules=targets.map(t=>({source_index:t.index,module:t.module,namespace:t.audit_namespace,source:t.source,driver:t.public_type_audit.source,api:t.author_api,type_api:t.driver_authority.api,public_type_count:t.public_type_count,source_literal_audits:t.literal_ordered_audits,driver_literal_audits:t.public_type_audit.literal_ordered_audits,ordered_qualified_audits:t.audits}));
 return{targets,bundle:{schema:"P196_ORIGINAL_GUARD27_COMPLETE_SOURCE_BUNDLE_V1",status:"SEVEN_CURRENT_UNCOMPILED_SOURCES",rows,source_bytes,driver_bytes},types:{schema:"P196_ORIGINAL_GUARD27_91_COMPLETE_PUBLIC_TYPES_V1",status:"SEVEN_FRESH_IDENTITIES_91_COMPLETE_TYPES",modules,rows:types,counts:{sources:7,source_bytes,driver_bytes,public_types:91,ordered_audits:44}}};
}

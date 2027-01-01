function buildGuard22Types(load,H){
const keys=["bounded","catalogue","periodic","conditioned","common_window"],targets=[],rows=[],modules=[],bundle=[];
const pin3=p=>({git_blob:p.git_blob,bytes:p.bytes,sha256:p.sha256}),at=(o,p)=>p.reduce((a,k)=>a?.[k],o);
function pathFor(o,p,choices){for(const q of choices){const x=at(o,q);if(x&&H.equal(pin3(x),pin3(p)))return q;}throw Error("No primary pin locator "+p.git_blob);}
for(const [i,k]of keys.entries()){
 const api=load("guard22_"+k+"_api_data"),apiPin=load("guard22_"+k+"_api_pin"),peer=load("guard22_"+k+"_peer_review_data"),peerPin=load("guard22_"+k+"_peer_review_pin"),source=pin3(api.subject.source),text=api.subject.source_text??api.subject.full_source,module=api.subject.module;
 const dp=pathFor(api,api.driver?.source??api.subject.driver??api.complete_public_type_driver?.source,[["driver","source"],["subject","driver"],["complete_public_type_driver","source"]]),driverPin=pin3(at(api,dp));
 let dt=null,driverText;
 for(const p of [["driver","source_text"],["complete_public_type_driver","source_text"],["complete_public_type_driver","full_source"],["complete_public_type_driver"]]){const x=at(api,p);if(typeof x==="string"){dt=p;driverText=x;break;}}
 if(!driverText||!H.equal(H.textPin(text),source)||!H.equal(H.textPin(driverText),driverPin))throw Error("Whole text "+k);
 const namespace=api.subject.namespace??module,declKey=Array.isArray(api.own_declarations)?"own_declarations":"declarations",decls=api[declKey].map((x,j)=>({x,j})).filter(({x})=>x.visibility==="public");
 const printed=t=>[...t.matchAll(/^#print axioms (.+)$/gm)].map(x=>x[1].trim()),literals=printed(text),dliterals=printed(driverText),audits=api.ordered_audits.map(x=>typeof x==="string"?x:x.qualified_name);
 const marks=[...driverText.matchAll(/^(?:example\b|#print axioms |end(?:\s|$))/gm)],examples=marks.filter(x=>x[0].startsWith("example")).map(x=>{const j=marks.indexOf(x);return{start:x.index,text:driverText.slice(x.index,marks[j+1]?.index??driverText.length)};});
 if(examples.length!==decls.length||decls.length!==api.public_types.length)throw Error("Type count "+k);
 const qualify=x=>x.includes(".")?x:namespace+"."+x;
 if(!H.equal(literals.map(qualify),audits)||!H.equal(dliterals.map(qualify),audits))throw Error("Audit qualification "+k);
 const driver={module:module+"TypeAudit",relative_source:(module+"TypeAudit").replaceAll(".","/")+".lean",source:driverPin,public_type_count:decls.length,audits,literal_ordered_audits:dliterals};
 const sp=pathFor(peer,source,[["subject","source"],["subject"],["source"]]),pdp=pathFor(peer,driverPin,[["subject","driver"],["driver"],["driver","source"]]);
 const target={index:i,new_subject_index:i,module,relative_source:module.replaceAll(".","/")+".lean",source,role:"new_guard_source",partition:"new_original_proof",status:i<2?"FRESH_MEASURED_REPAIR_UNCOMPILED":"FRESH_NEW_SOURCE_UNCOMPILED",imports:[...text.matchAll(/^import\s+(\S+)\s*$/gm)].map(x=>x[1]),options:text.split("\n").filter(x=>x.startsWith("set_option ")),audit_namespace:namespace,literal_ordered_audits:literals,audits,public_type_audit:driver,public_type_count:decls.length,author_api:apiPin,independent_peer:peerPin,source_authority_binding:{api_source_path:["subject","source"],peer_source_path:sp,peer_status:peer.status},driver_authority:{independent_peer:peerPin,peer_driver_path:pdp,peer_status:peer.status,api_driver_path:dp,api_driver_text_path:dt},type_authority:{declarations_path:[declKey]},evidence_kind:"LEAN_THEOREM_AND_DEFINITION_SOURCE"};
 if(/\b(?:sorry|admit|native_decide|unsafe)\b|^\s*(?:axiom|#eval)\b/m.test(text)||/\b(?:sorry|admit|native_decide|unsafe)\b|^\s*(?:axiom|#eval)\b/m.test(driverText))throw Error("Bypass token "+k);
 targets.push(target);bundle.push({index:i,module,source,role:target.role,full_source:text,driver,full_driver:driverText});
 modules.push({source_index:i,module,namespace,source,driver:driverPin,api:apiPin,public_type_count:decls.length,source_literal_audits:literals,driver_literal_audits:dliterals,ordered_qualified_audits:audits,driver_unchanged:true});
 for(const [j,decl]of decls.entries()){
  const q=api.public_types[j],v=decl.x,name=q.qualified_name??q.declaration;
  if(name!==v.qualified_name||q.full_header!==v.full_header||q.full_type!==v.full_type)throw Error("Full public source type "+k+" "+j);
  const example=q.imported_example??q.example??examples[j].text;
  const start=driverText.indexOf(example),cut=example.lastIndexOf(":=");
  if(start<0||!example.includes(name)||cut<0||!text.includes(v.full_header))throw Error("Complete example "+k+" "+j);
  rows.push({source_index:i,type_index:j,module,namespace,qualified_name:name,source,driver:driverPin,api:apiPin,api_declaration_locator:declKey+"["+decl.j+"]",api_public_type_locator:"public_types["+j+"]",kind:v.kind,complete_source_header:v.full_header,complete_source_type:v.full_type,source_header_identity:v.header_identity,source_start_utf16:v.source_start_utf16,source_end_utf16:v.source_end_utf16,complete_imported_example:example,imported_example_header:example.slice(0,cut).trimEnd(),imported_example_identity:H.textPin(example),driver_example_start_utf16:start,driver_example_end_utf16:start+example.length});
 }
}
const counts={sources:5,source_bytes:bundle.reduce((s,x)=>s+x.source.bytes,0),driver_bytes:bundle.reduce((s,x)=>s+x.driver.source.bytes,0),public_types:rows.length,ordered_audits:targets.reduce((s,x)=>s+x.audits.length,0)};
if(!H.equal(counts,{sources:5,source_bytes:56700,driver_bytes:22323,public_types:36,ordered_audits:22}))throw Error("Five totals "+JSON.stringify(counts));
return{targets,types:{schema:"P196_GUARD22_EXACT_36_IMPORTED_PUBLIC_TYPE_BINDINGS_V1",status:"SOURCE_AND_DRIVER_LITERAL_BINDINGS_NO_EXECUTION",modules,rows,counts,schema_conventions:"Full exact public headers/types and complete unchanged driver examples; UTF-16 spans remain those of the exact current author sources.",pending_source_qualification:"All five subjects remain uncompiled until actual current source and type PASS.",source_or_driver_execution:0,control_mutation:0},bundle:{schema:"P196_ORIGINAL_GUARD22_COMPLETE_SOURCE_BUNDLE_V1",status:"EXACT_FIVE_CURRENT_SOURCES_AND_DRIVERS_UNCOMPILED",rows:bundle,source_bytes:counts.source_bytes,driver_bytes:counts.driver_bytes}};
}

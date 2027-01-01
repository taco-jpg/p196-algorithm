export default function checkCurrentRepairAPI(X,H){
const checks=[];const eq=(a,b)=>H.canonical(a)===H.canonical(b),pin=(a,b)=>!!a&&!!b&&["git_blob","bytes","sha256"].every(k=>a[k]===b[k]);
const ck=(name,pass,detail)=>checks.push({name,pass:!!pass,...(!pass&&detail!==undefined?{detail}:{})});
const A=X.current,O=X.prior,E=X.expected,p=X.label;
ck(p+" full current source/API owner",pin(A.subject.source,X.source.pin)&&A.whole_source_utf8===X.source.raw);
ck(p+" unchanged driver/API owner",pin(A.subject.driver,X.driver.pin)&&A.complete_public_type_driver.whole_utf8===X.driver.raw&&X.driver.raw===O.complete_public_type_driver.whole_utf8);
ck(p+" declaration/type/audit cardinalities",A.own_declarations.length===E.expected_declarations.length&&A.public_types.length===E.expected_public_types.length&&eq(A.ordered_audits,E.ordered_audits));
for(const e of E.expected_declarations){
 const d=A.own_declarations.find(z=>z.qualified_name===e.qualified_name),o=O.own_declarations.find(z=>z.qualified_name===e.qualified_name);
 ck(p+" current declaration exists "+e.name,!!d);if(!d)continue;
 ck(p+" current declaration source owner "+e.name,pin(d.source,E.source));
 ck(p+" full current declaration extent "+e.name,d.source_start_utf16===e.source_start_utf16&&d.source_end_utf16===e.source_end_utf16&&d.full_declaration===X.source.raw.slice(e.source_start_utf16,e.source_end_utf16));
 ck(p+" exact declaration/header identities "+e.name,pin(d.declaration_identity,e.declaration_identity)&&pin(d.header_identity,e.header_identity));
 ck(p+" unchanged complete header/type "+e.name,d.full_header===o.full_header&&d.full_type===o.full_type);
 ck(p+" exact body-change classification "+e.name,(d.full_declaration!==o.full_declaration)===e.body_changed);
}
for(const e of E.expected_public_types){
 const t=A.public_types.find(z=>z.qualified_name===e.qualified_name),o=O.public_types.find(z=>z.qualified_name===e.qualified_name);
 ck(p+" current public type exists "+e.name,!!t);if(!t)continue;
 ck(p+" current public source/driver owners "+e.name,pin(t.source,E.source)&&pin(t.driver,E.driver));
 ck(p+" current public declaration extent "+e.name,t.source_start_utf16===e.source_start_utf16&&t.source_end_utf16===e.source_end_utf16);
 ck(p+" current public header extent "+e.name,t.source_header_start_utf16===e.source_header_start_utf16&&t.source_header_end_utf16===e.source_header_end_utf16&&X.source.raw.slice(t.source_header_start_utf16,t.source_header_end_utf16)===t.full_header);
 ck(p+" unchanged full public type "+e.name,t.full_type===o.full_type&&t.full_header===o.full_header&&pin(H.textPin(t.full_type),e.full_type_identity));
 ck(p+" unchanged complete imported example "+e.name,t.full_imported_example===o.full_imported_example&&pin(H.textPin(t.full_imported_example),e.example_identity));
 ck(p+" exact current driver extent "+e.name,t.driver_start_utf16===e.driver_start_utf16&&t.driver_end_utf16===e.driver_end_utf16&&X.driver.raw.slice(t.driver_start_utf16,t.driver_end_utf16)===t.full_imported_example);
}
ck(p+" exact public order",eq(A.public_type_order,O.public_type_order));
ck(p+" exact complete imported examples",eq(A.complete_public_type_driver.examples,O.complete_public_type_driver.examples));
return {schema:"P196_ORIGINAL32_MEASURED_REPAIR_CURRENT_API_STATIC_BINDINGS_V1",comparisons:checks.length,findings:checks.filter(c=>!c.pass),checks};
}

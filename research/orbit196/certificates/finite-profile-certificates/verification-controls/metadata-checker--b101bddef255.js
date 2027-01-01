function reviewFinite196Metadata(I,H) {
const rows=[]; const check=(label,pass)=>rows.push({label,pass:!!pass});const eq=(a,b)=>H.equal(a,b);
const {api,index,source,driver,decldoc,typedoc,contracts,std,closure,addition,actual,expectedClosure,authorPaths,readbacks,parents}=I;
check("source full bytes and embedded text",eq(H.textPin(source),api.subject.source)&&api.whole_source_utf8===source);
check("driver full bytes",eq(H.textPin(driver),api.subject.driver));
check("one exact API declaration",api.own_declarations.length===1&&eq(api.own_declarations,decldoc.declarations));
check("one exact API full type",api.public_types.length===1&&eq(api.public_types,typedoc.public_types));
const dec=api.own_declarations[0],t=api.public_types[0];
check("whole declaration extent",source.slice(dec.start_utf16,dec.end_utf16)===dec.complete_declaration&&eq(H.textPin(dec.complete_declaration),dec.declaration_identity));
check("whole public header",source.slice(dec.start_utf16,dec.start_utf16+dec.complete_header.length)===dec.complete_header&&eq(H.textPin(dec.complete_header),dec.header_identity));
check("literal public declaration",dec.visibility==="public"&&dec.private===false&&dec.kind==="theorem");
check("type source header and pin",t.complete_header===dec.complete_header&&eq(t.source,api.subject.source)&&t.qualified_name===dec.qualified_name);
check("complete type is whole source binders",dec.complete_header.slice(dec.complete_header.indexOf("\n")+1).trimStart()===t.complete_type);
check("full imported example and pin",driver.slice(t.driver_start_utf16,t.driver_end_utf16)===t.full_imported_example&&t.full_example===t.full_imported_example&&eq(H.textPin(t.full_imported_example),t.example_identity)&&eq(t.driver,api.subject.driver));
check("full driver document literal",typedoc.full_driver_utf8===driver);
const da=[...driver.matchAll(/^#print axioms (.+)$/gm)].map(x=>x[1]);
const sa=[...source.matchAll(/^#print axioms (.+)$/gm)].map(x=>api.subject.namespace+"."+x[1]);
check("one ordered audit both sources",eq(sa,da)&&eq(sa,api.ordered_audits)&&eq(sa,typedoc.ordered_audits)&&sa.length===1);
check("index source driver and API",eq(index.subject.source,api.subject.source)&&eq(index.subject.driver,api.subject.driver)&&eq(index.API,I.apiPin));
check("37 exact API defining contracts",contracts.contracts.length===37&&eq(api.direct_defining_contracts.contracts,contracts.contracts));
check("15 whole project suppliers",contracts.whole_suppliers.length===15&&api.whole_supplier_sources.length===15&&api.whole_supplier_sources.every((r,i)=>{const c=contracts.whole_suppliers[i];return r.module===c.module&&eq(r.source,c.source)&&eq(r.qualification,c.qualification)&&eq(r.complete_source_locator.document,api.direct_defining_contracts.reference)&&r.complete_source_locator.path.reduce((a,k)=>a?.[k],contracts)===c.complete_source_utf8;}));
const src=new Map(contracts.whole_suppliers.map(r=>[r.module,r]));
for(const r of contracts.whole_suppliers)check("whole supplier "+r.module,eq(H.textPin(r.complete_source_utf8),r.source));
for(const c of contracts.contracts){
 const r=src.get(c.module),text=r?.complete_source_utf8;
 check("contract extent "+c.qualified_name,!!r&&eq(r.source,c.source)&&text.slice(c.source_start_utf16,c.source_end_utf16)===c.full_declaration&&eq(H.textPin(c.full_declaration),c.declaration_identity));
 check("contract header "+c.qualified_name,c.full_declaration.startsWith(c.full_header)&&eq(H.textPin(c.full_header),c.header_identity));
 const q=c.current_qualification;
 if(q.document){const p=q.path.reduce((a,k)=>a?.[k],actual);check("qualified source "+c.qualified_name,!!p&&p.module===c.module&&eq(p.source,c.source));}
 else {const p=parents[c.module];check("pending supplier "+c.qualified_name,!!p&&eq(p.subject.source,c.source)&&eq(q.API,I.parentPins[c.module])&&q.status==="SOURCE_ONLY_UNCOMPILED_PARENT_NO_NATIVE_CREDIT");}
}
check("six exact standard contracts",std.contracts.length===6&&eq(std.contracts,api.standard_library_reuse.contracts));
const standard=new Map(std.whole_sources.map(r=>[r.source.git_blob,r]));
for(const r of std.whole_sources)check("official source "+r.source.git_blob,eq(H.textPin(r.complete_source_utf8),r.source)&&r.url.includes("/lean4/v4.19.0/src/"));
for(const c of std.contracts){const r=standard.get(c.source.git_blob);check("official contract "+c.qualified_name,!!r&&r.complete_source_utf8.slice(c.source_start_utf16,c.source_end_utf16)===c.full_declaration&&c.full_declaration.startsWith(c.full_header));}
for(const f of addition.files){
 const target=f.path.includes("ImportedPublicTypes")?driver:source;let out=f.before;
 const u=f.forward;check("forward before "+f.path,out.slice(u.start_utf16,u.start_utf16+u.removed.length)===u.removed);out=out.slice(0,u.start_utf16)+u.inserted+out.slice(u.start_utf16+u.removed.length);
 check("whole addition "+f.path,out===f.after&&out===target&&eq(H.textPin(out),f.after_pin));
 const v=f.reverse;check("reverse before "+f.path,out.slice(v.start_utf16,v.start_utf16+v.removed.length)===v.removed);out=out.slice(0,v.start_utf16)+v.inserted+out.slice(v.start_utf16+v.removed.length);
 check("whole inverse "+f.path,out===f.before&&out===""&&eq(H.textPin(out),f.before_pin));
}
check("two additions no existing source mutation",addition.files.length===2&&addition.source_change_to_existing_files===false);
const cm=new Map(closure.modules.map(r=>[r.module,r])),em=new Map(expectedClosure.rows.map(r=>[r.module,r]));
check("75 modules independently reconstructed",cm.size===75&&cm.size===em.size&&closure.counts.qualified_parents===71&&closure.counts.pending_parent_sources===3);
check("unique topological module set",closure.topological_order.length===75&&new Set(closure.topological_order).size===75&&closure.topological_order.every(m=>cm.has(m)));
const seen=new Set(closure.standard_imports);
for(const m of closure.topological_order){
 const r=cm.get(m),e=em.get(m);
 check("independent graph "+m,!!e&&eq(r.source,e.source)&&eq(r.imports,e.imports)&&r.imports.every(x=>seen.has(x)));
 if(e?.object)check("qualified object and scope "+m,eq(r.object,e.object)&&eq(r.original_scope_record,actual.providers.find(p=>p.module===m))&&r.status==="QUALIFIED_ORIGINAL_PROVIDER_EXACT_SCOPE_REUSED");
 else check("pending source no object "+m,!r.object&&r.native_claim===false);
 seen.add(m);
}
const edges=closure.modules.flatMap(r=>r.imports.filter(m=>cm.has(m)).map(m=>({from:r.module,to:m})));
check("exact108 edges",edges.length===108&&eq(edges,closure.edges));
check("current77 authority and980",eq(api.current_authority.actual77,I.actualPin)&&api.current_authority.object_count===77&&api.current_authority.object_bytes===47937200&&api.current_authority.consumed_source_count===980);
check("unentered source",!I.context.excluded_source_ids.includes(api.subject.source.git_blob));
for(const p of api.current_parent_bindings){const j=parents[p.module];check("exact pending parent "+p.module,!!j&&eq(p.source,j.subject.source)&&eq(p.driver,j.subject.driver)&&eq(p.API,I.parentPins[p.module]));}
for(const [m,p] of Object.entries(I.parentPeers))check("closed parent peer "+m,eq(p.subject.source,parents[m].subject.source)&&eq(p.subject.driver,parents[m].subject.driver)&&eq(p.subject.API,I.parentPins[m])&&p.status==="COMPLETE_SOURCE_AND_IMPORTED_TYPE_PEER_CLOSED_NATIVE_PENDING");
check("21 unique author paths",authorPaths.length===21&&new Set(authorPaths.map(r=>r.path)).size===21);
for(const r of authorPaths)check("readback "+r.path,!!readbacks[r.pin.git_blob]&&eq(H.textPin(readbacks[r.pin.git_blob].raw),r.pin));
return {schema:"P196_FINITE196_CERTIFICATE_DISTINCT_METADATA_CHECKS_V1",status:rows.every(r=>r.pass)?"PASS":"FAIL",comparisons:rows.length,findings:rows.filter(r=>!r.pass),checks:rows,execution:{static_text_checks:1,lean:0,source:0,provider:0,type:0,original_endpoints:0,refs:0}};
}
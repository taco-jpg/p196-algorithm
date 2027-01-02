function checkPrefixCurrentPeer(I,A,T,V,C,S,D,H,P195){
const checks=[];const ck=(name,ok)=>checks.push({name,ok:ok===true});const eq=(name,a,b)=>ck(name,H.equal(a,b));
const norm=s=>s.replace(/\s+/g," ").trim();
eq("source.exact",H.textPin(S),A.subject.source);eq("driver.exact",H.textPin(D),A.subject.driver);
eq("API.source.literal",A.subject.full_source_utf8,S);eq("API.driver.literal",A.subject.full_driver_utf8,D);
eq("core.source",C.subject.source,A.subject.source);eq("core.driver",C.subject.driver,A.subject.driver);
eq("core.findings",C.findings,[]);eq("core.comparisons",C.comparisons,98);
eq("API.declarations",A.own_declarations,I.docs.DECLARATIONS.declarations);
eq("API.types",A.public_types,T.types);eq("API.driver_types",A.complete_public_type_driver.types,T.types);
eq("API.full_driver",A.complete_public_type_driver.full_driver_utf8,D);eq("TYPES.full_driver",T.full_driver_utf8,D);
eq("API.full_type_packet",A.full_type_packet,H.textPin(JSON.stringify(T,null,2)+"\n"));
eq("TYPES.source",T.subject.source,A.subject.source);eq("TYPES.driver",T.subject.driver,A.subject.driver);
const sa=[...S.matchAll(/^#print axioms ([A-Za-z0-9_.]+)$/gm)].map(x=>x[1]);
const da=[...D.matchAll(/^#print axioms ([A-Za-z0-9_.]+)$/gm)].map(x=>x[1]);
eq("audits.source_driver",sa,da);eq("audits.API",sa,A.ordered_axiom_audits);eq("audits.TYPES",sa,T.ordered_axiom_audits);
eq("audits.complete_driver",sa,A.complete_public_type_driver.audits);eq("audit_commands",sa.map(x=>"#print axioms "+x),A.source_axiom_commands);
const oldTypes=JSON.parse(V.pairs.find(x=>x.component==="TYPES").full_before_utf8);
const dropped=new Set(["source","source_start_utf16","source_end_utf16","source_start_byte","source_end_byte"]);
const projection=t=>Object.fromEntries(Object.entries(t).filter(([k])=>!dropped.has(k)));
for(let j=0;j<T.types.length;j++){const t=T.types[j],d=I.docs.DECLARATIONS.declarations.find(x=>x.name===t.name);
eq("type."+j+".source",t.source,A.subject.source);
eq("type."+j+".source_header",S.slice(t.source_start_utf16,t.source_end_utf16),t.complete_source_type);
eq("type."+j+".canonical_header",t.complete_source_type,d.full_header);
eq("type."+j+".start_byte",H.utf8(S.slice(0,t.source_start_utf16)).length,t.source_start_byte);
eq("type."+j+".end_byte",H.utf8(S.slice(0,t.source_end_utf16)).length,t.source_end_byte);
eq("type."+j+".driver_slice",D.slice(t.driver_start_utf16,t.driver_end_utf16),t.complete_imported_example);
eq("type."+j+".type_identity",H.textPin(t.complete_imported_type),t.type_identity);
eq("type."+j+".example_identity",H.textPin(t.complete_imported_example),t.example_identity);
eq("type."+j+".literal_projection",projection(t),projection(oldTypes.types[j]));
eq("type."+j+".audit",t.axiom_audit,sa[j]);}
for(let j=0;j<A.direct_defining_contracts.length;j++){
const a=A.direct_defining_contracts[j],b=I.docs.CONTRACTS.contracts[j];
const strip=o=>Object.fromEntries(Object.entries(o).filter(([k])=>k!=="current_qualification"));
eq("contract."+j+".literal",strip(a),strip(b));const q=a.current_qualification,p=P195.providers[q.provider_index];
eq("contract."+j+".historical_module",q.module,p.module);eq("contract."+j+".historical_source",q.source,p.source);eq("contract."+j+".historical_object",q.object,p.object);
eq("contract."+j+".historical_path",q.path,"providers["+q.provider_index+"]");
eq("contract."+j+".historical_authority",q.authority,H.textPin(JSON.stringify(P195,null,2)+"\n"));
eq("contract."+j+".current_source",q.source,b.current_qualification.source);eq("contract."+j+".current_object",q.object,b.current_qualification.object);
}
eq("API.project_document",A.used_defining_contracts.document,I.document_pins.CONTRACTS);
eq("API.SDK_document",A.standard_library_contracts.document,I.document_pins.SDK);
eq("API.declarations_document",A.complete_declarations.document,I.document_pins.DECLARATIONS);
eq("API.closure",A.dependency_closure,I.document_pins.CLOSURE);
eq("API.qualification",A.current_qualification,I.document_pins.QUALIFICATION);
eq("API.reuse",A.literal_reuse,I.document_pins.REUSE);eq("API.addition",A.whole_addition,I.document_pins.ADDITION);
eq("API.work",A.WORK,I.document_pins.WORK);eq("API.pending_parents",A.parents,[]);
const providers=JSON.parse(I.authority_records.providers.full_utf8);
eq("authority.full_identity",H.textPin(I.authority_records.providers.full_utf8),A.current_authority.providers);
for(const [k,r] of Object.entries(I.authority_records))eq("authority."+k+".identity",H.textPin(r.full_utf8),A.current_authority[k]);
const ns=I.docs.CLOSURE.nodes.filter(n=>n.module!==A.subject.module);eq("closure.import_count",ns.length,39);
for(const n of ns){const q=n.qualification,p=providers.providers[q.provider_index];const k="owner."+n.module;
eq(k+".path",q.path,"providers["+q.provider_index+"]");eq(k+".module",p.module,n.module);eq(k+".source",p.source,n.source);eq(k+".object",p.object,n.object);eq(k+".qualification_source",q.source,n.source);eq(k+".qualification_object",q.object,n.object);eq(k+".authority",q.authority,A.current_authority.providers);}
eq("closure.own",I.docs.CLOSURE.nodes.find(n=>n.module===A.subject.module).source,A.subject.source);
for(const p of V.pairs){eq("inverse."+p.component+".before",H.textPin(p.full_before_utf8),p.before);eq("inverse."+p.component+".after",H.textPin(p.full_after_utf8),p.after);}
eq("inverse.API.current",JSON.parse(V.pairs.find(x=>x.component==="API").full_after_utf8),A);
eq("inverse.TYPES.current",JSON.parse(V.pairs.find(x=>x.component==="TYPES").full_after_utf8),T);
eq("inverse.source_amendments",V.source_amendments,0);eq("inverse.driver_amendments",V.driver_amendments,0);
eq("copied_donor.status",A.current_external_donor.status,"SOURCE_ONLY_UNCOMPILED_NO_NATIVE_CREDIT");
ck("copied_donor.outside_import_cone",!ns.some(n=>n.module===A.current_external_donor.module));
return {schema:"P196_PREFIX_CURRENT_DISTINCT_JOIN_V1",subject:{module:A.subject.module,source:A.subject.source,driver:A.subject.driver,API:H.textPin(JSON.stringify(A,null,2)+"\n")},comparisons:checks.length,checks,findings:checks.filter(x=>!x.ok),source_compiler_invocations:0,imported_driver_invocations:0,native_invocations:0,original_endpoint_requests:0,ref_mutations:0};
}
function checkMeasured33Pair(X,H){
const checks=[],eq=(name,a,b)=>checks.push({name,pass:H.equal(a,b)}),ok=(name,b)=>checks.push({name,pass:!!b}),pin=x=>x&&({git_blob:x.git_blob,bytes:x.bytes,sha256:x.sha256});
const audit=s=>[...s.matchAll(/^#print axioms ([^\n]+)$/gm)].map(m=>m[1]),lookup=(o,path)=>path.reduce((v,k)=>v?.[k],o);
eq("Global preserved provider table54",X.qualified.providers.length,54);
let declarations=0,types=0,audits=0,contracts=0,changed=0;
for(const [name,z]of Object.entries(X.subjects)){
 const a=z.api,o=z.prior,v=z.inverse,s=z.source,d=z.driver;
 eq(name+" current source",H.textPin(s),pin(a.subject.source));eq(name+" current driver",H.textPin(d),pin(a.subject.driver));
 eq(name+" whole embedded source",a.whole_source_utf8,s);eq(name+" whole embedded driver",a.complete_public_type_driver.whole_utf8,d);
 eq(name+" unchanged complete driver",a.complete_public_type_driver,o.complete_public_type_driver);
 eq(name+" complete prior source",v.before_utf8,o.whole_source_utf8);eq(name+" complete successor source",v.after_utf8,s);
 eq(name+" exact old source pin",H.textPin(v.before_utf8),pin(v.historical_source));
 eq(name+" one measured region",v.regions.length,1);
 let f=v.before_utf8;for(const [j,r]of v.regions.entries()){eq(name+" forward exact span "+j,f.slice(r.start_utf16,r.end_utf16),r.before_utf8);f=f.slice(0,r.start_utf16)+r.after_utf8+f.slice(r.end_utf16);}
 eq(name+" whole forward inverse",f,s);
 for(const r of [...v.regions].reverse()){eq(name+" reverse exact span",f.slice(r.start_utf16,r.start_utf16+r.after_utf8.length),r.after_utf8);f=f.slice(0,r.start_utf16)+r.before_utf8+f.slice(r.start_utf16+r.after_utf8.length);}
 eq(name+" whole reverse inverse",f,v.before_utf8);
 eq(name+" public header mutations",v.public_headers_changed,false);eq(name+" driver mutations",v.driver_bytes_changed,false);
 eq(name+" supplied original diagnostic",H.textPin(z.stdout),pin(v.measured_original33.stdout));
 ok(name+" original measured failure retained",v.measured_original33.source_status==="REJECTED"&&v.measured_original33.imported_type_audit_status==="UNINVOKED"&&v.measured_original33.run_id===53088104682&&v.measured_original33.job_id===164393109065);
 ok(name+" explicit return before simplification",s.includes("rw [hReturn] at hOnce")&&!s.includes("simpa only [hReturn,iterate,Nat.add_zero] using hOnce"));
 eq(name+" declaration order",a.own_declarations.map(r=>r.qualified_name),o.own_declarations.map(r=>r.qualified_name));
 for(let j=0;j<a.own_declarations.length;j++){
 const r=a.own_declarations[j],old=o.own_declarations[j];declarations++;
 eq(name+" complete declaration slice "+j,s.slice(r.source_start_utf16,r.source_end_utf16),r.full_declaration);
 eq(name+" current declaration source "+j,pin(r.source),pin(a.subject.source));
 eq(name+" complete header slice "+j,s.slice(r.source_header_start_utf16,r.source_header_end_utf16),r.full_header);
 eq(name+" retained full header "+j,r.full_header,old.full_header);
 eq(name+" header identity "+j,H.textPin(r.full_header),r.header_identity);
 eq(name+" declaration identity "+j,H.textPin(r.full_declaration),r.declaration_identity);
 eq(name+" retained full type "+j,r.full_type,old.full_type);
 if(r.full_declaration!==old.full_declaration){changed++;ok(name+" changed body contains the measured region "+j,r.full_declaration.includes("rw [hReturn] at hOnce"));}
 }
 for(let j=0;j<a.public_types.length;j++){
 const r=a.public_types[j],old=o.public_types[j],decl=lookup(a,r.api_declaration_locator);types++;
 eq(name+" full imported example "+j,d.slice(r.driver_start_utf16,r.driver_end_utf16),r.full_imported_example);
 eq(name+" expected example identity "+j,H.textPin(r.full_imported_example),r.example_identity);
 eq(name+" inherited literal example "+j,r.full_imported_example,old.full_imported_example);
 eq(name+" inherited full public type "+j,r.full_type,old.full_type);
 eq(name+" full type source "+j,pin(r.source),pin(a.subject.source));eq(name+" full type driver "+j,pin(r.driver),pin(a.subject.driver));
 eq(name+" public header "+j,r.full_header,decl?.full_header);
 eq(name+" public declaration range "+j,[r.source_start_utf16,r.source_end_utf16],[decl?.source_start_utf16,decl?.source_end_utf16]);
 }
 eq(name+" source ordered audits",audit(s),a.ordered_audits.map(r=>r.source_label));
 eq(name+" driver ordered audits",audit(d),a.ordered_audits.map(r=>r.driver_label));
 eq(name+" audits retained",a.ordered_audits,o.ordered_audits);audits+=a.ordered_audits.length;
eq(name+" literal defining-contract count",a.direct_defining_contracts.contracts.length,o.direct_defining_contracts.contracts.length);
for(let j=0;j<a.direct_defining_contracts.contracts.length;j++){const r=a.direct_defining_contracts.contracts[j];contracts++;eq(name+" complete inherited contract "+j,r,o.direct_defining_contracts.contracts[j]);eq(name+" contract full header hash "+j,H.textPin(r.full_header),r.header_identity);eq(name+" contract declaration hash "+j,H.textPin(r.full_declaration),r.declaration_identity);}
eq(name+" whole inherited provider authority",a.current_authority,o.current_authority);
eq(name+" whole source order",a.complete_source_closure.topological_order,o.complete_source_closure.topological_order);
for(const [j,r]of a.complete_source_closure.modules.entries()){
const old=o.complete_source_closure.modules[j];
if(r.module===a.subject.module){eq(name+" own uncompiled current source",pin(r.source),pin(a.subject.source));ok(name+" own remains uncompiled",r.object===null&&r.status==="MEASURED_ORIGINAL33_REPAIR_SOURCE_ONLY_UNCOMPILED");continue;}
eq(name+" literal qualified closure row "+j,r,old);
const p=X.qualified.providers.find(x=>x.module===r.module);ok(name+" qualified provider exists "+j,!!p);
eq(name+" exact qualified source "+j,pin(r.source),pin(p?.source));eq(name+" exact qualified object "+j,pin(r.object),pin(p?.object));eq(name+" exact qualified imports "+j,r.imports,p?.imports);
}
ok(name+" no fresh native claim",a.independent_source_review.native_admission===false&&a.original33_measured_scope.new_admission===false);
eq(name+" original33 scope",a.original33_measured_scope.source_status,"REJECTED");
eq(name+" original33 type uninvoked",a.original33_measured_scope.imported_type_audit_status,"UNINVOKED");
eq(name+" exact previous qualified54 authority",pin(a.current_authority.qualified54),X.qualifiedPin);
}
eq("Whole pair declaration/header count",declarations,16);eq("Whole pair changed body count",changed,2);eq("Whole pair complete public types",types,8);eq("Whole pair ordered audits",audits,8);eq("Whole pair literal contracts",contracts,107);
return{schema:"P196_ORIGINAL33_MEASURED_PAIR_RUNTIME_PEER_CHECKS_V1",status:checks.every(c=>c.pass)?"PASS":"FINDINGS",comparisons:checks.length,findings:checks.filter(c=>!c.pass),checks,scope:{headers:declarations,changed_bodies:changed,public_types:types,ordered_audits:audits,literal_contracts:contracts},execution:{source_provider_type_or_native_invocations:0,original_endpoint_requests:0,ref_changes:0}};
}

function checkMixedSuccessors(input,read,identity){
 const checks=[],norm=v=>v&&typeof v==="object"?(Array.isArray(v)?v.map(norm):Object.fromEntries(Object.keys(v).sort().map(k=>[k,norm(v[k])]))):v,same=(a,b)=>JSON.stringify(norm(a))===JSON.stringify(norm(b)),pin=p=>p?({git_blob:p.git_blob,bytes:p.bytes,sha256:p.sha256}):null,doc=p=>JSON.parse(read(p.git_blob)),get=(o,p)=>p.reduce((v,k)=>v?.[k],o),ck=(id,ok,detail)=>checks.push({id,ok:!!ok,...(!ok?{detail}: {})}),verify=(p,id)=>ck(id,same(identity(read(p.git_blob)),pin(p))),imports=s=>[...s.matchAll(/^import\s+([^\n]+)$/gm)].flatMap(m=>m[1].trim().split(/\s+/)),audits=(s,ns)=>[...s.matchAll(/^#print axioms (\S+)\s*$/gm)].map(m=>m[1].startsWith(ns+".")?m[1]:ns+"."+m[1]),names=xs=>xs.map(x=>typeof x==="string"?x:x.qualified_name);
 const providers=doc(input.providers).providers,adoption=doc(input.adoption),context=doc(input.context),rootPeer=doc(input.contact_peer);
 ck("authority.providers58",providers.length===58);ck("authority.context960",context.count===960);ck("authority.actual34",adoption.provider_count_after_admission===58&&Array.isArray(adoption.findings)&&adoption.findings.length===0);
 for(const sub of input.subjects){
 const a=doc(sub.API),old=doc(a.historical_API),iv=doc(a.whole_source_inverse),s=read(a.subject.source.git_blob),before=iv.before_utf8,d=read(a.subject.driver.git_blob),id=sub.kind+".",region=iv.regions[0];
 for(const [k,p]of Object.entries({API:sub.API,source:a.subject.source,driver:a.subject.driver,inverse:a.whole_source_inverse,old_API:a.historical_API,old_source:iv.before}))verify(p,id+"identity."+k);
 ck(id+"one_region",iv.regions.length===1);ck(id+"exact_replacement",region.before==="  exact ⟨hiActual,by omega⟩"&&region.after==="  exact ⟨hiActual,Int.ofNat_le.mpr hLower⟩");
 ck(id+"before_pin",same(identity(before),pin(iv.before)));ck(id+"after_pin",same(identity(iv.after_utf8),pin(iv.after)));ck(id+"before_API",before===old.whole_source_utf8);ck(id+"after_API",s===iv.after_utf8&&s===a.whole_source_utf8);
 const at=region.start_utf16,delta=region.after.length-region.before.length;
 ck(id+"region_exact",before.slice(at,at+region.before.length)===region.before&&s.slice(at,at+region.after.length)===region.after);
 ck(id+"whole_forward",before.slice(0,at)+region.after+before.slice(at+region.before.length)===s);
 ck(id+"whole_reverse",s.slice(0,at)+region.before+s.slice(at+region.after.length)===before);
 ck(id+"driver_identity_retained",same(pin(a.subject.driver),pin(old.subject.driver))&&same(pin(iv.driver),pin(a.subject.driver)));
 ck(id+"driver_all_bytes",d===old.complete_public_type_driver.whole_utf8&&d===a.complete_public_type_driver.whole_utf8);
 ck(id+"all_declarations_count",a.own_declarations.length===sub.declarations);
 ck(id+"declarations_document",same(doc(a.declaration_document),a.own_declarations));
 ck(id+"types_document",same(doc(a.public_type_document),a.public_types));
 ck(id+"public_counts",a.public_types.length===2&&names(a.ordered_audits).length===2);
 ck(id+"proof_delta_exact_target",a.proof_delta.declaration===sub.changed_declaration&&a.proof_delta.regions===1&&a.proof_delta.native_failure_of_subject===false);
 for(const [j,x]of a.own_declarations.entries()){
 const xId=id+"decl."+j+".",start=x.source_start_utf16,end=x.source_end_utf16,bStart=start>at?start-delta:start,bEnd=end>at?end-delta:end,bSpan=before.slice(bStart,bEnd),changed=x.name===sub.changed_declaration;
 ck(xId+"source_owner",same(pin(x.source),pin(a.subject.source)));
 ck(xId+"source_span",s.slice(start,end)===x.full_declaration);
 ck(xId+"header_span",s.slice(x.source_header_start_utf16,x.source_header_end_utf16)===x.full_header);
 ck(xId+"header_hash",same(identity(x.full_header),pin(x.header_identity)));
 ck(xId+"declaration_hash",same(identity(x.full_declaration),pin(x.declaration_identity)));
 ck(xId+"unchanged_header",old.own_declarations.find(t=>t.name===x.name)?.full_header===x.full_header);
 ck(xId+"exact_body_preservation",changed?bSpan.replace(region.before,region.after)===x.full_declaration:bSpan===x.full_declaration);
 ck(xId+"changed_private_only",!changed||x.visibility==="private");
 }
 for(const [j,t]of a.public_types.entries()){
 const x=get(a,t.api_declaration_locator),o=old.public_types.find(x=>x.name===t.name),pId=id+"type."+j+".";
 ck(pId+"owner",same(pin(t.source),pin(a.subject.source))&&same(pin(t.driver),pin(a.subject.driver)));
 ck(pId+"decl_locator",!!x&&x.name===t.name&&x.visibility!=="private"&&x.full_header===t.full_header&&x.full_type===t.full_type);
 ck(pId+"header_span",s.slice(t.source_header_start_utf16,t.source_header_end_utf16)===t.full_header);
 ck(pId+"example_span",d.slice(t.driver_start_utf16,t.driver_end_utf16)===t.full_imported_example);
 ck(pId+"example_hash",same(identity(t.full_imported_example),pin(t.example_identity)));
 ck(pId+"all_public_type_bytes_retained",!!o&&o.full_header===t.full_header&&o.full_type===t.full_type&&o.full_imported_example===t.full_imported_example);
 if(t.type_identity)ck(pId+"type_hash",same(identity(t.full_type),pin(t.type_identity)));
 }
 ck(id+"source_audit_order",same(audits(s,a.subject.namespace),names(a.ordered_audits)));
 ck(id+"driver_audit_order",same(audits(d,a.subject.namespace),names(a.ordered_audits)));
 ck(id+"historical_audit_order",same(names(old.ordered_audits),names(a.ordered_audits)));
 const std=sub.kind==="original"?a.standard_library_dependencies.exact_cast_contract:a.standard_library_dependencies.additional_exact_official_contracts[0];
 verify(std.source,id+"cast_standard_source");
 ck(id+"exact_core_cast_iff",std.declaration==="Int.ofNat_le"&&std.version==="leanprover/lean4:v4.19.0"&&read(std.source.git_blob).slice(std.source_start_utf16,std.source_end_utf16)===std.full_declaration&&std.full_declaration.includes("(↑m : Int) ≤ ↑n ↔ m ≤ n"));
 const cl=a.complete_source_closure,{reference,...embedded}=cl;
 ck(id+"closure_document",same(embedded,doc(reference)));ck(id+"closure_counts",cl.modules.length===sub.modules&&cl.modules.filter(x=>x.object).length===sub.qualified);
 ck(id+"closure_unique",new Set(cl.modules.map(x=>x.module)).size===sub.modules);
 ck(id+"closure_order_set",same([...cl.topological_order].sort(),cl.modules.map(x=>x.module).sort()));
 const seen=new Set();let objectBytes=0;
 for(const mod of cl.topological_order){
 const r=cl.modules.find(x=>x.module===mod),rid=id+"closure."+mod+".";
 ck(rid+"topology",r.imports.filter(x=>x.startsWith("P196.")).every(x=>seen.has(x)));seen.add(mod);
 if(r.object){const q=providers.find(x=>x.module===mod);ck(rid+"actual_source_object",!!q&&same(pin(q.source),pin(r.source))&&same(pin(q.object),pin(r.object)));ck(rid+"actual_imports",!!q&&same(q.imports,r.imports));objectBytes+=r.object.bytes;}
 else{verify(r.source,rid+"source");ck(rid+"exact_imports",same(imports(read(r.source.git_blob)),r.imports));ck(rid+"no_object",r.object==null);}
 }
 ck(id+"object_bytes",objectBytes===sub.object_bytes);
 ck(id+"own_source_no_object",cl.modules.some(x=>x.module===a.subject.module&&same(pin(x.source),pin(a.subject.source))&&!x.object));
 ck(id+"contracts_count",a.direct_defining_contracts.contracts.length===sub.contracts);
 for(const [j,c]of a.direct_defining_contracts.contracts.entries()){
 const raw=read(c.source.git_blob),r=cl.modules.find(x=>x.module===c.module),cid=id+"contract."+j+".";
 verify(c.source,cid+"owner");
 ck(cid+"current_closure_owner",!!r&&same(pin(r.source),pin(c.source)));
 ck(cid+"complete_span",raw.slice(c.source_start_utf16,c.source_end_utf16)===c.full_declaration);
 ck(cid+"header_hash",same(identity(c.full_header),pin(c.header_identity)));
 ck(cid+"declaration_hash",same(identity(c.full_declaration),pin(c.declaration_identity)));
 ck(cid+"header_in_body",c.full_declaration.includes(c.full_header));
 }
 for(const [j,c]of a.literal_private_adapter_copies.entries()){
 const localSpan=c.current_span??c.local_span,donor=c.current_parent_source??c.donor_source,donorSpan=c.current_parent_span??c.donor_span,local=s.slice(...localSpan),cid=id+"private_copy."+j+".";
 ck(cid+"literal",local===read(donor.git_blob).slice(...donorSpan)&&local===c.full_declaration);
 ck(cid+"hash",same(identity(local),pin(c.identity??c.local_declaration_identity)));
 const parent=input.contacts.find(x=>x.module===(c.current_parent_module??c.donor_module));
 const pa=parent?doc(parent.API):null,pd=pa?.own_declarations.find(x=>x.name===c.name);
 ck(cid+"current_closed_parent_body",!!pd&&pd.full_declaration===local);
 }
 for(const [j,p]of input.contacts.entries()){
 const r=cl.modules.find(x=>x.module===p.module);if(!r)continue;const pa=doc(p.API),subject=rootPeer.subjects[j],pid=id+"contact."+j+".";
 ck(pid+"current_source_API",same(pin(r.source),pin(pa.subject.source))&&same(pin(r.source),pin(p.source)));
 ck(pid+"Root_peer_source",same(pin(subject.source),pin(p.source)));
 ck(pid+"Root_peer_driver",same(pin(subject.driver),pin(pa.subject.driver)));
 ck(pid+"Root_peer_API",same(pin(subject.API),pin(p.API)));
 ck(pid+"no_native_object",!r.object);
 }
 }
 for(const [j,f]of input.author_files.entries())verify(f,"author_readback."+j);
 return {schema:"P196_MIXED_CAST_SUCCESSORS_DISTINCT_CHECKS_V1",comparisons:checks.length,checks,findings:checks.filter(x=>!x.ok),execution:{source:0,driver:0,provider:0,original_endpoint:0,ref:0}};
}

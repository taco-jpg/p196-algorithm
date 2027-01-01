function checkContact(kind, oldAPI, nextAPI, oldSource, nextSource, driver, inverse, context, H) {
 const rows=[],eq=(label,a,b)=>rows.push({label,pass:H.equal(a,b)}),ok=(label,a)=>rows.push({label,pass:!!a});
 eq("old.source.hash",H.textPin(oldSource),oldAPI.subject.source);
 eq("new.source.hash",H.textPin(nextSource),nextAPI.subject.source);
 eq("driver.hash",H.textPin(driver),oldAPI.subject.driver);
 eq("driver.literal",driver,nextAPI.complete_public_type_driver.whole_utf8);
 eq("driver.record.literal",nextAPI.complete_public_type_driver,oldAPI.complete_public_type_driver);
 eq("imports.literal",nextSource.match(/^import .*$/gm),oldSource.match(/^import .*$/gm));
 let forward=oldSource;
 for(const r of inverse.regions){eq("region."+r.id+".before",forward.slice(r.start_utf16,r.start_utf16+r.before.length),r.before);forward=forward.slice(0,r.start_utf16)+r.after+forward.slice(r.start_utf16+r.before.length);}
 eq("whole.forward",forward,nextSource);
 let reverse=nextSource;
 for(const r of inverse.regions.slice().reverse()){eq("region."+r.id+".after",reverse.slice(r.start_utf16,r.start_utf16+r.after.length),r.after);reverse=reverse.slice(0,r.start_utf16)+r.before+reverse.slice(r.start_utf16+r.after.length);}
 eq("whole.reverse",reverse,oldSource);
 eq("regions.count",inverse.regions.length,2);
 let changed=0;
 nextAPI.own_declarations.forEach((d,i)=>{
   const p=oldAPI.own_declarations[i];
   eq(d.name+".header",d.full_header,p.full_header);
   eq(d.name+".type",d.full_type,p.full_type);
   eq(d.name+".header.hash",H.textPin(d.full_header),d.header_identity);
   eq(d.name+".declaration.hash",H.textPin(d.full_declaration),d.declaration_identity);
   eq(d.name+".source.slice",nextSource.slice(d.source_start_utf16,d.source_end_utf16),d.full_declaration);
   eq(d.name+".header.slice",nextSource.slice(d.source_header_start_utf16,d.source_header_end_utf16),d.full_header);
   eq(d.name+".source.owner",d.source,nextAPI.subject.source);
   if(d.full_declaration!==p.full_declaration){changed++;ok(d.name+".only.timer.changed",/first_contact_negative_timer$/.test(d.name));}
   else ok(d.name+".body.literal",true);
 });
 eq("exactly.one.changed.body",changed,1);
 nextAPI.public_types.forEach((t,i)=>{
   const p=oldAPI.public_types[i],d=nextAPI.own_declarations[t.api_declaration_locator[1]];
   eq(t.name+".public.header",t.full_header,p.full_header);
   eq(t.name+".public.type",t.full_type,p.full_type);
   eq(t.name+".driver.example",t.full_imported_example,p.full_imported_example);
   eq(t.name+".driver.slice",driver.slice(t.driver_start_utf16,t.driver_end_utf16),t.full_imported_example);
   eq(t.name+".driver.hash",H.textPin(t.full_imported_example),t.example_identity);
   eq(t.name+".type.source.owner",t.source,nextAPI.subject.source);
   eq(t.name+".type.declaration.header",t.full_header,d.full_header);
   eq(t.name+".type.declaration.extents",[t.source_start_utf16,t.source_end_utf16],[d.source_start_utf16,d.source_end_utf16]);
 });
 eq("public.types.count",nextAPI.public_types.length,3);
 eq("audit.names.literal",nextAPI.ordered_audits,oldAPI.ordered_audits);
 eq("source.audit.lines.literal",nextSource.match(/^#print axioms .*$/gm),oldSource.match(/^#print axioms .*$/gm));
 eq("driver.audit.lines.literal",driver.match(/^#print axioms .*$/gm),oldAPI.complete_public_type_driver.whole_utf8.match(/^#print axioms .*$/gm));
 nextAPI.literal_private_adapter_copies.forEach(cp=>{const d=nextAPI.own_declarations.find(x=>x.name===cp.name);eq(cp.name+".private.copy",cp.full_declaration,d.full_declaration);eq(cp.name+".copy.span",nextSource.slice(...cp.local_span),cp.full_declaration);eq(cp.name+".copy.owner",cp.local_source,nextAPI.subject.source);});
 eq("all.imported.contracts.literal",nextAPI.direct_defining_contracts,oldAPI.direct_defining_contracts);
 eq("all.supplier.source.pins.literal",nextAPI.whole_supplier_sources,oldAPI.whole_supplier_sources);
 const order=nextAPI.complete_source_closure.topological_order,pos=new Map(order.map((m,i)=>[m,i]));
 const graphBy=new Map(context.graph.modules.map(r=>[r.module,r]));
 eq("closure.order.literal",order,oldAPI.complete_source_closure.topological_order);
 for(const r of nextAPI.complete_source_closure.modules){
   const base=graphBy.get(r.module),repair=context.subjects.find(x=>x.module===r.module);
   ok(r.module+".closure.exists",!!base);
   eq(r.module+".closure.imports",r.imports,base.imports);
   eq(r.module+".closure.source",r.source,repair?repair.source:base.source);
   if(base.object)eq(r.module+".qualified.object.unchanged",r.object,base.object);
   for(const dep of r.imports)if(!dep.startsWith("Std"))ok(r.module+" -> "+dep+".topology",pos.has(dep)&&pos.get(dep)<pos.get(r.module));
 }
 ok("explicit.phase.proposition.transport",nextSource.includes("(fun d : Candidate => i<rank (markedPattern d.1.1 d.2))\n      hPhase).mp hiRank"));
 ok("explicit.Nat.quotient.sign",nextSource.includes("(Int.ofNat_nonneg (t/p))"));
 ok("old.phase.simp.removed",!nextSource.includes("simpa only [hPhase] using hiRank"));
 ok("old.quotient.omega.removed",!nextSource.includes("(show (0 : Int)≤((t/p : Nat) : Int) by omega)"));
 eq("execution.source",nextAPI.original36_boundary.current_source_compiler_invocations,0);
 eq("execution.types",nextAPI.original36_boundary.current_type_invocations,0);
 return {schema:"P196_FIRST_CONTACT_ORIGINAL36_STATIC_CHECKS_V1",kind,subject:nextAPI.subject,comparison_count:rows.length,findings:rows.filter(r=>!r.pass),checks:rows,scope:"Pure text, hash, offset, inverse and saved-owner comparisons. No Lean, provider, driver, observer or endpoint execution."};
}

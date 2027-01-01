function check(d,H){
 const rows=[],findings=[];const ck=(name,ok)=>{rows.push({name,pass:!!ok});if(!ok)findings.push(name);};
 const eq=(name,a,b)=>ck(name,H.equal(a,b));
 eq("old source pin",H.textPin(d.oldSource.raw),d.oldSource.pin);
 eq("current source pin",H.textPin(d.source.raw),d.source.pin);
 eq("unchanged whole driver",d.driver.raw,d.oldAPI.subject.full_driver_utf8);
 eq("unchanged driver pin",d.driver.pin,d.oldAPI.subject.driver);
 const r=d.inverse.regions[0];
 eq("one-region source forward",d.oldSource.raw.replace(r.before,r.after),d.source.raw);
 eq("one-region source reverse",d.source.raw.replace(r.after,r.before),d.oldSource.raw);
 ck("diagnostic exact measured rewrite",d.diagnostic.raw.includes("tactic 'rewrite' failed")&&d.diagnostic.raw.includes(".center = none"));
 ck("explicit constructor reduction",r.after==="      change center = none at hcenter\n"+r.before);
 eq("declaration count",d.declarations.length,d.oldDeclarations.length);
 for(let i=0;i<d.declarations.length;i++){const a=d.declarations[i],b=d.oldDeclarations[i];
 eq(a.name+" header",a.full_header,b.full_header);
 eq(a.name+" source",a.source,d.source.pin);
 eq(a.name+" source slice",d.source.raw.slice(a.source_start_utf16,a.source_end_utf16),a.full_declaration);
 eq(a.name+" header hash",H.textPin(a.full_header),a.header_identity);
 eq(a.name+" declaration hash",H.textPin(a.full_declaration),a.declaration_identity);
 if(a.name!=="frame_reconstruct")eq(a.name+" body literal",a.full_declaration,b.full_declaration);
 }
 eq("public type count",d.types.types.length,1);
 eq("full driver body",d.types.whole_driver_utf8,d.driver.raw);
 for(let i=0;i<d.types.types.length;i++){const t=d.types.types[i],o=d.oldTypes.types[i],a=d.declarations.find(x=>x.name===t.name);
 for(const k of ["complete_source_type","complete_imported_type","complete_imported_example","type_identity","example_identity","axiom_audit"])eq("type "+k,t[k],o[k]);
 eq("type current source",t.source,d.source.pin);eq("type current start",t.source_start_utf16,a.source_start_utf16);eq("type current end",t.source_end_utf16,a.source_end_utf16);
 ck("full example literal",d.driver.raw.includes(t.complete_imported_example));}
 eq("source audits",d.source.raw.match(/^#print axioms .+$/gm),d.oldSource.raw.match(/^#print axioms .+$/gm));
 eq("driver audits",d.driver.raw.match(/^#print axioms .+$/gm),d.source.raw.match(/^#print axioms .+$/gm));
 eq("imports literal",d.source.raw.match(/^import .+$/gm),d.oldSource.raw.match(/^import .+$/gm));
 for(const n of d.closure.nodes){eq(n.module+" whole source",H.textPin(n.full_source_utf8),n.source);
 if(n.module===d.oldAPI.subject.module){eq("own current source",n.source,d.source.pin);eq("own object pending",n.object,null);continue;}
 const i=d.providers.findIndex(x=>x.module===n.module);ck(n.module+" provider exists",i>=0);
 eq(n.module+" provider locator",n.qualification.path,["providers",i]);eq(n.module+" provider authority",n.qualification.authority,d.authority.providers);
 eq(n.module+" qualified source",n.source,d.providers[i].source);eq(n.module+" qualified object",n.object,d.providers[i].object);
 }
 for(let i=0;i<d.contracts.contracts.length;i++){const c=d.contracts.contracts[i],o=d.oldContracts.contracts[i],s=d.contracts.whole_sources.find(x=>x.module===c.module);const j=d.providers.findIndex(x=>x.module===c.module);
 for(const k of ["source","full_header","full_declaration","header_identity","declaration_identity"])eq("contract"+i+" literal "+k,c[k],o[k]);
 eq("contract"+i+" slice",s.full_source_utf8.slice(c.source_start_utf16,c.source_end_utf16),c.full_declaration);
 eq("contract"+i+" locator",c.current_qualification.path,["providers",j]);eq("contract"+i+" authority",c.current_qualification.authority,d.authority.providers);
 }
 for(let i=0;i<d.contracts.whole_sources.length;i++){const s=d.contracts.whole_sources[i],o=d.oldContracts.whole_sources[i];eq("supplier"+i+" full body",s.full_source_utf8,o.full_source_utf8);eq("supplier"+i+" source",H.textPin(s.full_source_utf8),s.source);}
 for(const a of d.reuse.adapters){const own=d.declarations.find(x=>x.name===a.name);eq("adapter "+a.name+" current own",a.own,own);eq("adapter "+a.name+" literal",a.own.full_declaration,a.donor.full_declaration);}
 ck("no invalid current locator",!JSON.stringify(d.closure).includes('"providers",-1')&&!JSON.stringify(d.contracts).includes('"providers",-1'));
 ck("fresh source not in current providers",!d.providers.some(x=>x.source.git_blob===d.source.pin.git_blob));
 return {schema:"P196_NATIVE20_ALLFRAMES_NARROW_STATIC_CHECKS_V1",comparisons:rows.length,findings,rows,source_executions:0,driver_executions:0,finite_predicate_evaluations:0};
}

function check(d,H){
 const rows=[],findings=[];const ck=(name,ok)=>{rows.push({name,pass:!!ok});if(!ok)findings.push(name);};const eq=(n,a,b)=>ck(n,H.equal(a,b));
 eq("source complete pin",H.textPin(d.source.raw),d.source.pin);eq("driver complete pin",H.textPin(d.driver.raw),d.driver.pin);
 eq("single direct import",d.source.raw.match(/^import .+$/gm),["import P196.OriginalMotifCycleMultiplier"]);
 eq("sixteen own declarations",d.declarations.length,16);eq("five public declarations",d.declarations.filter(x=>!x.private).length,5);
 ck("no proof placeholder",!/(^|\n)\s*(axiom |sorry\b|admit\b)/.test(d.source.raw));
 const pub=d.declarations.filter(x=>!x.private);
 const audits=d.source.raw.match(/^#print axioms (.+)$/gm).map(x=>x.slice(14));
 eq("source audit order",audits,pub.map(x=>x.qualified_name));
 eq("driver audit order",d.driver.raw.match(/^#print axioms (.+)$/gm).map(x=>x.slice(14)),audits);
 for(const r of d.declarations){eq(r.name+" current source",r.source,d.source.pin);eq(r.name+" full slice",d.source.raw.slice(r.source_start_utf16,r.source_end_utf16),r.full_declaration);eq(r.name+" declaration hash",H.textPin(r.full_declaration),r.declaration_identity);eq(r.name+" header hash",H.textPin(r.full_header),r.header_identity);ck(r.name+" header prefix",r.full_declaration.startsWith(r.full_header));}
 eq("five full types",d.types.length,5);eq("five complete examples",(d.driver.raw.match(/^example\s*:/gm)||[]).length,5);
 for(const t of d.types){const x=d.declarations.find(x=>x.qualified_name===t.qualified_name);eq(t.name+" source header",t.complete_source_type,x.full_header);eq(t.name+" source pin",t.source,d.source.pin);eq(t.name+" source start",t.source_start_utf16,x.source_start_utf16);eq(t.name+" complete driver slice",d.driver.raw.slice(t.driver_start_utf16,t.driver_end_utf16),t.complete_imported_example);eq(t.name+" type hash",H.textPin(t.complete_imported_type),t.type_identity);eq(t.name+" example hash",H.textPin(t.complete_imported_example),t.example_identity);}
 eq("six literal adapters",d.reuse.adapters.length,6);for(const a of d.reuse.adapters){eq(a.name+" literal donor",a.own.full_declaration,a.donor.full_declaration);eq(a.name+" current own",a.own.source,d.source.pin);const i=d.providers.findIndex(x=>x.module===a.donor_module);ck(a.name+" donor exists",i>=0);eq(a.name+" donor source",a.donor_source,d.providers[i].source);eq(a.name+" qualified donor locator",a.current_qualification.path,["providers",i]);ck(a.name+" no private imported call",a.private_imported_constant_called===false);}
 const ns=d.closure.nodes,mods=new Set(ns.map(x=>x.module));eq("nineteen complete closure modules",ns.length,19);
 for(const n of ns){eq(n.module+" whole source",H.textPin(n.full_source_utf8),n.source);eq(n.module+" literal imports",[...n.full_source_utf8.matchAll(/^import\s+([^\s]+)\s*$/gm)].map(m=>m[1]),n.imports);
 if(n.module===d.module){eq("own pending source",n.source,d.source.pin);eq("own no object",n.object,null);continue;}
 const i=d.providers.findIndex(x=>x.module===n.module);ck(n.module+" provider present",i>=0);eq(n.module+" provider source",n.source,d.providers[i].source);eq(n.module+" provider object",n.object,d.providers[i].object);eq(n.module+" provider index",n.qualification.path,["providers",i]);eq(n.module+" provider authority",n.qualification.authority,d.authority.providers);
 }
 for(const e of d.closure.edges){ck("edge "+e.from+" -> "+e.to,mods.has(e.from)&&mods.has(e.to));ck("topology "+e.from+" -> "+e.to,d.closure.topological_order.indexOf(e.to)<d.closure.topological_order.indexOf(e.from));}
 for(const e of d.closure.standard_edges)eq("official SDK edge "+e.from,e.to,"Std");
 eq("twenty-one complete project contracts",d.contracts.contracts.length,21);
 for(const c of d.contracts.contracts){const s=d.contracts.whole_sources.find(x=>x.module===c.module);ck(c.qualified_name+" whole owner present",!!s);eq(c.qualified_name+" literal declaration",s.full_source_utf8.slice(c.source_start_utf16,c.source_end_utf16),c.full_declaration);eq(c.qualified_name+" header hash",H.textPin(c.full_header),c.header_identity);eq(c.qualified_name+" declaration hash",H.textPin(c.full_declaration),c.declaration_identity);ck(c.qualified_name+" header prefix",c.full_declaration.startsWith(c.full_header));const i=d.providers.findIndex(x=>x.module===c.module);eq(c.qualified_name+" current owner",c.current_qualification.path,["providers",i]);eq(c.qualified_name+" current source",c.source,d.providers[i].source);}
 for(const s of d.contracts.whole_sources)eq(s.module+" contract whole source",H.textPin(s.full_source_utf8),s.source);
 eq("thirty-two full SDK records",d.sdk.contracts.length,32);
 for(const c of d.sdk.contracts){const s=d.sdk.whole_sources.find(x=>x.module===c.module);ck(c.qualified_name+" official owner",!!s&&s.official_url.includes("lean4")&&s.official_url.includes("v4.19.0"));eq(c.qualified_name+" SDK declaration hash",H.textPin(c.full_declaration),c.declaration_identity);eq(c.qualified_name+" SDK header hash",H.textPin(c.full_header),c.header_identity);ck(c.qualified_name+" SDK header prefix",c.full_declaration.startsWith(c.full_header));if(c.source_start_utf16!==undefined)eq(c.qualified_name+" SDK full slice",s.full_source_utf8.slice(c.source_start_utf16,c.source_end_utf16),c.full_declaration);else ck(c.qualified_name+" SDK full occurrence",s.full_source_utf8.includes(c.full_declaration));}
 for(const s of d.sdk.whole_sources)eq(s.module+" SDK complete source",H.textPin(s.full_source_utf8),s.source);
 const inv=d.inverse,rg=inv.regions[0];eq("pre-entry inverse forward",inv.before_full_utf8.replace(rg.before,rg.after),d.source.raw);eq("pre-entry inverse reverse",d.source.raw.replace(rg.after,rg.before),inv.before_full_utf8);
 ck("fresh subject has no provider object",!d.providers.some(x=>x.source.git_blob===d.source.pin.git_blob));
 return {schema:"P196_CYCLE_SIGN_STATIC_SOURCE_API_ALIGNMENT_V1",comparisons:rows.length,findings,rows,source_executions:0,driver_executions:0,mathematical_grid_evaluations:0};
}

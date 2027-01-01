function checkNative1CastRepair(I,H) {
 const checks=[],eq=(label,a,b)=>checks.push({label,pass:H.equal(a,b)}),ok=(label,p)=>checks.push({label,pass:!!p});
 const pin=(label,raw,p)=>eq(label,H.textPin(raw),p);
 pin("source/current",I.source,I.api.subject.source);pin("driver/unchanged",I.driver,I.oldApi.subject.driver);
 eq("source/current embedded",I.api.whole_source_utf8,I.source);eq("source/driver identity",I.api.subject.driver,I.oldApi.subject.driver);
 eq("source/public header order",I.api.public_type_order,I.oldApi.public_type_order);
 eq("source/audit order",I.api.ordered_audits,I.oldApi.ordered_audits);
 eq("source/imports",(I.source.match(/^import .+$/gm)||[]),(I.before.match(/^import .+$/gm)||[]));
 eq("source/two exact repair regions",I.inverse.regions.length,2);
 let f=I.before;
 for(const [i,e] of I.inverse.regions.entries()){eq("forward/unique/"+i,f.split(e.before).length-1,1);f=f.replace(e.before,e.after);}
 eq("forward/complete",f,I.source);
 for(const [i,e] of [...I.inverse.regions].reverse().entries()){eq("reverse/unique/"+i,f.split(e.after).length-1,1);f=f.replace(e.after,e.before);}
 eq("reverse/complete",f,I.before);
 pin("inverse/before",I.inverse.before_utf8,I.inverse.before);pin("inverse/after",I.inverse.after_utf8,I.inverse.after);
 eq("inverse/before literal",I.inverse.before_utf8,I.before);eq("inverse/after literal",I.inverse.after_utf8,I.source);
 eq("driver/complete embedded authority",I.api.complete_public_type_driver,I.oldApi.complete_public_type_driver);
 eq("types/own declarations",I.declarations.declarations,I.api.own_declarations);
 eq("types/full rows",I.types.public_types,I.api.public_types);
 for(const d of I.api.own_declarations){
  const old=I.oldApi.own_declarations.find(x=>x.name===d.name),p="declaration/"+d.name;
  eq(p+"/source",d.source,I.api.subject.source);eq(p+"/full slice",I.source.slice(d.start_utf16,d.end_utf16),d.complete_declaration);
  eq(p+"/header preserved",d.complete_header,old.complete_header);eq(p+"/header identity",d.header_identity,old.header_identity);
  pin(p+"/body hash",d.complete_declaration,d.declaration_identity);
 }
 for(const t of I.api.public_types){
  const old=I.oldApi.public_types.find(x=>x.name===t.name),d=I.api.own_declarations.find(x=>x.name===t.name),p="type/"+t.name;
  for(const k of ["complete_header","header_identity","complete_type","full_type","driver","driver_start_utf16","driver_end_utf16","full_example","full_imported_example","example_identity"])eq(p+"/"+k,t[k],old[k]);
  eq(p+"/current source",t.source,I.api.subject.source);eq(p+"/current span",[t.source_start_utf16,t.source_end_utf16],[d.start_utf16,d.end_utf16]);
  eq(p+"/driver slice",I.driver.slice(t.driver_start_utf16,t.driver_end_utf16),t.full_example);
 }
 eq("contracts/project unchanged",I.api.direct_defining_contracts,I.oldApi.direct_defining_contracts);
 eq("contracts/whole suppliers unchanged",I.api.whole_supplier_sources,I.oldApi.whole_supplier_sources);
 eq("closure/unchanged edges",I.closure.edges,I.oldClosure.edges);
 eq("closure/unchanged topology",I.closure.topological_order,I.oldClosure.topological_order);
 eq("closure/unchanged counts",I.closure.counts,I.oldClosure.counts);
 for(const n of I.closure.modules){const old=I.oldClosure.modules.find(x=>x.module===n.module);if(n.module===I.api.subject.module){eq("closure/own source",n.source,I.api.subject.source);const copy={...n,source:old.source};eq("closure/own only source",copy,old);}else eq("closure/parent literal/"+n.module,n,old);}
 eq("standard/old records preserved",I.standard.contracts.slice(0,-1),I.oldStandard.contracts);
 eq("standard/old whole sources preserved",I.standard.whole_sources.slice(0,-1),I.oldStandard.whole_sources);
 const c=I.standard.contracts.at(-1),w=I.standard.whole_sources.at(-1);
 eq("standard/added public name",c.qualified_name,"Int.natCast_one");
 eq("standard/added exact theorem",c.full_declaration,"protected theorem natCast_one : ((1 : Nat) : Int) = (1 : Int) := rfl");
 eq("standard/added complete slice",w.complete_source_utf8.slice(c.source_start_utf16,c.source_end_utf16),c.full_declaration);
 pin("standard/whole official source",w.complete_source_utf8,w.source);
 eq("standard/API current contracts",I.api.standard_library_reuse.contracts,I.standard.contracts);
 eq("standard/API count",I.api.counts.standard_contracts,I.standard.contracts.length);
 ok("current/no placeholder",!/\b(sorry|admit|sorryAx)\b/.test(I.source));
 ok("current/no unsupported by_contra",!/\bby_contra\b/.test(I.source));
 const failures=checks.filter(c=>!c.pass);
 return {schema:"P196_NATIVE1_CAST_REPAIR_STATIC_CHECKS_V1",subject:I.api.subject,comparisons:checks.length,passed:checks.length-failures.length,failed:failures.length,checks,failures,execution:{lean:false,native:false,source_or_driver_replay:false,original_endpoints:false},scope:"Current two-site source successor, all unchanged headers/drivers/imported project scopes, current extents and exact official cast-one declaration."};
}


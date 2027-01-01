function checkSuppliedPeriodicTail(I,H){
 const checks=[],ok=(label,v)=>checks.push({label,ok:!!v}),eq=(label,a,b)=>ok(label,H.equal(a,b));
 eq("Complete source identity",H.textPin(I.source),I.source_pin);eq("Complete imported driver identity",H.textPin(I.driver),I.driver_pin);
 eq("Eight complete declarations",I.declarations.length,8);
 const pubs=I.declarations.filter(d=>d.visibility==="public"),priv=I.declarations.filter(d=>d.visibility==="private");
 eq("Three public declarations",pubs.length,3);eq("Five credited private adapters",priv.length,5);
 eq("Exact source imports",[...I.source.matchAll(/^import (.+)$/gm)].map(x=>x[1]),["P196.CarrySwitchOriginalSuppliedStockStep","P196.CarrySwitchOriginalNondepletingTail"]);
 eq("Exact driver import",[...I.driver.matchAll(/^import (.+)$/gm)].map(x=>x[1]),["P196.CarrySwitchOriginalSuppliedPeriodicTail"]);
 ok("No unproved or unsafe source commands",!/\b(sorry|admit|axiom|unsafe|native_decide)\b/.test(I.source));
 ok("No unproved or unsafe driver commands",!/\b(sorry|admit|axiom|unsafe|native_decide)\b/.test(I.driver));
 for(const d of I.declarations){eq("Complete declaration extent "+d.name,I.source.slice(d.source_start_utf16,d.source_end_utf16),d.full_declaration);eq("Complete declaration header "+d.name,I.source.slice(d.source_header_start_utf16,d.source_header_end_utf16),d.full_header);eq("Whole declaration identity "+d.name,H.textPin(d.full_declaration),d.declaration_identity);eq("Whole header identity "+d.name,H.textPin(d.full_header),d.header_identity);}
 for(const d of priv){const p=I.parent_api.own_declarations.find(x=>x.name===d.name);eq("Literal credited private declaration "+d.name,d.full_declaration,p.full_declaration);}
 eq("Complete public type rows",I.types.length,3);
 for(let i=0;i<3;i++){const t=I.types[i],d=pubs[i];eq("Public row declaration "+i,t.qualified_name,d.qualified_name);eq("Complete public source type "+i,t.complete_source_type,d.full_header);eq("Complete public source header "+i,t.complete_source_header,d.full_header);eq("Complete imported example extent "+i,I.driver.slice(t.driver_example_start_utf16,t.driver_example_end_utf16),t.complete_imported_example);eq("Complete imported example identity "+i,H.textPin(t.complete_imported_example),t.imported_example_identity);ok("Infinite actuality absent from public type "+i,!/\b(ActualProfile|GreatestActual|hLow|hc)\b/.test(d.full_header));ok("Original admissibility retained "+i,d.full_header.includes("(ha : FoldedDecimal.Admissible L q)"));ok("Positive full return retained "+i,d.full_header.includes("(hp : 0<p) (hReturn : iterate profileSuccessor p c=c)"));}
 eq("Exact source audits",[...I.source.matchAll(/^#print axioms (.+)$/gm)].map(x=>x[1]),pubs.map(x=>x.name));
 eq("Exact imported audits",[...I.driver.matchAll(/^#print axioms (.+)$/gm)].map(x=>x[1]),pubs.map(x=>x.qualified_name));
 ok("Only local supplied stock step is invoked",I.source.includes("have hStep := supplied_rank_preserving_stock_step q L threshold ha")&&!I.source.includes("actual_rank_preserving_stock_step")&&!I.source.includes("actual_profile_forward_rank"));
 ok("Cycle rank proof retains exact positive-period iterate bound",I.source.includes("periodic_phase_rank c (p*(j+1)) j hReturn' hBound"));
 ok("Reserve restoration retains original reserve",pubs[1].full_header.includes("Realizes q L threshold c (2*p+3) (n+p)"));
 ok("Infinite supplied tail retains original n",pubs[2].full_header.includes("(n+p*k)")&&pubs[2].full_header.includes("(n+j)"));
 ok("No arbitrary actual start selected",!/\bobtain\s+⟨n[,，]/.test(I.source));
 for(const c of I.contracts.contracts){const text=c.module==="P196.CarrySwitchOriginalSuppliedStockStep"?I.helper:I.suppliers[c.module];eq("Complete current defining contract "+c.qualified_name,text.slice(c.source_start_utf16,c.source_end_utf16),c.full_declaration);eq("Current contract header identity "+c.qualified_name,H.textPin(c.full_header),c.header_identity);eq("Current contract declaration identity "+c.qualified_name,H.textPin(c.full_declaration),c.declaration_identity);}
 eq("Complete used contracts",I.contracts.contracts.length,34);
 const seen=new Set(),pool=new Map(I.actual77.providers.map(x=>[x.module,x]));
 for(const p of I.closure.modules){ok("Topological dependency order "+p.module,p.imports.every(m=>!m.startsWith("P196.")||seen.has(m)));seen.add(p.module);if(p.object){const q=pool.get(p.module);eq("Qualified exact source "+p.module,p.source,q?.source);eq("Qualified exact object "+p.module,p.object,q?.object);eq("Qualified import graph "+p.module,p.imports,q?.imports);}else ok("Explicitly pending helper or own source "+p.module,["P196.CarrySwitchOriginalSuppliedStockStep","P196.CarrySwitchOriginalSuppliedPeriodicTail"].includes(p.module));}
 eq("Complete closure order",I.closure.topological_order,I.closure.modules.map(x=>x.module));eq("Qualified provider count",I.closure.modules.filter(x=>x.object).length,70);eq("Pending source count",I.closure.modules.filter(x=>!x.object).length,2);
 return{schema:"P196_SUPPLIED_PERIODIC_TAIL_AUTHOR_STATIC_CHECKS_V1",comparisons:checks.length,checks,findings:checks.filter(x=>!x.ok),execution:{Lean:0,native:0,source_compiles:0,provider_recompiles:0},status:"SOURCE_ONLY_NOT_COMPILED"};
}
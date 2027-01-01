function reviewNative5ParityAPI(D,H){
 const records=[],eq=(name,a,b)=>records.push({name,pass:H.equal(a,b)}),ok=(name,x)=>eq(name,!!x,true),parse=k=>JSON.parse(D[k].raw);
 for(const[k,v]of Object.entries(D))eq("full pin "+k,H.textPin(v.raw),v.pin);
 const A=parse("API"),O=parse("oldAPI"),DD=parse("declarations"),T=parse("types"),C=parse("closure"),OC=parse("oldClosure"),K=parse("contracts"),OK=parse("oldContracts"),Q=parse("qualification"),M=parse("metadataInverse"),P=parse("providers"),L=parse("consumption"),AD=parse("adoption");
 eq("current source",A.subject.source,D.source.pin);eq("literal driver",A.subject.driver,D.driver.pin);eq("whole source",A.whole_source_utf8,D.source.raw);
 eq("complete driver pin",A.complete_public_type_driver.source,D.driver.pin);eq("complete driver bytes",A.complete_public_type_driver.whole_utf8,D.driver.raw);eq("whole driver definition literal",A.complete_public_type_driver,O.complete_public_type_driver);
 eq("declaration locator",A.declaration_document,D.declarations.pin);eq("type locator",A.public_type_document,D.types.pin);eq("contract locator",A.contract_document,D.contracts.pin);eq("closure locator",A.complete_source_closure.document,D.closure.pin);eq("qualification locator",A.current_supplier_qualification,D.qualification.pin);
 eq("declarations are complete document",A.own_declarations,DD.declarations);eq("types are complete document",A.public_types,T.types);eq("current declaration source",DD.source,D.source.pin);eq("current type source",T.source,D.source.pin);eq("current type driver",T.driver,D.driver.pin);
 eq("nine declarations",DD.declarations.length,9);eq("two full types",T.types.length,2);eq("two source audits",A.ordered_audits.length,2);eq("literal type order",A.public_type_order,O.public_type_order);eq("literal ordered audits",A.ordered_audits,O.ordered_audits);eq("type audits",T.ordered_audits,A.ordered_audits);
 for(const r of DD.declarations){
  const old=O.own_declarations.find(x=>x.name===r.name);
  eq("source owner "+r.name,r.source,D.source.pin);eq("exact source extent "+r.name,D.source.raw.slice(r.source_start_utf16,r.source_end_utf16),r.full_declaration);
  eq("header hash "+r.name,H.textPin(r.full_header),r.header_identity);eq("body hash "+r.name,H.textPin(r.full_declaration),r.declaration_identity);
  eq("literal header "+r.name,r.full_header,old.full_header);
  if(r.name!=="supplied_periodic_mass_midpoint")eq("literal other body "+r.name,r.full_declaration,old.full_declaration);
 }
 for(const t of T.types){
  const o=O.public_types.find(x=>x.name===t.name),d=DD.declarations.find(x=>x.name===t.name);
  eq("full public body "+t.name,t.full_declaration,d.full_declaration);eq("public source extent "+t.name,D.source.raw.slice(t.source_start_utf16,t.source_end_utf16),t.full_declaration);
  eq("public current owner "+t.name,t.source,D.source.pin);eq("literal public header "+t.name,t.full_header,o.full_header);eq("literal full example "+t.name,t.full_example,o.full_example);
  eq("example in exact driver "+t.name,D.driver.raw.split(t.full_example).length,2);eq("current public body digest "+t.name,H.textPin(t.full_declaration),t.declaration_identity);eq("current public header digest "+t.name,H.textPin(t.full_header),t.header_identity);
 }
 eq("source audit order",[...D.source.raw.matchAll(/^#print axioms (.+)$/gm)].map(m=>m[1]),[...D.oldSource.raw.matchAll(/^#print axioms (.+)$/gm)].map(m=>m[1]));
 eq("driver audit order",[...D.driver.raw.matchAll(/^#print axioms (.+)$/gm)].map(m=>m[1]),A.ordered_audits);
 eq("unchanged mathematical contract",A.mathematical_contract,O.mathematical_contract);eq("unchanged private reuse",A.private_adapter_credit,O.private_adapter_credit);eq("unchanged Std28",A.standard_library_reuse,O.standard_library_reuse);eq("unchanged whole supplier sources",A.whole_supplier_sources,O.whole_supplier_sources);eq("unchanged finite phase table",A.finite_phase_grid,O.finite_phase_grid);
 eq("all42 contract rows",K.contracts.length,42);eq("all42 API contracts",A.direct_defining_contracts,K.contracts);
 for(const r of K.contracts){
  const o=OK.contracts.find(x=>x.qualified_name===r.qualified_name);
  const a=JSON.parse(JSON.stringify(r)),b=JSON.parse(JSON.stringify(o));delete a.current_qualification;delete b.current_qualification;
  eq("literal defining contract "+r.qualified_name,a,b);
  eq("contract current table "+r.qualified_name,r.current_qualification.document,D.providers.pin);
  const row=r.current_qualification.path.reduce((v,k)=>v[k],P);
  eq("contract exact source "+r.qualified_name,row.source,r.source);eq("contract exact module "+r.qualified_name,row.module,r.module);
 }
 eq("whole supplier list literal",K.whole_suppliers,OK.whole_suppliers);eq("contract private reuse literal",K.private_copy_credit,OK.private_copy_credit);
 eq("current109 authority",A.current_authority.qualified109,D.providers.pin);eq("current actual adoption",A.current_authority.native5_adoption,D.adoption.pin);eq("current1010 authority",A.current_authority.current1010,D.consumption.pin);eq("closure current authority",C.current_authority,A.current_authority);eq("qualification current authority",Q.current_closed_authority,A.current_authority);
 eq("graph module count",C.nodes.length,76);eq("graph complete counts",C.counts,{modules:76,qualified_providers:75,external_object_gaps:0,own_pending:1,edges:107});eq("graph old edges literal",C.edges,OC.edges);eq("graph topological modules literal",C.topological_order,OC.topological_order);
 const own=C.nodes.filter(n=>n.module===A.subject.module);eq("single own node",own.length,1);eq("own new source",own[0].source,D.source.pin);eq("own no object",own[0].object,null);eq("own only direct imports",own[0].imports,[...D.source.raw.matchAll(/^import (.+)$/gm)].map(m=>m[1]));
 for(const n of C.nodes.filter(n=>n.module!==A.subject.module)){
  const old=OC.nodes.find(x=>x.module===n.module),row=n.qualified_provider.path.reduce((v,k)=>v[k],P);
  eq("provider locator "+n.module,n.qualified_provider.document,D.providers.pin);eq("provider scope exact "+n.module,n.original_scope_row,row);eq("provider source exact "+n.module,n.source,row.source);eq("provider imported modules "+n.module,n.imports,row.imports);
  eq("provider inherited source/scope "+n.module,{source:n.source,scope:n.original_scope_row},{source:old.source,scope:old.original_scope_row});
 }
 eq("fresh source absent1010",L.excluded_source_ids.includes(D.source.pin.git_blob),false);eq("old source consumed1010",L.excluded_source_ids.includes(D.oldSource.pin.git_blob),true);
 eq("API whole source inverse",A.source_inverse,D.sourceInverse.pin);eq("API measured source inverse",A.current_native5_repair.source_inverse,D.sourceInverse.pin);eq("API measured metadata inverse",A.current_native5_repair.metadata_inverse,D.metadataInverse.pin);
 eq("native diagnostic",A.current_native5_repair.actual.diagnostic,D.stdout.pin);eq("native receipt",A.current_native5_repair.actual.receipt,D.receipt.pin);eq("native rejection",A.current_native5_repair.actual.qualified_rejection,D.qualified.pin);
 eq("current graph own eligibility pending",C.native_eligible,false);eq("current API native pending",A.native_eligible,false);eq("current source not admitted",AD.source_and_type_admissions.some(x=>x.source.git_blob===D.source.pin.git_blob),false);
 eq("qualification fresh source",Q.fresh_source,D.source.pin);eq("qualification graph",Q.source_graph,D.closure.pin);eq("qualification driver",Q.driver_unchanged,D.driver.pin);
 const map={declarations:["oldDeclarations","declarations"],types:["oldTypes","types"],closure:["oldClosure","closure"],qualification:["oldQualification","qualification"],contracts:["oldContracts","contracts"]};
 eq("five whole metadata documents",M.documents.map(x=>x.name),Object.keys(map));
 for(const r of M.documents){const [before,after]=map[r.name];eq("metadata before pin "+r.name,r.before,D[before].pin);eq("metadata after pin "+r.name,r.after,D[after].pin);eq("metadata whole before "+r.name,r.full_before_utf8,D[before].raw);eq("metadata whole after "+r.name,r.full_after_utf8,D[after].raw);}
 eq("counts",A.counts,{source_bytes:14812,driver_bytes:2464,declarations:9,public_types:2,audits:2,project_contracts:42,standard_contracts:28,source_modules:76});
 return {schema:"P196_NATIVE5_PARITY_INDEPENDENT_API_CHECKS_V1",comparisons:records.length,records,findings:records.filter(r=>!r.pass),execution:{native:0,Lean:0,source:0,driver:0,provider:0,observer:0,original_endpoints:0,refs:0}};
}

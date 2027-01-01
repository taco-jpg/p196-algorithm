function checkNineExtendible(I,H){
 const checks=[],findings=[];
 function ck(id,ok){checks.push({id,pass:!!ok});if(!ok)findings.push({id});}
 function pin(id,s,p){ck(id,H.equal(H.textPin(s),p));}
 function decl(id,r,s){ck(id+".slice",s.slice(r.source_start_utf16,r.source_end_utf16)===r.full_declaration);ck(id+".header",r.full_declaration.startsWith(r.full_header));pin(id+".header_pin",r.full_header,r.header_identity);pin(id+".body_pin",r.full_declaration,r.declaration_identity);ck(id+".byte_start",H.textPin(s.slice(0,r.source_start_utf16)).bytes===r.source_start_byte);ck(id+".byte_end",H.textPin(s.slice(0,r.source_end_utf16)).bytes===r.source_end_byte);}
 const own="P196.OriginalMotifNineExtendibleSignFlip",q=own+".nine_sign_change_has_preserving_successor";
 pin("source",I.source.raw,I.source.pin);pin("driver",I.driver.raw,I.driver.pin);
 ck("source.fresh",!I.current.excluded_source_ids.includes(I.source.pin.git_blob));
 ck("source.no_unproved_or_native_tactic",!/\b(sorry|admit|native_decide|run_tac|by_contra)\b/.test(I.source.raw));
 ck("source.exact_imports",H.equal([...I.source.raw.matchAll(/^import\s+([^\n]+)/gm)].map(x=>x[1]),["P196.OriginalMotifGeometricValue"]));
 ck("own.ten_declarations",I.declarations.declarations.length===10);
 ck("own.one_public_type",H.equal(I.declarations.declarations.filter(x=>!x.private).map(x=>x.qualified_name),[q]));
 ck("own.full_source",I.declarations.full_source_utf8===I.source.raw);
 for(const r of I.declarations.declarations){pin("own."+r.name+".source",I.source.raw,r.source);decl("own."+r.name,r,I.source.raw);}
 ck("source.audit",H.equal(I.source.raw.match(/^#print axioms .*$/gm),["#print axioms "+q]));
 ck("driver.audit",H.equal(I.driver.raw.match(/^#print axioms .*$/gm),["#print axioms "+q]));
 ck("driver.whole",I.types.full_driver_utf8===I.driver.raw);
 ck("types.one",I.types.types.length===1);
 const t=I.types.types[0],d=I.declarations.declarations.find(x=>x.qualified_name===q);
 ck("type.header",t.complete_source_type===d.full_header);
 ck("type.full_conclusion",t.complete_imported_type===d.full_header.replace(/^theorem nine_sign_change_has_preserving_successor\s*:\s*/,""));
 ck("type.driver_extent",I.driver.raw.slice(t.driver_start_utf16,t.driver_end_utf16)===t.complete_imported_example);
 ck("type.whole_example",t.complete_imported_example==="example : "+t.complete_imported_type+" :=\n  "+q);
 pin("type.pin",t.complete_imported_type,t.type_identity);pin("example.pin",t.complete_imported_example,t.example_identity);
 ck("type.audit_name",H.equal(I.types.ordered_axiom_audits,[q]));
 ck("type.two_full_edges",(t.complete_imported_type.match(/\bMotifEdge\b/g)||[]).length===2);
 ck("type.all_exponents",t.complete_imported_type.includes("∀ k : Nat,"));
 ck("type.exact_last_right_cap",t.complete_imported_type.includes("⟨[3,2], [9], [10], none⟩"));
 ck("type.no_return_or_actual196_premise",!/\bhReturn\b|\bhactual\b|\borbit\b/.test(t.complete_imported_type));
 ck("contracts.count",I.contracts.contracts.length===23);
 for(const s of I.contracts.whole_sources)pin("contract.whole."+s.module,s.full_source_utf8,s.source);
 for(const r of I.contracts.contracts){const s=I.contracts.whole_sources.find(x=>x.module===r.module);decl("contract."+r.qualified_name,r,s.full_source_utf8);ck("contract."+r.qualified_name+".source",H.equal(r.source,s.source));ck("contract."+r.qualified_name+".public",r.private===false&&!/^private\b/.test(r.full_header));ck("contract."+r.qualified_name+".qualification",H.equal(r.current_qualification,I.closure.nodes.find(x=>x.module===r.module).qualification));}
 ck("SDK.release",I.sdk.release==="Lean v4.19.0");ck("SDK.count",I.sdk.contracts.length===4);
 for(const s of I.sdk.whole_sources)pin("SDK.whole."+s.module,s.full_source_utf8,s.source);
 for(const r of I.sdk.contracts){const s=I.sdk.whole_sources.find(x=>x.module===r.module);decl("SDK."+r.qualified_name,r,s.full_source_utf8);}
 ck("closure.count",I.closure.nodes.length===15);ck("closure.root",I.closure.root===own);
 ck("closure.topology",H.equal(I.closure.topological_order,I.closure.nodes.map(x=>x.module)));
 ck("authority.count",I.providers.providers.length===163);
 for(const n of I.closure.nodes){pin("closure."+n.module+".source",n.full_source_utf8,n.source);const ims=[...n.full_source_utf8.matchAll(/^import\s+([^\n]+)/gm)].flatMap(x=>x[1].trim().split(/\s+/));ck("closure."+n.module+".imports",H.equal(ims,n.imports));for(const m of ims.filter(x=>x.startsWith("P196."))){ck("closure.edge."+n.module+"."+m,I.closure.edges.some(x=>x.from===n.module&&x.to===m));ck("closure.order."+n.module+"."+m,I.closure.topological_order.indexOf(m)<n.index);}if(n.module===own){ck("closure.own.pending",n.object===null&&n.status==="OWN_SOURCE_ONLY_UNCOMPILED");continue;}const i=I.providers.providers.findIndex(x=>x.module===n.module),r=I.providers.providers[i];ck("closure."+n.module+".locator",i>=0&&H.equal(n.qualification.path,["providers",i]));ck("closure."+n.module+".whole_provider",H.equal(n.qualification.complete_original_scope,r));ck("closure."+n.module+".object",H.equal(n.object,r.object));ck("closure."+n.module+".source_scope",H.equal(n.source,r.source));}
 for(const r of I.qualification.qualified_parent_rows){const i=I.providers.providers.findIndex(x=>x.module===r.module);ck("qualification."+r.module+".locator",H.equal(r.path,["providers",i]));ck("qualification."+r.module+".row",H.equal(r.complete_original_scope,I.providers.providers[i]));}
 ck("addition.two_files",I.addition.files.length===2);
 for(const r of I.addition.files){pin("addition."+r.path+".before",r.before_utf8,r.before);pin("addition."+r.path+".after",r.after_utf8,r.after);ck("addition."+r.path+".fresh",r.before_utf8==="");}
 ck("addition.source",I.addition.files[0].after_utf8===I.source.raw);ck("addition.driver",I.addition.files[1].after_utf8===I.driver.raw);
 ck("scope.no_execution",Object.values(I.work.execution).every(x=>x===0));
 return {schema:"P196_NINE_EXTENDIBLE_SIGN_FLIP_STATIC_CHECKS_V1",status:findings.length?"FINDINGS":"PASS",comparisons:checks.length,findings,checks,execution:{source:0,type:0,native:0,grid:0},limit:"Full text/type/declaration/qualified-source assembly only. Closed decide goals have not been evaluated by this author."};
}

function checkSaturatedAlternationFinalAPI(J,H){
 const checks=[],add=(name,pass)=>checks.push({name,pass:!!pass}),eq=(name,a,b)=>add(name,H.equal(a,b));
 const doc=J.documents,P=k=>JSON.parse(doc[k].raw),A=P("API"),D=P("declarations"),T=P("types"),C=P("contracts"),S=P("SDK"),G=P("closure"),Q=P("qualification"),R=P("reuse"),B=P("body_peer"),AC=P("author_checks"),U=P("SDK_supplement"),P229=P("providers229"),P233=P("providers233"),L=P("current1189");
 for(const [k,w] of Object.entries(doc))eq("whole."+k,H.textPin(w.raw),w.pin);
 eq("subject.module",A.subject.module,"P196.OriginalMotifSaturatedAlternation");
 eq("subject.source",A.subject.source,doc.source.pin);eq("subject.driver",A.subject.driver,doc.driver.pin);
 eq("alias.source",A.source,doc.source.pin);eq("alias.driver",A.driver,doc.driver.pin);eq("alias.module",A.module,A.subject.module);
 eq("API.complete_source",A.full_source_utf8,doc.source.raw);
 eq("API.declaration_packet",A.complete_declarations,doc.declarations.pin);eq("API.all_declarations",A.own_declarations,D.declarations);
 eq("API.type_packet",A.full_type_packet,doc.types.pin);eq("API.all_types",A.public_types,T.types);
 eq("API.complete_driver",A.complete_public_type_driver.full_driver_utf8,doc.driver.raw);
 eq("API.driver_pin",A.complete_public_type_driver.driver,doc.driver.pin);
 eq("API.driver_types",A.complete_public_type_driver.types,T.types);
 eq("API.driver_audits",A.complete_public_type_driver.ordered_audits,T.ordered_audits);
 eq("API.audits",A.ordered_axiom_audits,T.ordered_audits);
 const audits=raw=>[...raw.matchAll(/^#print axioms ([^\s]+)\s*$/gm)].map(m=>m[1]);
 eq("audits.source_commands",A.source_axiom_commands,audits(doc.source.raw).map(x=>"#print axioms "+x));
 eq("audits.driver_commands",A.driver_axiom_commands,audits(doc.driver.raw).map(x=>"#print axioms "+x));
 eq("audits.resolved_source",audits(doc.source.raw).map(x=>x.startsWith(A.namespace+".")?x:A.namespace+"."+x),T.ordered_audits);
 eq("audits.resolved_driver",audits(doc.driver.raw),T.ordered_audits);
 eq("types.seven",T.types.length,7);eq("own.sixteen",D.declarations.length,16);
 for(const t of T.types){
   const d=D.declarations.find(x=>x.name===t.name),tag="type."+t.name;
   add(tag+".public",!!d&&!d.private);eq(tag+".header",d.full_header,t.complete_source_type);
   eq(tag+".source",t.source,doc.source.pin);
   eq(tag+".header_slice",doc.source.raw.slice(t.source_start_utf16,t.source_end_utf16),t.complete_source_type);
   eq(tag+".header_byte_start",H.utf8(doc.source.raw.slice(0,t.source_start_utf16)).length,t.source_start_byte);
   eq(tag+".header_byte_end",H.utf8(doc.source.raw.slice(0,t.source_end_utf16)).length,t.source_end_byte);
   add(tag+".proof_delimiter",doc.source.raw.slice(t.source_end_utf16).startsWith(" := by"));
   eq(tag+".quantification",H.typeFromHeader(t.complete_source_type,t.name),t.complete_imported_type);
   eq(tag+".type_projection",t.declaration_quantified_type,t.complete_imported_type);
   eq(tag+".driver_slice",doc.driver.raw.slice(t.driver_start_utf16,t.driver_end_utf16),t.complete_imported_example);
   eq(tag+".driver_byte_start",H.utf8(doc.driver.raw.slice(0,t.driver_start_utf16)).length,t.driver_start_byte);
   eq(tag+".driver_byte_end",H.utf8(doc.driver.raw.slice(0,t.driver_end_utf16)).length,t.driver_end_byte);
   eq(tag+".header_identity",H.textPin(t.complete_source_type),t.source_type_identity);
   eq(tag+".type_identity",H.textPin(t.complete_imported_type),t.type_identity);
   eq(tag+".example_identity",H.textPin(t.complete_imported_example),t.example_identity);
   eq(tag+".audit",t.axiom_audit,t.qualified_name);
 }
 const lt=T.types.find(t=>t.name==="scalar_legal_prefix_overflow");
 eq("type.result_lets_preserved",(lt.complete_source_type.match(/\blet\b/g)||[]).length,2);
 add("type.result_not_truncated",lt.complete_imported_type.includes("overflowAt"));
 eq("API.contract_packet",A.used_defining_contracts.packet,doc.contracts.pin);
 eq("API.contract_rows",A.used_defining_contracts.contracts,C.contracts);
 eq("API.direct_contract_rows",A.direct_defining_contracts,C.contracts);
 eq("API.SDK_packet",A.standard_library_contracts.packet,doc.SDK.pin);
 eq("API.SDK_contracts",A.standard_library_contracts.contracts,S.contracts);
 eq("API.SDK_generated",A.standard_library_contracts.generated_declaration_bindings,S.generated_declaration_bindings);
 eq("API.SDK_release",A.standard_library_contracts.release,S.release);
 const verifyOwnerRows=(rows,owners,tag)=>{
   for(const o of owners)eq(tag+".owner."+o.module,H.textPin(o.full_source_utf8),o.source);
   for(let i=0;i<rows.length;i++){
     const r=rows[i],o=owners.find(x=>x.module===r.module&&H.equal(x.source,r.source));
     add(tag+"."+i+".owner",!!o);if(!o)continue;
     eq(tag+"."+i+".slice",o.full_source_utf8.slice(r.source_start_utf16,r.source_end_utf16).trim(),r.full_declaration.trim());
     eq(tag+"."+i+".byte_start",H.utf8(o.full_source_utf8.slice(0,r.source_start_utf16)).length,r.source_start_byte);
     eq(tag+"."+i+".byte_end",H.utf8(o.full_source_utf8.slice(0,r.source_end_utf16)).length,r.source_end_byte);
     eq(tag+"."+i+".header_identity",H.textPin(r.full_header),r.header_identity);
     eq(tag+"."+i+".declaration_identity",H.textPin(r.full_declaration),r.declaration_identity);
   }
 };
 verifyOwnerRows(C.contracts,C.whole_sources,"project");verifyOwnerRows(S.contracts,S.whole_sources,"SDK");
 for(const g of S.generated_declaration_bindings){
   const r=S.contracts[g.contract_index];
   add("SDK.generated."+g.name+".owner",!!r&&[r.name,r.qualified_name].includes(g.parent));
   eq("SDK.generated."+g.name+".source",r.source,g.source);
 }
 eq("SDK.supplement.subject_source",U.subject.source,doc.source.pin);eq("SDK.supplement.subject_API",U.subject.API,doc.API.pin);
 eq("SDK.supplement.subject_SDK",U.subject.SDK,doc.SDK.pin);
 add("SDK.supplement.preexisting_owner",S.whole_sources.some(o=>H.equal(o.source,U.contract.source)));
 add("SDK.supplement.locator_absent",!S.contracts.some(c=>c.qualified_name==="Eq.trans"));
 verifyOwnerRows([U.contract],S.whole_sources.filter(o=>H.equal(o.source,U.contract.source)),"SDK.supplement");
 eq("SDK.supplement.name",U.contract.qualified_name,"Eq.trans");
 add("SDK.supplement.actual_calls",doc.source.raw.includes(".symm.trans")&&doc.source.raw.includes("hvalue.trans"));
 eq("API.closure",A.dependency_closure,doc.closure.pin);eq("API.qualification",A.current_qualification,doc.qualification.pin);
 eq("API.historical_authority",A.current_authority,Q.authority);
 eq("closure.historical_authority",G.current_authority,Q.authority);
 eq("closure.pending_count",G.counts.pending,0);eq("closure.qualified_count",G.counts.qualified,6);
 eq("closure.nodes",G.nodes.length,7);eq("qualification.pending",Q.pending_imports,[]);eq("qualification.own",Q.own_native_qualification,false);
 eq("current233.count",P233.providers.length,233);eq("current1189.count",L.count,1189);
 add("current233.source_not_admitted",!P233.providers.some(r=>r.source?.git_blob===doc.source.pin.git_blob));
 add("current1189.source_unentered",!L.excluded_source_ids.includes(doc.source.pin.git_blob));
 for(const n of G.nodes){
   eq("closure."+n.module+".whole",H.textPin(n.full_source_utf8),n.source);
   eq("closure."+n.module+".imports",[...n.full_source_utf8.matchAll(/^import\s+([^\n]+)/gm)].flatMap(m=>m[1].trim().split(/\s+/)),n.imports);
   if(n.module===A.module){eq("closure.own.source",n.source,doc.source.pin);eq("closure.own.status",n.status,"SOURCE_ONLY_UNCOMPILED");continue;}
   const q=Q.qualified.find(x=>x.module===n.module),r=P233.providers[q.provider_index],old=P229.providers[q.provider_index];
   eq("current233."+n.module+".row_retained",r,old);
   eq("current233."+n.module+".closure_row",r,n.provider_row);
   eq("current233."+n.module+".source",r.source,n.source);
   eq("current233."+n.module+".object",r.object,n.object);
   eq("current233."+n.module+".qualified_object",r.object,q.object);
   eq("current233."+n.module+".provider_index",P233.providers.findIndex(x=>x.module===n.module),q.provider_index);
   eq("current233."+n.module+".API_parent",A.parents.find(x=>x.module===n.module)?.qualification,q);
 }
 const own=G.nodes.find(n=>n.module===A.module);
 eq("API.direct_imports",A.direct_parents.map(x=>x.module).sort(),own.imports.filter(x=>x.startsWith("P196.")).sort());
 eq("API.all_parent_count",A.parents.length,6);
 for(const edge of G.edges){
   const from=G.nodes.find(n=>n.module===edge.from),to=G.nodes.find(n=>n.module===edge.to);
   add("edge."+edge.from+"."+edge.to+".actual",!!from&&!!to&&from.imports.includes(to.module));
   eq("edge."+edge.from+"."+edge.to+".source",edge.source,to.source);
   add("edge."+edge.from+"."+edge.to+".topological",to.index<from.index);
 }
 eq("API.literal_reuse",A.literal_reuse,doc.reuse.pin);
 eq("reuse.subject",R.subject,doc.source.pin);eq("reuse.count",R.donors.length,1);
 for(const r of R.donors){
   eq("reuse.donor_pin",r.source,doc.donor.pin);
   add("reuse.donor_declaration",doc.donor.raw.includes(r.complete_defining_declaration));
   add("reuse.current_declaration",doc.source.raw.includes(r.current_declaration));
   eq("reuse.rename_only",r.current_declaration.replace("theorem "+r.current_name,"theorem "+r.qualified_name.split(".").pop()),r.complete_defining_declaration);
   const body=d=>d.slice(d.indexOf(" := by"));
   eq("reuse.body_literal",body(r.current_declaration),body(r.complete_defining_declaration));
   eq("reuse.body_identity_with_delimiter",H.textPin(body(r.current_declaration)),r.body_identity);
   eq("reuse.no_import",r.imported,false);
   add("reuse.outside_cone",!G.nodes.some(n=>n.module===r.module));
 }
 eq("retained.body_source",B.subject.source,doc.source.pin);eq("retained.body_driver",B.subject.driver,doc.driver.pin);
 eq("retained.body_checks",B.comparisons,162);eq("retained.body_findings",B.findings,[]);
 eq("retained.author_checks",AC.comparisons,1002);eq("retained.author_findings",AC.findings,[]);
 const DM=P("author_MAP"),DA=P("author_APPEND"),DR=P("delivery_readback"),entries=[...DM.entries,...DA.entries];
 eq("delivery.rows",entries.length,37);eq("delivery.report_MAP",DR.MAP,doc.author_MAP.pin);eq("delivery.report_APPEND",DR.APPEND,doc.author_APPEND.pin);
 eq("delivery.exact",DR.counts.exact,37);eq("delivery.mismatches",DR.counts.mismatches,0);
 for(const row of entries){
   const rr=DR.checks.find(x=>x.path===row.path);
   add("delivery."+row.path,!!rr&&rr.matched&&H.equal(rr.pin,{git_blob:row.git_blob,bytes:row.bytes,sha256:row.sha256}));
 }
 for(const k of ["native_invocations","source_compiler_invocations","imported_driver_invocations","grid_evaluations","original_endpoint_requests","ref_mutations"])eq("API.execution."+k,A[k],0);
 const findings=checks.filter(x=>!x.pass).map(x=>({check:x.name}));
 return {schema:"P196_FRONTIER_SATURATED_ALTERNATION_FINAL_API_CHECKS_V1",status:findings.length?"FAIL":"PASS",comparisons:checks.length,findings,checks,execution:{compiler:0,native:0,graph:0,original_endpoints:0,source_or_API_mutations:0}};
}

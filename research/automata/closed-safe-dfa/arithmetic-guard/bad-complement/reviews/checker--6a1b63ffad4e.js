function checkMeasuredCurrentBad(I,H){
 const checks=[]; const add=(name,ok)=>checks.push({name,ok:!!ok});
 const eq=(name,a,b)=>add(name,H.equal(a,b));
 const A=I.api,O=I.old_api,N=A.source_text,B=O.source_text;
 eq("old.source_identity",H.textPin(B),O.source);eq("new.source_identity",H.textPin(N),A.source);
 eq("inverse.old_identity",I.inverse.before,O.source);eq("inverse.new_identity",I.inverse.after,A.source);
 eq("inverse.old_full_text",I.inverse.before_text,B);eq("inverse.new_full_text",I.inverse.after_text,N);
 let f=B,r=N;
 for(const e of I.inverse.edits){eq(e.id+".unique_before",f.split(e.before).length,2);f=f.replace(e.before,e.after);}
 for(const e of [...I.inverse.edits].reverse()){eq(e.id+".unique_after",r.split(e.after).length,2);r=r.replace(e.after,e.before);}
 eq("inverse.forward",f,N);eq("inverse.reverse",r,B);eq("edit_count",I.inverse.edits.length,3);
 eq("imports",A.imports,O.imports);eq("options",A.options,O.options);
 eq("literal_imports",N.match(/^import .*$/gm),B.match(/^import .*$/gm));
 eq("literal_options",N.match(/^set_option .*$/gm),B.match(/^set_option .*$/gm));
 eq("audits.literal",N.match(/^#print axioms .*$/gm),B.match(/^#print axioms .*$/gm));
 eq("audits.qualified",A.ordered_audits,O.ordered_audits);eq("audits.count",A.ordered_audits.length,3);
 eq("declarations.count",A.own_declarations.length,25);eq("declarations.old_count",O.own_declarations.length,25);
 const changed=["eleven_accepts","noBadDFA_accepts","foldPrefix_head"];let other=0;
 for(let i=0;i<A.own_declarations.length;i++){
   const d=A.own_declarations[i],o=O.own_declarations[i],k=d.name;
   eq(k+".name",d.name,o.name);eq(k+".header",d.header,o.header);eq(k+".type",d.full_type,o.full_type);
   eq(k+".visibility",d.visibility,o.visibility);eq(k+".source",d.source,A.source);
   eq(k+".old_extent",B.slice(o.source_start_utf16,o.source_end_utf16),o.complete_declaration);
   eq(k+".new_extent",N.slice(d.source_start_utf16,d.source_end_utf16),d.complete_declaration);
   if(changed.includes(d.local_name))add(k+".changed_body",d.complete_declaration!==o.complete_declaration);
   else {eq(k+".literal_other_body",d.complete_declaration,o.complete_declaration);other++;}
 }
 eq("literal_other_bodies",other,22);eq("public.count",A.public_declarations.length,4);
 for(const d of A.public_declarations){
   const o=O.public_declarations.find(x=>x.name===d.name);eq(d.name+".public_type",d.full_type,o?.full_type);
   eq(d.name+".own_binding",d,A.own_declarations.find(x=>x.name===d.name));
 }
 eq("driver.literal_dictionary",A.driver,O.driver);eq("driver.full_text",I.driver,A.driver.source_text);
 eq("driver.identity",H.textPin(I.driver),A.driver.source);eq("driver.types",A.driver.public_type_count,4);
 eq("driver.audit_order",A.driver.ordered_audits,A.ordered_audits);
 add("no_unchecked_axiom_or_admission",!/^\s*(?:axiom|sorry|admit)\b/m.test(N));
 add("no_native_decide",!N.includes("native_decide"));
 eq("contracts.literal",A.direct_contracts,O.direct_contracts);eq("contracts.count",A.direct_contracts.length,18);
 eq("closure.modules",I.closure.modules.length,9);eq("closure.edges",I.closure.project_edges,I.old_closure.project_edges);
 eq("closure.topology",I.closure.topological_order,I.old_closure.topological_order);
 for(const m of I.closure.modules){
   eq(m.module+".full_source_pin",H.textPin(m.source_text),m.source);
   const o=I.old_closure.modules.find(x=>x.module===m.module);
   eq(m.module+".imports",m.imports,o.imports);
   if(m.module===A.module)eq("closure.own_exact_text",m.source_text,N);
   else {eq(m.module+".supplier_source",m.source,o.source);eq(m.module+".supplier_full_bytes",m.source_text,o.source_text);}
 }
 for(const d of A.direct_contracts){
   const m=I.closure.modules.find(x=>x.module===d.module);
   eq(d.name+".contract_source",d.source,m?.source);
   eq(d.name+".contract_extent",m?.source_text.slice(d.source_start_utf16,d.source_end_utf16),d.complete_declaration);
 }
 eq("authority.provider_count",I.authority.providers.length,8);
 for(const p of I.authority.providers){
   const c=I.cache.restored_rows.find(x=>x.module===p.module);
   eq(p.module+".current_source",p.source,c?.source);eq(p.module+".current_object",p.object,c?.object);
   eq(p.module+".full_cache_row",p.current_cache_row,c);eq(p.module+".no_provider_entry",c?.provider_compiler_invocations,0);
 }
 const receipt=I.batch.results[0].original;
 eq("measured.original_source",receipt.source,O.source);eq("measured.exit",receipt.exit_code,1);
 eq("measured.status",receipt.status,"REJECTED");eq("measured.invocations",receipt.original_invocations,1);
 eq("measured.no_adoptable_object",receipt.adoptable_object,false);
 eq("measured.stdout_bytes",H.textPin(I.stdout).bytes,receipt.stdout.bytes);
 eq("measured.stdout_sha256",H.textPin(I.stdout).sha256,receipt.stdout.sha256);
 eq("measured.api_receipt",A.measured_repair.original_receipt,receipt);
 eq("measured.authority_receipt",I.authority.original_subject,I.batch.results[0]);
 eq("measured.blocked_dependents",I.authority.blocked_dependents,I.batch.uninvoked);
 add("fresh_identity_absent_from_original_invoked_subjects",!I.batch.results.some(x=>x.source.git_blob===A.source.git_blob));
 for(const line of [195,225,269])add("measured.diagnostic_line."+line,I.stdout.includes(".lean:"+line+":"));
 eq("source_execution",A.source_execution,0);eq("provider_execution",A.provider_execution,0);
 return {schema:"P196_CURRENT_BAD_COMPLEMENT_MEASURED_REPAIR_STATIC_CHECKS_V1",comparisons:checks.length,failed:checks.filter(x=>!x.ok),checks};
}
function checkParityNative5(x,H){
 const rows=[];const ck=(id,ok)=>rows.push({id,ok:!!ok});const eq=(a,b)=>H.equal(a,b);
 const iv=x.inverse,r=iv.regions[0],rr=iv.inverse_regions[0];
 ck("source.before",eq(H.textPin(iv.full_before_utf8),iv.prior_source));ck("source.after",eq(H.textPin(x.source),iv.source));ck("one_region",iv.regions.length===1);
 ck("forward",iv.full_before_utf8.slice(0,r.start_utf16)+r.insert_utf8+iv.full_before_utf8.slice(r.start_utf16+r.delete_utf8.length)===x.source);
 ck("reverse",x.source.slice(0,rr.start_utf16)+rr.insert_utf8+x.source.slice(rr.start_utf16+rr.delete_utf8.length)===iv.full_before_utf8);
 ck("driver.literal",eq(H.textPin(x.driver),iv.unchanged_driver));
 ck("typed.h1",r.insert_utf8.includes("have h1 : actualStock q L c n p i ="));ck("typed.h2",r.insert_utf8.includes("have h2 : actualStock q L c n (p*2) i ="));
 ck("typed.before_unfold",r.insert_utf8.indexOf("have h2 :")<r.insert_utf8.indexOf("unfold actualStock"));
 ck("rewrite.h1",r.insert_utf8.includes("rw [hReturn] at h1"));ck("rewrite.h2",r.insert_utf8.includes("rw [hPhase2] at h2"));
 ck("declaration.count9",x.decls.declarations.length===9);
 for(let i=0;i<9;i++){const d=x.decls.declarations[i],old=x.old_decls.declarations[i];ck("decl."+i+".name",d.name===old.name);ck("decl."+i+".header",d.full_header===old.full_header);ck("decl."+i+".source",eq(d.source,iv.source));ck("decl."+i+".span",x.source.slice(d.source_start_utf16,d.source_end_utf16)===d.full_declaration);if(d.name!=="supplied_periodic_mass_midpoint")ck("decl."+i+".other_body_literal",d.full_declaration===old.full_declaration);}
 ck("types.count2",x.types.types.length===2);for(let i=0;i<2;i++){const t=x.types.types[i],old=x.old_types.types[i];ck("type."+i+".header",t.full_header===old.full_header);ck("type."+i+".example",t.full_example===old.full_example&&x.driver.includes(t.full_example));ck("type."+i+".source",eq(t.source,iv.source));ck("type."+i+".body_span",x.source.slice(t.source_start_utf16,t.source_end_utf16)===t.full_declaration);ck("type."+i+".declaration_owner",t.full_declaration===x.decls.declarations.find(d=>d.name===t.name).full_declaration);}
 ck("audits.literal",eq(x.types.ordered_audits,x.old_types.ordered_audits));ck("full_closure76",x.closure.nodes.length===76);ck("topology.literal",eq(x.closure.topological_order,x.old_closure.topological_order));ck("edges.literal",eq(x.closure.edges,x.old_closure.edges));
 for(let i=0;i<75;i++)ck("provider."+i+".full_row_literal",eq(x.closure.nodes[i],x.old_closure.nodes[i]));
 const own=x.closure.nodes[75];ck("own.fresh",eq(own.source,iv.source));ck("own.no_object",own.object===null);ck("own.imports_literal",eq(own.imports,x.old_closure.nodes[75].imports));
 ck("measured.old_source",eq(x.receipt.source,iv.prior_source));ck("measured.rejection",x.receipt.status==="REJECTED"&&!x.receipt.adoptable_object);ck("measured.qualified_reject",x.rejection.status==="REJECTED"&&!x.rejection.usable_fresh_object);
 ck("diagnostic.exact",eq(H.textPin(x.diagnostic),iv.original_diagnostic));ck("diagnostic.dependent_index",x.diagnostic.includes("iterate profileSuccessor (0 + p * 1) c"));
 ck("no_source_forbidden",!(/\b(?:sorry|admit|native_decide|unsafe|axiom)\b/.test(x.source)));ck("no_driver_forbidden",!(/\b(?:sorry|admit|native_decide|unsafe|axiom)\b/.test(x.driver)));
 const failed=rows.filter(r=>!r.ok);return {schema:"P196_NATIVE5_PARITY_REPAIR_STATIC_CHECKS_V1",status:failed.length?"FINDING":"PASS_SOURCE_ONLY",comparisons:rows.length,findings:failed,checks:rows,compiler_invocations:0};
}

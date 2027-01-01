function checkPortBalance(I,H){
 const rows=[]; const check=(name,ok)=>rows.push({name,ok:!!ok});
 const pin=(name,raw,p)=>check(name,H.equal(H.textPin(raw),p));
 pin("source identity",I.source,I.source_pin);pin("driver identity",I.driver,I.driver_pin);
 check("one exact direct import",I.source.match(/^import .+$/gm).join("\n")==="import P196.OriginalMotifCertificate");
 check("no unproved or external proof tokens",!(/\b(sorry|admit|axiom|native_decide|unsafe)\b/.test(I.source+"\n"+I.driver)));
 check("declaration counts",I.declarations.declarations.length===9&&I.types.types.length===8);
 for(const d of I.declarations.declarations){check("own extent "+d.name,I.source.slice(d.source_start_utf16,d.source_end_utf16)===d.full_declaration);pin("own header "+d.name,d.full_header,d.header_identity);pin("own declaration "+d.name,d.full_declaration,d.declaration_identity);}
 for(const t of I.types.types){const d=I.declarations.declarations.find(d=>d.name===t.name);check("type header "+t.name,d&&!d.private&&t.full_header===d.full_header);check("type body "+t.name,t.full_declaration===d.full_declaration);check("driver extent "+t.name,I.driver.slice(t.driver_start_utf16,t.driver_end_utf16)===t.full_imported_example);check("fully applied imported constant "+t.name,t.full_imported_example.endsWith("@"+t.qualified_name));pin("example digest "+t.name,t.full_imported_example,t.example_identity);}
 const audits=s=>[...s.matchAll(/^#print axioms (\S+)$/gm)].map(m=>m[1]);
 check("ordered source audits",H.equal(audits(I.source),I.types.ordered_qualified_audits));
 check("ordered driver audits",H.equal(audits(I.driver),I.types.ordered_qualified_audits));
 check("seven theorem audits",I.types.ordered_qualified_audits.length===7);
 const seen=new Set();for(const n of I.closure.nodes){pin("whole module "+n.module,n.full_source_utf8,n.source);check("module import projection "+n.module,H.equal(n.imports,[...n.full_source_utf8.matchAll(/^import (\S+)$/gm)].map(m=>m[1])));check("topological imports "+n.module,n.imports.every(m=>m==="Std"||seen.has(m)));seen.add(n.module);if(n.module!==I.closure.root){const r=I.actual.providers[n.qualification.provider_index];check("qualified source "+n.module,!!r&&r.module===n.module&&H.equal(r.source,n.source));check("qualified object "+n.module,!!r&&H.equal(r.object,n.object));check("whole qualified row "+n.module,H.equal(r,n.qualification.complete_provider_row));}}
 check("closure count 13 plus own",I.closure.nodes.length===14&&I.closure.counts.qualified_providers===13&&I.closure.counts.pending_parents===0);
 const reach=new Set();const visit=m=>{if(reach.has(m))return;reach.add(m);const n=I.closure.nodes.find(n=>n.module===m);n.imports.filter(x=>x!=="Std").forEach(visit)};visit(I.closure.root);check("whole import cone",reach.size===14);
 for(const [label,D] of [["project",I.contracts],["SDK",I.standard]]){for(const w of D.whole_sources)pin(label+" whole source "+w.source.git_blob,w.full_source_utf8,w.source);for(const c of D.contracts){const w=D.whole_sources.find(w=>w.source.git_blob===c.source.git_blob);check(label+" declaration extent "+c.qualified_name,!!w&&w.full_source_utf8.slice(c.source_start_utf16,c.source_end_utf16)===c.full_declaration);pin(label+" header "+c.qualified_name,c.full_header,c.header_identity);pin(label+" declaration "+c.qualified_name,c.full_declaration,c.declaration_identity);}}
 check("eight project contracts",I.contracts.contracts.length===8);
 check("eighteen SDK contracts",I.standard.contracts.length===18);
 check("literal accepted list sum donor",I.reuse.donor.full_declaration===I.reuse.recipient.full_declaration&&I.source.includes(I.reuse.donor.full_declaration));
 check("new source absent consumed IDs",!I.current.excluded_source_ids.includes(I.source_pin.git_blob));
 check("no pending provider objects",I.closure.nodes.slice(0,-1).every(n=>!!n.object)&&I.closure.nodes.at(-1).object===null);
 for(const r of I.addition.regions){pin("addition after "+r.name,r.after,r.after_identity);check("exact addition round trip "+r.name,r.before===""&&r.after===(r.name==="source"?I.source:I.driver));}
 check("nonconstant local example scope",I.source.includes("not a witness of a returning full MotifEdge cycle"));
 return {schema:"P196_BOUNDED_STATIC_CHECKS_V1",status:rows.every(r=>r.ok)?"PASS":"FAIL",comparisons:rows.length,failures:rows.filter(r=>!r.ok),checks:rows,execution:{lean:0,native:0,closed_example_evaluation:0,provider_replay:0,original_endpoints:0}};
}
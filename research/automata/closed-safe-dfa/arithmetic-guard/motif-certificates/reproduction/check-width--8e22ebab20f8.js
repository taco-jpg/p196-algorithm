function checkWidthBudget(I){
 const W=I.documents,J=k=>JSON.parse(W[k].raw),H=I.textPin,C=[],F=[];
 const eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b),pin=(a,b)=>!!a&&!!b&&a.git_blob===b.git_blob&&a.bytes===b.bytes&&a.sha256===b.sha256;
 const ck=(name,pass)=>{C.push({name,pass:!!pass});if(!pass)F.push({name});};
 for(const[k,w]of Object.entries(W))ck("whole input "+k,pin(H(w.raw),w.pin));
 const s=W.source.raw,d=W.driver.raw,D=J("declarations"),T=J("types"),K=J("contracts"),S=J("sdk"),G=J("closure"),P=J("actual121"),X=J("current1025"),R=J("reuse"),A=J("addition");
 const im=x=>[...x.matchAll(/^import\s+(\S+)\s*$/gm)].map(r=>r[1]),au=x=>[...x.matchAll(/^#print axioms\s+(\S+)\s*$/gm)].map(r=>r[1]);
 ck("eight declarations",D.declarations.length===8);ck("four public four private",D.declarations.filter(r=>r.private).length===4&&D.declarations.filter(r=>!r.private).length===4);
 for(const r of D.declarations){ck("own source owner "+r.name,pin(r.source,W.source.pin));ck("whole declaration slice "+r.name,s.slice(r.source_start_utf16,r.source_end_utf16)===r.full_declaration);ck("header identity "+r.name,pin(H(r.full_header),r.header_identity));ck("declaration identity "+r.name,pin(H(r.full_declaration),r.declaration_identity));}
 ck("four complete types",T.types.length===4);
 for(const r of T.types){const o=D.declarations.find(z=>z.name===r.name);
 ck("exact public type "+r.name,o?.full_header===r.full_header&&r.complete_source_type===r.full_header);
 ck("exact type owner "+r.name,pin(r.source,W.source.pin)&&pin(r.driver,W.driver.pin));
 ck("source declaration extent "+r.name,s.slice(r.source_declaration_start_utf16,r.source_declaration_end_utf16)===r.full_declaration);
 ck("complete quantified example "+r.name,r.full_imported_example.startsWith("example : ∀")&&r.full_imported_example.endsWith("@"+r.qualified_name));
 ck("driver example extent "+r.name,d.slice(r.driver_start_utf16,r.driver_end_utf16)===r.full_imported_example);
 ck("source audit "+r.name,r.source_axiom_command==="#print axioms "+r.qualified_name);
 ck("driver audit "+r.name,r.driver_axiom_command==="#print axioms "+r.qualified_name);}
 ck("four source names",eq(au(s),T.ordered_axiom_audits));ck("four driver names",eq(au(d),T.ordered_axiom_audits));
 ck("driver only own import",eq(im(d),[G.root]));
 ck("addition whole source",A.full_source_utf8===s);ck("addition whole driver",A.full_driver_utf8===d);
 ck("33 complete project contracts",K.contracts.length===33);ck("11 whole suppliers",K.whole_suppliers.length===11);
 for(let i=0;i<K.contracts.length;i++){const r=K.contracts[i],w=K.whole_suppliers.find(x=>x.module===r.module&&pin(x.source,r.source));
 ck("contract full extent "+i,!!w&&w.full_source_utf8.slice(r.source_start_utf16,r.source_end_utf16)===r.full_declaration);
 ck("contract header identity "+i,pin(H(r.full_header),r.header_identity));ck("contract body identity "+i,pin(H(r.full_declaration),r.declaration_identity));}
 for(const w of K.whole_suppliers)ck("whole supplier source "+w.module,pin(H(w.full_source_utf8),w.source));
 ck("13 SDK records",S.contracts.length===13);ck("six SDK sources",S.whole_sources.length===6);
 for(let i=0;i<S.contracts.length;i++){const r=S.contracts[i],w=S.whole_sources.find(x=>pin(x.source,r.source));ck("SDK exact source slice "+i,!!w&&w.full_source_utf8.slice(r.source_start_utf16,r.source_end_utf16)===r.full_declaration);ck("SDK declaration identity "+i,pin(H(r.full_declaration),r.declaration_identity));}
 for(const w of S.whole_sources)ck("SDK whole source "+w.module,pin(H(w.full_source_utf8),w.source));
 ck("two literal private adapters",R.rows.length===2);
 for(const r of R.rows){const own=s.slice(...r.local_span),w=K.whole_suppliers.find(x=>x.module===r.donor_module&&pin(x.source,r.donor_source));ck("literal donor full body "+r.local,!!w&&own===w.full_source_utf8.slice(...r.donor_span)&&own===r.full_declaration);}
 ck("current121 count",P.providers.length===121);ck("current1025 count",X.count===1025);
 ck("fresh Width unconsumed",!X.excluded_source_ids.includes(W.source.pin.git_blob));
 ck("28 modules",G.nodes.length===28);ck("26 qualified plus pending parent plus own",G.counts.qualified_project_providers===26&&G.counts.pending_parent_sources===1&&G.counts.own_uncompiled===1);
 for(const n of G.nodes){ck("whole graph source "+n.module,pin(H(n.full_source_utf8),n.source));ck("exact graph imports "+n.module,eq(im(n.full_source_utf8),n.imports));
 if(n.module===G.root){ck("own graph binding",pin(n.source,W.source.pin)&&pin(n.driver,W.driver.pin));}
 else if(n.module==="P196.OriginalMotif196PeriodBound"){const p=J("phase_peer");ck("fresh repaired Phase",pin(n.source,W.phase_source.pin)&&pin(n.API,W.phase_API.pin)&&n.object===null);ck("closed Phase source/type peer",p.findings.length===0&&pin(p.subject.source,n.source)&&pin(p.subject.API,n.API)&&pin(n.peer,W.phase_peer.pin));}
 else{const p=P.providers[n.qualification.path[1]];ck("current exact source object "+n.module,p?.module===n.module&&pin(p?.source,n.source)&&pin(p?.object,n.object)&&pin(n.qualification.document,W.actual121.pin));}}
 const ord=G.topological_order;
 for(const e of G.edges)ck("topological edge "+e.from+" → "+e.to,ord.indexOf(e.to)>=0&&ord.indexOf(e.to)<ord.indexOf(e.from));
 ck("current authority",pin(G.current_authority.qualified121,W.actual121.pin)&&pin(G.current_authority.current1025,W.current1025.pin));
 ck("tight returned potential explicit",s.includes("congrArg Prefix.a hreturn")&&s.includes("iterPairs_lower_potential q L t ha"));
 ck("same-row frame width retained",s.includes("certificate_iterPairs_frame C i k q L ha hentry t"));
 ck("existing terminal budget reused",s.includes("returning_cycle_terminal_budget t f e hreturn g x"));
 ck("exact finish and center retained",s.includes("(terminalExtra (C.edge (certificateState C i k j).1).finish"));
 ck("saturation theorem reused",s.includes("actual_saturated_prefix_return q L t ha hL hprefix"));
 return {schema:"P196_ORIGINAL_MOTIF_WIDTH_BUDGET_STATIC_CHECKS_V1",status:F.length?"FINDINGS":"PASS",comparisons:C.length,passed:C.length-F.length,findings:F,checks:C};
}

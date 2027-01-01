function checkContactForward(I,H){
 const checks=[],findings=[];const ok=(name,p)=>{checks.push({name,pass:!!p});if(!p)findings.push(name);};
 const S=I.source,D=I.driver,O=I.declarations,T=I.types,G=I.closure,C=I.contracts;
 ok("whole source pin",H.equal(H.textPin(S),I.sourcePin));ok("whole driver pin",H.equal(H.textPin(D),I.driverPin));
 ok("three complete public declarations",O.length===3&&T.length===3);
 for(const o of O){ok("whole declaration "+o.name,S.slice(o.source_start_utf16,o.source_end_utf16)===o.full_declaration);ok("header "+o.name,o.full_declaration.startsWith(o.full_header));ok("declaration identity "+o.name,H.equal(H.textPin(o.full_declaration),o.declaration_identity));ok("header identity "+o.name,H.equal(H.textPin(o.full_header),o.header_identity));ok("source ownership "+o.name,H.equal(o.source,I.sourcePin));}
 for(const t of T){const o=O.find(x=>x.qualified_name===t.qualified_name);ok("full public header "+t.qualified_name,!!o&&o.full_header===t.complete_source_header);ok("full public type "+t.qualified_name,!!o&&o.full_type===t.complete_source_type);ok("whole driver example "+t.qualified_name,D.slice(t.driver_example_start_utf16,t.driver_example_end_utf16)===t.complete_imported_example);ok("driver example identity "+t.qualified_name,H.equal(H.textPin(t.complete_imported_example),t.imported_example_identity));ok("unweakened explicit example "+t.qualified_name,!!o&&t.complete_imported_example===o.full_header.replace(/^theorem \S+/,"example")+" := by\n  exact "+o.qualified_name+" "+o.explicit_arguments.join(" "));}
 const audits=s=>[...s.matchAll(/^#print axioms (\S+)$/gm)].map(x=>x[1]);
 ok("all three source audits in order",H.equal(audits(S),O.map(x=>x.qualified_name)));ok("all three driver audits in order",H.equal(audits(D),O.map(x=>x.qualified_name)));
 ok("no custom axiom or proof bypass",!/(^|\n)\s*(?:axiom|constant)\s|\b(?:sorry|admit|native_decide)\b/.test(S+"\n"+D));
 for(const c of C.contracts){const raw=I.suppliers[c.source.git_blob];ok("supplier present "+c.qualified_name,typeof raw==="string");if(typeof raw==="string"){ok("supplier identity "+c.qualified_name,H.equal(H.textPin(raw),c.source));ok("complete defining contract "+c.qualified_name,raw.slice(c.source_start_utf16,c.source_end_utf16)===c.full_declaration);ok("contract header "+c.qualified_name,c.full_declaration.startsWith(c.full_header));ok("contract identity "+c.qualified_name,H.equal(H.textPin(c.full_declaration),c.declaration_identity));}}
 const order=new Map(G.topological_order.map((m,n)=>[m,n])),byName=new Map(G.modules.map(m=>[m.module,m]));ok("64 complete unique modules",G.modules.length===64&&order.size===64&&byName.size===64);
 for(const m of G.modules)for(const dep of m.imports)if(byName.has(dep))ok("topological "+dep+" -> "+m.module,order.get(dep)<order.get(m.module));
 ok("49 actual artifact rows",G.modules.filter(m=>m.object).length===49);ok("14 pending parents and new source",G.modules.filter(m=>!m.object).length===15);
 const current=byName.get("P196.CarrySwitchOriginalContactForward");ok("current own module",!!current&&H.equal(current.source,I.sourcePin));ok("current direct imports",!!current&&H.equal(current.imports,[...S.matchAll(/^import (\S+)$/gm)].map(x=>x[1])));
 ok("same fixed profile quantified before windows",O[2].full_header.indexOf("∃ profile")<O[2].full_header.indexOf("∀ H T Q S K"));ok("same actual endpoint future",S.includes("K ((n+t)+j)"));
 ok("public physical step reused",S.includes("have hNext := original_realizes_step_with_reserve"));
 ok("original contact selection reused once",S.split("original_cofinal_contact_candidate q L B threshold").length===2);
 ok("no greatest premise for contact Candidate",!S.includes("GreatestActual q L threshold (contactCandidate"));
 ok("unbounded reserve covers finite future",O[0].full_header.includes("(max K 1+2*S)")&&O[0].full_header.includes("∀ j, j≤S"));
 return{schema:"P196_CONTACT_FORWARD_AUTHOR_CHECKS_V1",status:findings.length?"FINDINGS_REVIEW_REQUIRED":"SOURCE_DRIVER_CONTRACT_GRAPH_STATIC_CLOSED",comparisons:checks.length,findings,checks,source_execution:0,imported_type_execution:0,proof_admissions:0};
}
function reviewContactStratum(I,H){
 const checks=[],findings=[];const ok=(name,value)=>{checks.push({name,pass:!!value});if(!value)findings.push(name);};
 const norm=s=>s.replace(/\s+/g," ").trim(),A=I.api,S=I.source,D=I.driver,C=I.contracts,G=I.closure;
 ok("whole source matches subject",H.equal(H.textPin(S),A.subject.source));ok("whole driver matches subject",H.equal(H.textPin(D),A.subject.driver));
 ok("whole embedded source exact",A.whole_source_utf8===S);ok("whole embedded driver exact",A.complete_public_type_driver.whole_utf8===D);
 ok("declaration count11",A.own_declarations.length===11);ok("public type count6",A.public_types.length===6);
 for(const d of A.own_declarations){
  ok("own source pin "+d.name,H.equal(d.source,A.subject.source));
  ok("own full span "+d.name,S.slice(d.source_start_utf16,d.source_end_utf16)===d.full_declaration);
  ok("own header prefix "+d.name,d.full_declaration.startsWith(d.full_header));
  ok("own header identity "+d.name,H.equal(H.textPin(d.full_header),d.header_identity));
  ok("own declaration identity "+d.name,H.equal(H.textPin(d.full_declaration),d.declaration_identity));
  const fromHeader=d.full_header.replace(/^(?:private\s+)?(?:noncomputable\s+)?(?:theorem|def)\s+\S+\s*/,"");
  ok("own complete type derives from header "+d.name,norm(fromHeader)===norm(d.full_type));
 }
 const publics=A.own_declarations.filter(d=>d.visibility==="public");
 ok("public order exact",H.equal(publics.map(d=>d.qualified_name),A.public_type_order));
 for(const t of A.public_types){const d=publics.find(d=>d.qualified_name===t.qualified_name),ex=t.complete_imported_example;
  ok("public own declaration "+t.qualified_name,!!d);if(!d)continue;
  ok("full public source header "+d.name,t.complete_source_header===d.full_header);
  ok("full public source type "+d.name,norm(t.complete_source_type)===norm(d.full_type));
  ok("literal full driver span "+d.name,D.slice(t.driver_example_start_utf16,t.driver_example_end_utf16)===ex);
  ok("driver example pin "+d.name,H.equal(H.textPin(ex),t.imported_example_identity));
  ok("full driver header "+d.name,norm(ex.slice(0,ex.indexOf(":= by")).replace(/^example\s*/,""))===norm(d.full_type));
  ok("explicit named theorem application "+d.name,norm(ex.slice(ex.indexOf(":= by")+5))===norm("exact "+t.qualified_name+" "+d.explicit_arguments.join(" ")));
 }
 const audits=raw=>[...raw.matchAll(/^#print axioms\s+(\S+)\s*$/gm)].map(x=>x[1]);
 ok("source three ordered named audits",H.equal(audits(S),A.ordered_audits)&&A.ordered_audits.length===3);
 ok("driver three ordered named audits",H.equal(audits(D),A.ordered_audits));
 ok("no admitted proof escapes in selected text",!/(^|\W)(sorry|admit|native_decide)(\W|$)/m.test(S)&&!/^\s*(axiom|unsafe|opaque|partial)\s/m.test(S));
 for(const c of C.contracts){const v=I.suppliers[c.source.git_blob];
  ok("supplier source "+c.qualified_name,!!v&&H.equal(H.textPin(v.raw),c.source));if(!v)continue;
  ok("supplier complete span "+c.qualified_name,v.raw.slice(c.source_start_utf16,c.source_end_utf16)===c.full_declaration);
  ok("supplier header prefix "+c.qualified_name,c.full_declaration.startsWith(c.full_header));
  ok("supplier header hash "+c.qualified_name,H.equal(H.textPin(c.full_header),c.header_identity));
  ok("supplier body hash "+c.qualified_name,H.equal(H.textPin(c.full_declaration),c.declaration_identity));
 }
 const std=C.standard_arithmetic_contract,v=I.suppliers[std.source.git_blob];
 ok("standard Int multiplication source",!!v&&H.equal(H.textPin(v.raw),std.source));
 ok("standard Int multiplication exact contract",!!v&&v.raw.slice(std.source_start_utf16,std.source_end_utf16)===std.full_declaration);
 const adapter=A.own_declarations.find(d=>d.name==="realizes_fits");
 ok("private adapter literal parent proof",I.approachSource.includes(adapter.full_declaration.trim()));
 const ms=new Map(G.modules.map(m=>[m.module,m])),order=new Map(G.topological_order.map((m,i)=>[m,i]));
 ok("complete62-module unique graph",G.modules.length===62&&ms.size===62&&order.size===62);
 for(const p of I.actual47){const m=ms.get(p.module);ok("actual qualified provider "+p.module,!!m&&H.equal(m.source,p.source)&&H.equal(m.object,p.object));}
 for(const p of I.parentTargets){const m=ms.get(p.module);ok("current pending parent "+p.module,!!m&&H.equal({git_blob:m.source.git_blob,bytes:m.source.bytes,sha256:m.source.sha256},p.source)&&!m.object&&H.equal(m.imports,p.imports)&&(m.source.name===undefined||m.source.name===p.module.split(".").pop()+".lean"));}
 const own=ms.get(A.subject.module);ok("own new source outside Guard30",!!own&&H.equal(own.source,A.subject.source)&&!own.object);
 ok("own direct imports exact",!!own&&H.equal(own.imports,S.split("\n").filter(s=>s.startsWith("import ")).map(s=>s.slice(7))));
 for(const m of G.modules)for(const dep of m.imports)if(ms.has(dep))ok("topological "+dep+" -> "+m.module,order.get(dep)<order.get(m.module));
 ok("actual29 no new provider credit",G.current_guard29_scope.reported_admission_count===0&&G.current_guard29_scope.qualified_provider_change_count===0);
 ok("fresh rank source current",G.current_guard29_scope.source0_current_repair.git_blob==="f4b1596b17e2677983caaaed175a114ad6d71314");
 ok("accepted extractor called exactly once",S.split("live_vector_profile (contactRank c r) R x hDown hLive").length===2);
 ok("endpoint-indexed vector",S.includes("fun m j => (contactStocks q L c r m).getD j.val 0"));
 ok("single actual endpoint decomposition",S.includes("∃ n t : Nat, K≤n ∧ m=n+t ∧"));
 return {schema:"P196_CONTACT_STRATUM_ROOT_CHECKS_V1",status:findings.length?"FINDINGS_REVIEW_REQUIRED":"CLOSED_STATIC_SOURCE_DRIVER_API_GRAPH",comparisons:checks.length,findings,checks,source_execution:0,provider_execution:0,original_endpoint_reads:0};
}
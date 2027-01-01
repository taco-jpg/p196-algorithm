function checkActualTailAlternative(T,H) {
 const A=JSON.parse(T.declarations),P=JSON.parse(T.public_types),C=JSON.parse(T.contracts),G=JSON.parse(T.graph),R=JSON.parse(T.root_graph);
 const ck=[],add=(name,pass)=>ck.push({name,pass:!!pass}),eq=(name,a,b)=>add(name,H.equal(a,b));
 const pin=x=>({git_blob:x.git_blob,bytes:x.bytes,sha256:x.sha256});
 eq("Whole source identity",H.textPin(T.source),A.source);eq("Whole driver identity",H.textPin(T.driver),P.driver);
 add("One declaration and one full type",A.declarations.length===1&&P.public_types.length===1&&P.ordered_audits.length===1);
 const d=A.declarations[0],p=P.public_types[0];
 eq("Literal complete declaration",T.source.slice(d.source_start_utf16,d.source_end_utf16),d.full_declaration);
 eq("Literal full public header",T.source.slice(d.source_header_start_utf16,d.source_header_end_utf16),d.full_header);
 eq("Literal complete imported example",T.driver.slice(p.driver_start_utf16,p.driver_end_utf16),p.full_imported_example);
 add("Source and imported header exact",p.full_imported_example.startsWith(d.full_header.replace("theorem "+d.name,"example")+" :="));
 eq("The public type is shared",p.full_type,d.full_type);
 eq("Exact source audit",[...T.source.matchAll(/^#print axioms (.+)$/gm)].map(x=>d.namespace+"."+x[1]),P.ordered_audits);
 eq("Exact imported audit",[...T.driver.matchAll(/^#print axioms (.+)$/gm)].map(x=>x[1]),P.ordered_audits);
 add("No proof placeholder",!/\b(sorry|admit)\b|^\s*axiom\b/m.test(T.source));
 const seen=new Set(),rows=new Map(G.modules.map(x=>[x.module,x]));
 for(const m of G.topological_order){const r=rows.get(m);add("Unique topological module "+m,!!r&&!seen.has(m));for(const im of r.imports)if(rows.has(im))add("Prior import "+m+" -> "+im,seen.has(im));seen.add(m);}
 eq("Closure cardinalities",G.counts,{modules:72,qualified_providers:54,pending_parent_sources:17,own_sources:1});
 for(const r of R.modules){const x=rows.get(r.module);eq("Literal current owner "+r.module,{source:x.source,object:x.object??null,imports:x.imports},{source:r.source,object:r.object??null,imports:r.imports});}
 const imports=[...T.source.matchAll(/^import (.+)$/gm)].map(x=>x[1]);
 eq("Exact four direct imports",rows.get(d.module).imports,imports);
 add("Exactly four direct theorem suppliers",imports.length===4);
 for(const c of C.contracts){const owner=rows.get(c.module),raw=T.owners[owner.source.git_blob];add("Full owner bytes "+c.qualified_name,typeof raw==="string"&&H.equal(H.textPin(raw),pin(owner.source)));eq("Current owner identity "+c.qualified_name,pin(c.source),pin(owner.source));eq("Literal full contract "+c.qualified_name,raw.slice(c.source_start_utf16,c.source_end_utf16),c.full_declaration);eq("Literal contract header "+c.qualified_name,raw.slice(c.source_header_start_utf16,c.source_header_end_utf16),c.full_header);eq("Contract declaration digest "+c.qualified_name,H.textPin(c.full_declaration),c.declaration_identity);}
 add("Thirty-two complete contracts",C.contracts.length===32);
 add("Actual tail fixed before windows",d.full_header.indexOf("∃ s : Nat, ∃ d : Candidate")<d.full_header.indexOf("∀ S T K"));
 add("Both alternatives share exact actual edges",d.full_header.includes("ActualEdge q L threshold (iterate profileSuccessor j d)"));
 add("True full-Candidate periodicity",d.full_header.includes("iterate profileSuccessor (a+p+j) d =\n          iterate profileSuccessor (a+j) d"));
 add("Exact original growth and bounds",d.full_header.includes("G = profileGrowthCount (iterate profileSuccessor a d) p")&&d.full_header.includes("0 < G ∧ G % 2 = 0 ∧ 2*G ≤ p ∧ p ≤ 4*G ∧ 4 ≤ p"));
 add("Strict actual maximal-mask branch",d.full_header.includes("MaximalProfile")&&d.full_header.includes("¬ Extends u")&&d.full_header.includes("candidateRank d <"));
 add("No contact or greatest premise",!d.full_header.includes("ContactWindow")&&!d.full_header.includes("GreatestActual"));
 add("Original admissibility and low-switch retained",d.full_header.includes("(ha : FoldedDecimal.Admissible L q)")&&d.full_header.includes("(hLow : ∀ t, threshold ≤ t →"));
 return{schema:"P196_ACTUAL_TAIL_ALTERNATIVE_STATIC_CHECKS_V1",status:"SOURCE_ONLY_STATIC_TEXT_AND_INTERFACE_CHECKS",comparisons:ck.length,findings:ck.filter(x=>!x.pass),checks:ck,execution:{lean:0,driver:0,source_or_provider:0,native:0}};
}
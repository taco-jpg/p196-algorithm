function validateTerminal16Source(a,v,c,H,J){
 const out=[],C=(n,p)=>out.push({name:n,pass:!!p}),eq=(x,y)=>J(x)===J(y),s=a.subject.full_text;
 const id=x=>({bytes:x.bytes,sha256:x.sha256,git_blob:x.git_blob});
 C("subject identity",eq(H.id(s),id(a.subject.identity)));
 C("accepted942",c.accepted_count===942);
 C("seven complete bodies",a.new_complete_declarations.length===7&&[...s.matchAll(/^theorem /gm)].length===7);
 C("seven exact audits",v.expected_audits.length===7&&eq(v.theorem_names,v.expected_audits));
 C("local audit order",eq([...s.matchAll(/^#print axioms (.+)$/gm)].map(m=>a.namespace+"."+m[1]),v.expected_audits));
 C("direct imports",eq([...s.matchAll(/^import (.+)$/gm)].map(m=>m[1]),v.imports));
 C("fixed options",["autoImplicit false","Elab.async false","maxRecDepth 10000","maxHeartbeats 4000000"].every(x=>s.includes("set_option "+x)));
 C("no unproved or native token",!/\b(sorry|admit|axiom|native_decide)\b/.test(s));
 C("no private route",!/\b(macro|mkIdent|mkPrivateNameCore)\b/.test(s));
 C("native pending status",a.status==="SOURCE_ONLY_NATIVE_PENDING"&&v.status===a.status);
 C("source authority matches inventory",eq(id(a.subject.identity),id(v.source)));
 C("nine defining providers",a.complete_project_sources.length===9&&a.accepted_joins.length===9);
 C("fifteen complete project captures",a.project_contracts.length===15);
 C("five complete standard owners",a.complete_standard_sources.length===5);
 C("twenty-one standard captures",a.standard_contracts.length===21);
 for(const p of a.complete_project_sources){
  C("complete project "+p.module,eq(H.id(p.full_text),id(p.identity)));
  const j=a.accepted_joins.find(x=>x.module===p.module),z=c.pairs[j.ordinal-1];
  C("accepted provider "+p.module,z.module===p.module&&z.source_sha256===p.identity.sha256&&eq(z.imports,j.imports)&&z.object_sha256===j.object_sha256);
 }
 for(const x of a.project_contracts){
  const p=a.complete_project_sources.find(p=>p.module===x.module);
  C("project capture "+x.name,p.full_text.slice(x.offset,x.offset+x.text.length)===x.text);
  C("public route "+x.name,!x.text.startsWith("private "));
 }
 for(const p of a.complete_standard_sources)C("complete Std "+p.path,eq(H.id(p.text),p.identity)&&p.ref==="6caaee842e9495688c1567e78c0e68dbb96942aa");
 for(const x of a.standard_contracts){const p=a.complete_standard_sources.find(p=>p.path===x.path);C("Std header "+x.name,p.text.slice(x.offset,x.offset+x.header.length)===x.header&&eq(p.identity,x.source));}
 for(const x of a.new_complete_declarations)C("new body "+x.name,s.slice(x.offset,x.offset+x.text.length)===x.text);
 const d=n=>a.new_complete_declarations.find(x=>x.name===n).text;
 C("same complete word in uniqueness",d("terminal16_state_unique").includes("(hB : Terminal16State U b) (hC : Terminal16State U c) : b=c"));
 C("empty equivalence fixed",d("terminal16_empty_iff").includes("Terminal16State [] b ↔ b=8"));
 C("built-in tail bound",d("terminal16_tail_bounded").includes("(hState : Terminal16State U b) :\n    bounded U.tail"));
 C("complete modulo word",d("terminal16_state_mod_eleven").includes("alternatingSum (U++[16]) % 11"));
 C("scan identity not bounded",!d("phase38_scan_alternating_mod_eleven").slice(0,d("phase38_scan_alternating_mod_eleven").indexOf(":= by")).includes("bounded"));
 C("natural source balance retained",a.project_contracts.find(x=>x.name==="Terminal16State").text.includes("p+i=b+exitCarry F.reverse 0"));
 C("modulo11 route",d("terminal16_state_unique").includes("b=c ∨ b+11=c ∨ c+11=b"));
 C("excess and deficit both used",["terminal16_deficit_reverse_zero_impossible","terminal16_excess_reverse_impossible"].every(x=>d("terminal16_eleven_apart_impossible").includes(x)));
 C("no truncated negative state",!s.includes("Terminal16State W 0"));
 C("signed applicability qualification",a.interface.signed_boundary.includes("Neither Cap B537 nor Env B354"));
 C("bounded search qualification",a.search_record.conclusion.includes("no exhaustive claim"));
 C("all execution counters zero",Object.values(a.actions).every(x=>x===0));
 return {schema:"p196-terminal-sixteen-state-uniqueness-static/v1",status:out.every(x=>x.pass)?"PASS":"FAIL",check_count:out.length,checks:out,actions:{source_text_checks:1,proof_executions:0,predicate_calls:0,inverse_queries:0,checker_calls:0,native_calls:0,original_evidence_calls:0,ref_actions:0}};
}

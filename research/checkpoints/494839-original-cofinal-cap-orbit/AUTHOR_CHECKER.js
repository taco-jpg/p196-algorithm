function verifyCofinalCap(I,H) {
 const checks=[];const ck=(label,ok)=>checks.push({label,ok:!!ok});
 const pin=(label,raw,p)=>ck(label,H.equal(H.textPin(raw),p));
 pin("whole subject source",I.source_raw,I.source);
 pin("whole imported driver",I.driver_raw,I.driver);
 ck("one exact parent import",JSON.stringify([...I.source_raw.matchAll(/^import (.+)$/gm)].map(m=>m[1]))===JSON.stringify(["P196.CarrySwitchOriginalPersistentCapOrbit"]));
 ck("ten complete declarations",I.declarations.length===10);
 ck("eight private definitions or proofs",I.declarations.filter(x=>x.visibility==="private").length===8);
 ck("two public theorem types",I.public_types.length===2);
 for(const d of I.declarations){
   ck("declaration extent "+d.name,I.source_raw.slice(d.source_start_utf16,d.source_end_utf16)===d.full_declaration);
   pin("header identity "+d.name,d.full_header,d.header_identity);
   pin("full declaration identity "+d.name,d.full_declaration,d.declaration_identity);
   ck("own source owner "+d.name,H.equal(d.source,I.source));
 }
 for(const t of I.public_types){
   const d=I.declarations[t.source_declaration_index],ex=t.complete_imported_example;
   ck("complete example extent "+t.name,I.driver_raw.slice(t.driver_example_start_utf16,t.driver_example_end_utf16)===ex);
   pin("example identity "+t.name,ex,t.imported_example_identity);
   ck("exact entire public type "+t.name,d.full_header.replace("theorem "+d.name,"example")===ex.slice(0,ex.lastIndexOf(":=")).trimEnd());
   ck("exact source header "+t.name,d.full_header===t.complete_source_header);
 }
 const names=I.public_types.map(x=>x.name),qualified=I.public_types.map(x=>x.qualified_name);
 ck("two exact source audits",JSON.stringify([...I.source_raw.matchAll(/^#print axioms (.+)$/gm)].map(m=>m[1]))===JSON.stringify(names));
 ck("two exact qualified imported audits",JSON.stringify([...I.driver_raw.matchAll(/^#print axioms (.+)$/gm)].map(m=>m[1]))===JSON.stringify(qualified));
 ck("no proof placeholder",!/(?:^|\s)(?:sorry|admit|axiom)\s/m.test(I.source_raw));
 const get=n=>I.declarations.find(x=>x.name===n);
 ck("literal credited finite-cap adapter",get("cluster_finite_run_cap").full_declaration===I.private_donor.full_declaration);
 ck("positive selector existence test",get("positiveCapReturnTime").full_declaration.includes("∃ s : Nat, 0<s ∧"));
 ck("selector fallback is one physical step",get("positiveCapReturnTime").full_declaration.includes("then Classical.choose h else 1"));
 ck("return map is an actual original iterate",get("positiveCapReturn").full_declaration.includes("iterate profileSuccessor (positiveCapReturnTime k v c) c"));
 ck("clock increments exact selected time",get("positiveCapClock").full_declaration.includes("positiveCapReturnTime k v (iterate (positiveCapReturn k v) s c)"));
 ck("public positive step for every G state",get("cofinal_cap_return_orbit").full_header.includes("(∀ c : Candidate, ∃ s : Nat, 0<s ∧"));
 ck("public strict accumulated times",get("cofinal_cap_return_orbit").full_header.includes("(∀ r s : Nat, r<s → times r<times s)"));
 ck("public exact original-iterate correspondence",get("cofinal_cap_return_orbit").full_header.includes("iterate G s (iterate profileSuccessor a d)=\n          iterate profileSuccessor (times s) d"));
 ck("cofinal hypothesis remains",get("actual_cofinal_cap_orbit_repeats").full_header.includes("(hReturns : ∀ K : Nat, ∃ j : Nat, K≤j ∧"));
 ck("stable rank remains",get("actual_cofinal_cap_orbit_repeats").full_header.includes("(hStable : ∀ j : Nat,"));
 ck("cap-family maximality remains",get("actual_cofinal_cap_orbit_repeats").full_header.includes("(hMaximal : ∀ u : Candidate, ActualProfile q L threshold u →"));
 ck("public cluster alternative used once",(get("actual_cofinal_cap_orbit_repeats").body.match(/actual_stable_orbit_cluster_alternative/g)||[]).length===1);
 ck("original period is positive clock difference",get("actual_cofinal_cap_orbit_repeats").body.includes("refine ⟨A,B'-A,by omega,?_⟩"));
 ck("strictness supplied for lifted period",get("actual_cofinal_cap_orbit_repeats").body.includes("have hAB : A<B' := hStrict b (b+p) (by omega)"));
 ck("no private injective-cluster invocation",!I.source_raw.includes("injective_cluster_rank_strict"));
 const pos=new Map(I.closure.modules.map((x,i)=>[x.module,i]));
 ck("47-module exact cone",I.closure.modules.length===47);
 ck("44 original qualified object rows",I.closure.modules.filter(x=>x.object).length===44);
 for(const x of I.closure.modules){
   for(const y of x.imports||[]){if(pos.has(y))ck("dependency order "+x.module+" <- "+y,pos.get(y)<pos.get(x.module));}
   if(x.object){const p=I.providers.find(p=>p.module===x.module);ck("source authority "+x.module,!!p&&H.equal(p.source,x.source));ck("object authority "+x.module,!!p&&H.equal(p.object,x.object));}
 }
 for(const c of I.contracts.contracts){
   pin("contract body "+c.qualified_name,c.full_declaration,c.declaration_identity);
   pin("contract header "+c.qualified_name,c.full_header,c.header_identity);
   const row=I.closure.modules[pos.get(c.module)];
   ck("contract current source "+c.qualified_name,!!row&&H.equal(row.source,c.source));
 }
 for(const [role,p,a] of [["PersistentCap",I.persistent_peer,I.persistent_API],["OrbitCluster",I.cluster_peer,I.cluster_API]]){
   ck("closed peer status "+role,p.status==="COMPLETE_SOURCE_AND_IMPORTED_TYPE_PEER_CLOSED_NATIVE_PENDING");
   ck("closed peer source "+role,H.equal(p.subject.source,a.subject.source));
   ck("closed peer driver "+role,H.equal(p.subject.driver,a.subject.driver));
 }
 ck("all addition files exact",I.addition.files.every(x=>x.before===null&&H.equal(H.textPin(x.whole_after_utf8),x.after)));
 return {schema:"P196_ORIGINAL_COFINAL_CAP_ORBIT_AUTHOR_CHECKS_V1",status:checks.every(x=>x.ok)?"STATIC_CHECKS_PASS_SOURCE_ONLY":"STATIC_CHECKS_HAVE_FINDINGS",comparisons:checks.length,findings:checks.filter(x=>!x.ok),checks,execution:"Pure text, type/contract, identity and graph checks. No Lean, source/type/provider/observer execution, original endpoint, archive or ref action."};
}

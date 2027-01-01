function verifyPersistentCap(I,H) {
 const checks=[];
 const check=(label,ok)=>{checks.push({label,ok:!!ok});};
 const pin=(label,raw,expected)=>check(label,H.equal(H.textPin(raw),expected));
 pin("own whole source identity",I.source_raw,I.source);
 pin("own whole driver identity",I.driver_raw,I.driver);
 check("exact two project imports",JSON.stringify([...I.source_raw.matchAll(/^import (.+)$/gm)].map(m=>m[1]))===JSON.stringify(I.imports));
 check("exact three declarations",I.declarations.length===3);
 check("one private local bridge",I.declarations.filter(x=>x.visibility==="private").length===1);
 check("two complete public examples",I.public_types.length===2);
 for(const d of I.declarations){
   check("declaration extent "+d.name,I.source_raw.slice(d.source_start_utf16,d.source_end_utf16)===d.full_declaration);
   pin("header identity "+d.name,d.full_header,d.header_identity);
   pin("declaration identity "+d.name,d.full_declaration,d.declaration_identity);
   check("source owner "+d.name,H.equal(d.source,I.source));
 }
 for(const t of I.public_types){
   check("driver extent "+t.name,I.driver_raw.slice(t.driver_example_start_utf16,t.driver_example_end_utf16)===t.complete_imported_example);
   pin("example identity "+t.name,t.complete_imported_example,t.imported_example_identity);
   check("source header "+t.name,t.complete_source_header===I.declarations[t.source_declaration_index].full_header);
 }
 const main=I.declarations.find(x=>x.name==="actual_persistent_cap_orbit_repeats");
 const ex=I.public_types.find(x=>x.name===main.name).complete_imported_example;
 check("entire theorem argument and conclusion type",main.full_header.replace(/^theorem actual_persistent_cap_orbit_repeats/,"example")===ex.slice(0,ex.lastIndexOf(":=")).trimEnd());
 check("definition example states exact body",I.public_types[0].complete_imported_example.includes("FiniteRunCap c k v = (∃ hk : k<c.1.1.length, c.2 ⟨k,hk⟩=some v)"));
 check("one source audit",JSON.stringify([...I.source_raw.matchAll(/^#print axioms (.+)$/gm)].map(m=>m[1]))===JSON.stringify(["actual_persistent_cap_orbit_repeats"]));
 check("one full qualified driver audit",JSON.stringify([...I.driver_raw.matchAll(/^#print axioms (.+)$/gm)].map(m=>m[1]))===JSON.stringify([I.namespace+".actual_persistent_cap_orbit_repeats"]));
 check("no admitted proof placeholder",!/(?:^|\s)(?:sorry|admit|axiom)\s/m.test(I.source_raw));
 check("explicit cap persistence remains",main.full_header.includes("(hCap : ∀ j : Nat, J≤j →"));
 check("explicit stable rank remains",main.full_header.includes("(hStable : ∀ j : Nat,"));
 check("explicit restricted maximality remains",main.full_header.includes("(hMaximal : ∀ u : Candidate, ActualProfile q L threshold u →"));
 check("exact physical successor",main.full_header.includes("iterate profileSuccessor"));
 check("one imported cluster-alternative application",(main.body.match(/actual_stable_orbit_cluster_alternative/g)||[]).length===1);
 check("no private parent endpoint invoked",!main.body.includes("injective_cluster_rank_strict"));
 const fix=I.namespace_inverse;
 check("namespace forward inverse",fix.whole_before_utf8.replace(fix.regions[0].old,fix.regions[0].new)===fix.whole_after_utf8);
 check("namespace reverse inverse",fix.whole_after_utf8.replace(fix.regions[0].new,fix.regions[0].old)===fix.whole_before_utf8);
 pin("namespace current source",fix.whole_after_utf8,I.source);
 check("all declaration bodies unchanged by namespace fix",fix.whole_before_utf8.slice(fix.whole_before_utf8.indexOf("def FiniteRunCap"))===fix.whole_after_utf8.slice(fix.whole_after_utf8.indexOf("def FiniteRunCap")));
 check("actualRuns exact namespace open",I.source_raw.includes("open N152CarrySeparation.CarrySwitchMaximalRuns (actualRuns actualLengths)"));
 const pos=new Map(I.closure.modules.map((x,i)=>[x.module,i]));
 check("46-module exact cone",I.closure.modules.length===46);
 check("44 qualified parents",I.closure.modules.filter(x=>x.object).length===44);
 for(const x of I.closure.modules){
   for(const y of x.imports||[]){if(pos.has(y))check("dependency precedes "+x.module+" <- "+y,pos.get(y)<pos.get(x.module));}
   if(x.object){
     const p=I.providers.find(p=>p.module===x.module);
     check("original source owner "+x.module,!!p&&H.equal(p.source,x.source));
     check("original object owner "+x.module,!!p&&H.equal(p.object,x.object));
   }
 }
 check("parent source full text",I.orbit_API.whole_source_utf8===I.orbit_source_raw);
 pin("parent source identity",I.orbit_source_raw,I.orbit_API.subject.source);
 check("parent full API own source",I.orbit_API.subject.source.git_blob==="37efd2b515e6243d90f721ab8eee121257520b52");
 for(const c of I.contracts.contracts){
   pin("complete contract declaration "+c.qualified_name,c.full_declaration,c.declaration_identity);
   pin("complete contract header "+c.qualified_name,c.full_header,c.header_identity);
   const row=I.closure.modules[pos.get(c.module)];
   check("contract current source owner "+c.qualified_name,!!row&&H.equal(row.source,c.source));
   if(c.module==="P196.CarrySwitchOriginalOrbitCluster")check("new parent source extent "+c.name,I.orbit_source_raw.slice(c.source_start_utf16,c.source_end_utf16)===c.full_declaration);
   if(c.name==="profileSuccessor")check("qualified physical source extent",I.physical_source_raw.slice(c.source_start_utf16,c.source_end_utf16)===c.full_declaration);
 }
 return {schema:"P196_ORIGINAL_PERSISTENT_CAP_ORBIT_AUTHOR_CHECKS_V1",status:checks.every(x=>x.ok)?"STATIC_CHECKS_PASS_SOURCE_ONLY":"STATIC_CHECKS_HAVE_FINDINGS",comparisons:checks.length,findings:checks.filter(x=>!x.ok),checks,execution:"Pure text/hash/metadata checks only. No Lean elaboration, compiler, provider, type, observer, endpoint, archive or ref operation."};
}

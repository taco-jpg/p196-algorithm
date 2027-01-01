function checkContactCandidate31(I,H) {
 const checks=[];const eq=(a,b)=>H.equal(a,b);const add=(name,pass)=>checks.push({name,pass:!!pass});
 add("whole source identity",eq(H.textPin(I.source),I.sourcePin));
 add("whole driver identity",eq(H.textPin(I.driver),I.driverPin));
 add("eighteen declarations",I.declarations.length===18);
 add("sixteen public declarations",I.declarations.filter(d=>d.visibility==="public").length===16);
 add("two private adapters",I.declarations.filter(d=>d.visibility==="private").length===2);
 for(const d of I.declarations){
  add(d.name+" full source span",I.source.slice(d.source_start_utf16,d.source_end_utf16)===d.full_declaration);
  add(d.name+" exact header prefix",d.full_declaration.startsWith(d.full_header+(d.definition_form==="equations"?"\n  |":" :=")));
  add(d.name+" complete declaration hash",eq(H.textPin(d.full_declaration),d.declaration_identity));
  add(d.name+" complete header hash",eq(H.textPin(d.full_header),d.header_identity));
  add(d.name+" current source",eq(d.source,I.sourcePin));
 }
 add("sixteen full public types",I.types.length===16);
 for(const t of I.types){
  const d=I.declarations.find(d=>d.name===t.declaration_name);
  const ex=d.full_header.replace(/^(?:noncomputable )?(?:def|theorem) [A-Za-z0-9_]+/,"example")+" := by\n  exact "+d.qualified_name+(d.explicit_arguments.length?" "+d.explicit_arguments.join(" "):"");
  add(t.declaration_name+" whole imported example",ex===t.complete_imported_example);
  add(t.declaration_name+" driver example span",I.driver.slice(t.driver_example_start_utf16,t.driver_example_end_utf16)===ex);
  add(t.declaration_name+" example hash",eq(H.textPin(ex),t.imported_example_identity));
  add(t.declaration_name+" full source type",t.complete_source_header===d.full_header&&t.complete_source_type===d.full_type);
  add(t.declaration_name+" exact source and driver",eq(t.source,I.sourcePin)&&eq(t.driver,I.driverPin));
 }
 add("own namespace opened by driver",I.driver.includes("open N152CarrySeparation.CarrySwitchOriginalContactCandidate\n"));
 const srcAudits=[...I.source.matchAll(/^#print axioms (.+)$/gm)].map(x=>x[1]);
 const drvAudits=[...I.driver.matchAll(/^#print axioms (.+)$/gm)].map(x=>x[1]);
 add("seven exact ordered source audits",I.audits.length===7&&eq(srcAudits,I.audits));
 add("same driver audit order",eq(drvAudits,I.audits));
 add("no bypass token",!/\b(?:sorry|admit|axiom|native_decide|unsafe)\b/.test(I.source));
 add("no generic extraction reproof/call",!I.source.includes("live_vector_profile"));
 add("literal inherited private geometry adapter",I.declarations.find(d=>d.name==="realizes_fits").full_declaration===I.parentDeclarations.find(d=>d.name==="realizes_fits").full_declaration);
 add("rank bound uses accepted monotonicity",I.declarations.find(d=>d.name==="stock_refinement_rank_le").full_declaration.includes("exact infiniteRank_mono"));
 const actual=I.declarations.find(d=>d.name==="cofinal_contact_candidate").full_declaration;
 add("actual profile obtained from original stratum",actual.includes("cofinal_contact_stratum q L threshold")&&actual.includes("have hActual"));
 add("same endpoint in actual realization",actual.includes("contactCandidate c r profile) K (n+t)"));
 const final=I.declarations.find(d=>d.name==="original_cofinal_contact_candidate").full_header;
 add("original admissibility retained",final.includes("(ha : FoldedDecimal.Admissible L q)"));
 add("original bounded support retained",final.includes("(hLow : ∀ u, threshold≤u →"));
 add("no desired candidate premise",!final.slice(0,final.indexOf(":\n    ∃ g")).includes("contactCandidate"));
 add("full witness and stock matches retained",final.includes("ContactWindow q L threshold c p i0 g r i v H Q n t")&&final.includes("contactStocks q L c r (n+t)"));
 const by=new Map(I.closure.modules.map(r=>[r.module,r]));
 const order=new Map(I.closure.topological_order.map((n,i)=>[n,i]));
 add("63 unique modules",by.size===63&&I.closure.modules.length===63&&order.size===63);
 add("49 prior artifacts",I.closure.modules.filter(r=>r.object).length===49);
 add("13 pending parents and own",I.closure.modules.filter(r=>!r.object).length===14);
 add("correct root",I.closure.root==="P196.CarrySwitchOriginalContactCandidate");
 for(const r of I.closure.modules){
  add(r.module+" dependency order",(r.imports||[]).every(n=>!by.has(n)||order.get(n)<order.get(r.module)));
  if(r.object){
   const p=I.providers.providers.find(p=>p.module===r.module);
   add(r.module+" exact original source/object",!!p&&eq(p.source,r.source)&&eq(p.object,r.object));
   add(r.module+" exact imports",!!p&&eq(p.imports,r.imports));
  }
 }
 add("own direct parent only",eq(by.get(I.closure.root).imports,["P196.CarrySwitchOriginalContactStratum"]));
 add("current rank source actually accepted",by.get("P196.CarrySwitchOriginalProfileSuccessor").source.git_blob==="f4b1596b17e2677983caaaed175a114ad6d71314"&&by.get("P196.CarrySwitchOriginalProfileSuccessor").object.git_blob==="ee2298f82f75ca2326d052a635c68b1dda9c906e");
 add("41 complete supplier contracts",I.contracts.contracts.length===41);
 for(const c of I.contracts.contracts){
  add(c.qualified_name+" exact owner",eq(by.get(c.module).source,c.source));
  add(c.qualified_name+" header hash",eq(H.textPin(c.full_header),c.header_identity));
  add(c.qualified_name+" defining hash",eq(H.textPin(c.full_declaration),c.declaration_identity));
  const inherited=I.parentContracts.find(x=>x.qualified_name===c.qualified_name);
  const own=I.parentDeclarations.find(x=>x.qualified_name===c.qualified_name);
  if(inherited)add(c.qualified_name+" literal inherited full contract",eq(inherited,c));
  else if(own)add(c.qualified_name+" literal parent defining declaration",own.full_header===c.full_header&&own.full_declaration===c.full_declaration&&eq(own.source,c.source));
  else add(c.qualified_name+" full source extent",I.newSupplierSources[c.source.git_blob].slice(c.source_start_utf16,c.source_end_utf16)===c.full_declaration);
 }
 add("whole preventive source inverse",I.inverse.before_utf8===I.oldSource&&I.inverse.after_utf8===I.source&&eq(I.inverse.before,H.textPin(I.oldSource))&&eq(I.inverse.after,I.sourcePin));
 add("unchanged complete driver",I.driver===I.oldDriver&&eq(I.inverse.unchanged_driver,I.driverPin));

 add("four exact preventive sites",I.inverse.regions.length===4);
 let forward=I.oldSource;
 for(const [i,r]of I.inverse.regions.entries()){
  add("region "+i+" exact old list",r.old_text==="[rank,mark,if_pos rfl]"&&r.new_text==="[rank,mark,if_pos rfl,ite_true]"&&forward.slice(r.before_offset_utf16,r.before_offset_utf16+r.old_text.length)===r.old_text);
  forward=forward.slice(0,r.before_offset_utf16)+r.new_text+forward.slice(r.before_offset_utf16+r.old_text.length);
 }
 add("whole forward equals current source",forward===I.source);
 for(const [i,r]of [...I.inverse.regions].reverse().entries()){
  add("reverse region "+i+" exact new list",forward.slice(r.before_offset_utf16,r.before_offset_utf16+r.new_text.length)===r.new_text);
  forward=forward.slice(0,r.before_offset_utf16)+r.old_text+forward.slice(r.before_offset_utf16+r.new_text.length);
 }
 add("whole reverse equals old source",forward===I.oldSource);
 const changed=[];
 for(const old of I.oldDeclarations){
  const d=I.declarations.find(x=>x.name===old.name);
  add(old.name+" original complete header preserved",d.full_header===old.full_header&&d.full_type===old.full_type&&eq(d.header_identity,old.header_identity));
  if(d.full_declaration!==old.full_declaration)changed.push(d.name);
  add(old.name+" only ite_true body change",d.full_declaration===old.full_declaration.replaceAll("[rank,mark,if_pos rfl]","[rank,mark,if_pos rfl,ite_true]"));
 }
 add("exact three proof bodies",eq(changed,["stock_slot_spec","refined_tag_slot","refined_tag_matches"]));
 for(const old of I.oldTypes){
  const t=I.types.find(x=>x.qualified_name===old.qualified_name);
  add(old.qualified_name+" reviewed full type literal",t.complete_source_header===old.complete_source_header&&t.complete_source_type===old.complete_source_type&&t.complete_imported_example===old.complete_imported_example&&eq(t.imported_example_identity,old.imported_example_identity)&&t.driver_example_start_utf16===old.driver_example_start_utf16&&t.driver_example_end_utf16===old.driver_example_end_utf16);
 }
 add("Root actual30 two admissions",I.adoption.source_and_type_admissions.length===2&&I.adoption.provider_count_after_admission===49);
 for(const [i,a]of I.adoption.source_and_type_admissions.entries()){
  const r=by.get(a.module);
  add(a.module+" actual whole source/object exact",eq(r.source,a.source)&&eq(r.object,a.object));
  add(a.module+" admission authority exact",eq(r.current_authority.document,I.adoptionPin)&&eq(r.current_authority.path,["source_and_type_admissions",i]));
  add(a.module+" exact admitted type scope",r.current_authority.source_types===a.public_types&&eq(r.current_authority.ordered_source_audits,a.ordered_source_audits));
 }
 for(const [i,u]of I.adoption.uninvoked.entries()){
  const r=by.get(u.module);
  add(u.module+" original30 uninvoked unchanged",eq(r.source,u.source)&&r.object===null&&eq(r.current_authority.path,["uninvoked",i]));
 }
 for(const m of ["P196.CarrySwitchStockLineage","P196.CarrySwitchOriginalProfileGrowth"]){
  const r=by.get(m),p=I.repairOwners[m];
  add(m+" current fresh repair",eq(r.source,p.source)&&eq(r.current_authority.API,p.API)&&r.object===null);
 }
 add("Stratum unchanged closed source",by.get("P196.CarrySwitchOriginalContactStratum").source.git_blob==="6fe2f84407e68f48c24c40171283d475fad41be4"&&eq(by.get("P196.CarrySwitchOriginalContactStratum").current_authority.distinct_peer,I.stratumPeerPin));
 add("Stratum current closure exact subset",eq(I.stratumClosure.modules,I.closure.modules.filter(r=>r.module!==I.closure.root))&&I.stratumClosure.modules.length===62);
 for(const c of I.contracts.contracts){
  const old=I.oldContracts.find(x=>x.qualified_name===c.qualified_name);
  add(c.qualified_name+" prior complete header and body literal",!!old&&c.full_header===old.full_header&&c.full_declaration===old.full_declaration);
 }
 return{schema:"P196_CONTACT_CANDIDATE_STATIC_CHECKS_V2",status:checks.every(c=>c.pass)?"PASS":"FINDINGS",comparisons:checks.length,findings:checks.filter(c=>!c.pass),checks,execution:{static_javascript_only:true,lean:0,providers:0,types:0,endpoints:0,refs:0}};
}

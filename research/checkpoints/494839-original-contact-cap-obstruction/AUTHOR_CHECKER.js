function checkContactCapObstruction(I,H) {
  const checks=[];
  function check(label,ok,details){checks.push({label,ok:!!ok,...(details?{details}: {})});}
  const eq=(a,b)=>H.equal(a,b);
  const norm=s=>s.replace(/N152CarrySeparation\.CarrySwitchOriginalPeriodicFamily\.ActualProfile/g,"ActualProfile").replace(/\s+/g," ").trim();
  const {source,driver,sourcePin,driverPin,types,contracts,closure,parentAPI,parentPeer,rootGraph}=I;
  check("source complete identity",eq(H.textPin(source),sourcePin));
  check("driver complete identity",eq(H.textPin(driver),driverPin));
  check("source only direct import",eq([...source.matchAll(/^import (.+)$/gm)].map(m=>m[1]),["P196.CarrySwitchOriginalContactCandidate"]));
  check("driver only direct import",eq([...driver.matchAll(/^import (.+)$/gm)].map(m=>m[1]),[I.module]));
  check("two complete public declarations",types.own_declarations.length===2);
  check("two complete imported examples",types.public_types.length===2);
  check("two ordered named audits",types.ordered_audits.length===2);
  check("no new private declaration",!/^private (?:theorem|def|noncomputable)/m.test(source));
  check("no proof placeholders",! /\b(?:sorry|admit|axiom|native_decide|unsafe)\b/.test(source.replace(/^#print axioms.*$/gm,"")));
  for(const [i,d] of types.own_declarations.entries()){
    check("declaration "+i+" full source slice",source.slice(d.source_start_utf16,d.source_end_utf16)===d.full_declaration);
    check("declaration "+i+" header slice",source.slice(d.source_header_start_utf16,d.source_header_end_utf16)===d.full_header);
    check("declaration "+i+" full identity",eq(H.textPin(d.full_declaration),d.declaration_identity));
    check("declaration "+i+" header identity",eq(H.textPin(d.full_header),d.header_identity));
    check("declaration "+i+" current source",eq(d.source,sourcePin));
    const t=types.public_types[i];
    check("type "+i+" header whole",t.complete_source_header===d.full_header);
    check("type "+i+" type whole",t.complete_source_type===d.full_type);
    check("type "+i+" example header exact",t.complete_imported_example.startsWith(d.full_header.replace("theorem "+d.name,"example")+" :="));
    check("type "+i+" example exact call",t.complete_imported_example.includes(d.qualified_name+"\n    "+d.explicit_arguments.join(" ")));
    check("type "+i+" example whole driver slice",driver.slice(t.driver_example_start_utf16,t.driver_example_end_utf16)===t.complete_imported_example);
    check("type "+i+" example identity",eq(H.textPin(t.complete_imported_example),t.imported_example_identity));
    check("type "+i+" audit order",types.ordered_audits[i]===d.qualified_name);
    check("type "+i+" driver audit literal",driver.includes("#print axioms "+d.qualified_name+"\n"));
    check("type "+i+" source audit literal",source.includes("#print axioms "+d.name+"\n"));
  }
  const old=parentAPI.own_declarations.find(d=>d.name==="cofinal_contact_candidate").full_header;
  const prefix=old.replace("theorem cofinal_contact_candidate","theorem cofinal_contact_refinement_excludes_backward_rows");
  check("cofinal output preserves complete parent statement",norm(types.own_declarations[1].full_header).startsWith(norm(prefix)+" ∧ ∀ s : Nat,"));
  check("public cofinal extraction called exactly once",(types.own_declarations[1].full_declaration.match(/:=\s*\n\s*cofinal_contact_candidate /g)||[]).length===1);
  check("same witness exact n,t retained",source.includes("refine ⟨n,t,hn,hWindow,hMatch,hReal,?_⟩"));
  check("same current slot public bridge",source.includes("contact_candidate_stock_slot c r profile ⟨i,hi⟩"));
  check("backward reserve3 selected from same window",source.includes("rcases hBack s hsQ with ⟨_,_,_,hEarlier,_,_⟩"));
  check("finite tag exact value",source.includes("rw [hFinite,hTag] at hAt"));
  check("same original full-run getD",source.includes("change 3≤((actualRuns q L (n+(t-p*s))).getD k.val (0,0)).2 at hLarge")&&source.includes("change ((actualRuns q L (n+(t-p*s))).getD k.val (0,0)).2=v.toNat at hAt"));
  check("arbitrary target reserve retained",types.own_declarations[1].full_header.includes("∀ R : Nat,"));
  check("parent source exact",eq(H.textPin(parentAPI.whole_source_utf8),parentAPI.subject.source));
  check("parent peer source exact",eq(parentPeer.subject.source,parentAPI.subject.source));
  check("parent peer driver exact",eq(parentPeer.subject.driver,parentAPI.subject.driver));
  check("parent peer API exact",eq(parentPeer.subject.api,I.parentAPIPin));
  check("parent peer closed exact scope",parentPeer.status==="CLOSED_SOURCE_DRIVER_FULL_API_REVIEW_NATIVE_PENDING");
  const rootBy=new Map(rootGraph.modules.map(m=>[m.module,m]));
  const by=new Map(closure.modules.map((m,i)=>[m.module,{m,i}]));
  check("closure module uniqueness",by.size===closure.modules.length);
  check("closure64",closure.modules.length===64);
  check("qualified56",closure.modules.filter(m=>m.object).length===56);
  check("pending parents7",closure.modules.filter(m=>!m.object&&m.module!==I.module).length===7);
  check("topological array exact",eq(closure.topological_order,closure.modules.map(m=>m.module)));
  for(const [i,m] of closure.modules.entries()){
    if(m.module===I.module){
      check("own module source exact",eq(m.source,sourcePin));
      check("own module no object",m.object===null);
    }else{
      check("owner "+m.module+" complete row literal",eq(m,rootBy.get(m.module)));
    }
    for(const imp of m.imports||[]){
      if(by.has(imp))check("dependency "+m.module+" <- "+imp,by.get(imp).i<i);
      else check("standard import "+imp,!imp.startsWith("P196."));
    }
  }
  check("33 complete defining contracts",contracts.contracts.length===33);
  for(const [i,c] of contracts.contracts.entries()){
    const owner=by.get(c.module);
    check("contract "+i+" exact current owner",!!owner&&eq(c.source,owner.m.source));
    check("contract "+i+" complete declaration identity",eq(H.textPin(c.full_declaration),c.declaration_identity));
    check("contract "+i+" complete header identity",eq(H.textPin(c.full_header),c.header_identity));
    check("contract "+i+" explicit owner locator",eq(c.current_owner_locator.path,["modules",owner.i]));
    const raw=I.checkedCurrentOwnerTexts[c.module];
    if(raw){
      check("contract "+i+" checked source owner text",eq(H.textPin(raw),c.source));
      check("contract "+i+" exact current source extent",raw.slice(c.source_start_utf16,c.source_end_utf16)===c.full_declaration);
    }else{
      const p=c.literal_contract_provenance;
      const donor=p.path[0]==="contracts"?I.parentContracts.contracts[p.path[1]]:parentAPI.own_declarations[p.path[1]];
      check("contract "+i+" literal closed donor body",donor.full_declaration===c.full_declaration);
      check("contract "+i+" unchanged owner identity",eq(donor.source,c.source));
    }
  }
  check("whole source addition reconstructs",I.inverse.files[0].before===null&&I.inverse.files[0].after.whole_utf8===source&&eq(I.inverse.files[0].after.pin,sourcePin));
  check("whole driver addition reconstructs",I.inverse.files[1].before===null&&I.inverse.files[1].after.whole_utf8===driver&&eq(I.inverse.files[1].after.pin,driverPin));
  return {schema:"P196_ORIGINAL_CONTACT_CAP_OBSTRUCTION_AUTHOR_CHECKS_V1",status:checks.every(c=>c.ok)?"PASS_STATIC_ONLY":"FINDINGS",comparison_count:checks.length,findings:checks.filter(c=>!c.ok),checks,execution:{Lean:0,compiler:0,provider:0,type:0,actual_observer:0,original_endpoints:0,refs:0}};
}

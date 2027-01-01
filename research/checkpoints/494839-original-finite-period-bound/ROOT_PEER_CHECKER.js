function checkFinitePeriodBoundPeer(){
 const H=new Function("tools","store","load",load("io_raw")+";return H;")(tools,store,load)(),a=load("native3_bound_api"),s=a.whole_source_utf8,d=a.complete_public_type_driver.whole_utf8,sup=load("bound_peer_suppliers"),std=load("bound_peer_std"),checks=[];
 const check=(label,ok)=>checks.push({label,pass:!!ok});
 check("complete source pin",H.equal(H.textPin(s),a.subject.source));
 check("complete driver pin",H.equal(H.textPin(d),a.subject.driver));
 check("three full public types",a.public_types.length===3);
 check("two ordered audits",a.ordered_audits.length===2);
 check("four complete own declarations",a.own_declarations.length===4);
 check("maximalRunLength noncomputable",s.includes("noncomputable def maximalRunLength"));
 check("driver noncomputable section",d.includes("noncomputable section\n")&&d.includes("\nend\n\nend "));
 for(const x of a.own_declarations){
  check("own locator "+x.name,s.slice(x.start_utf16,x.end_utf16)===x.complete_declaration);
  check("own header "+x.name,x.complete_declaration.startsWith(x.complete_header));
  check("own declaration pin "+x.name,H.equal(H.textPin(x.complete_declaration),x.declaration_identity));
  check("own header pin "+x.name,H.equal(H.textPin(x.complete_header),x.header_identity));
 }
 for(const x of a.public_types){
  check("full driver example "+x.name,d.slice(x.driver_start_utf16,x.driver_end_utf16)===x.full_example);
  check("full example pin "+x.name,H.equal(H.textPin(x.full_example),x.example_identity));
  check("full source declaration "+x.name,s.slice(x.source_start_utf16,x.source_end_utf16).startsWith(x.complete_header));
  check("public qualified target "+x.name,x.full_example.includes(x.qualified_name));
  check("public type record "+x.name,x.full_type===x.complete_type&&x.full_imported_example===x.full_example);
 }
 const srcAudit=[...s.matchAll(/^#print axioms\s+(\S+)/gm)].map(x=>x[1].includes(".")?x[1]:a.subject.namespace+"."+x[1]),drvAudit=[...d.matchAll(/^#print axioms\s+(\S+)/gm)].map(x=>x[1]);
 check("source audits exact",H.equal(srcAudit,a.ordered_audits));check("driver audits exact",H.equal(drvAudit,a.ordered_audits));
 check("no forbidden proof constructs",!/\b(?:sorry|admit|native_decide)\b|^\s*(?:axiom|constant)\b/m.test(s+d));
 check("single original ShortRun import",H.equal([...s.matchAll(/^import\s+(\S+)/gm)].map(x=>x[1]),["P196.CarrySwitchOriginalShortRunObstruction"]));
 for(const x of sup.whole_suppliers)check("whole supplier identity "+x.module,H.equal(H.textPin(x.complete_source_utf8),x.source));
 for(const x of a.direct_defining_contracts){
  const body=sup.whole_suppliers.find(y=>y.source.git_blob===x.source.git_blob);
  check("supplier locator "+x.qualified_name,!!body&&body.complete_source_utf8.slice(x.source_start_utf16,x.source_end_utf16)===x.full_declaration);
  check("supplier header "+x.qualified_name,x.full_declaration.startsWith(x.full_header));
  check("supplier declaration pin "+x.qualified_name,H.equal(H.textPin(x.full_declaration),x.declaration_identity));
  check("supplier header pin "+x.qualified_name,H.equal(H.textPin(x.full_header),x.header_identity));
 }
 for(const x of std.whole_sources)check("Lean4.19 whole Std "+x.url,H.equal(H.textPin(x.complete_source_utf8),x.source));
 for(const x of std.contracts){
  const body=std.whole_sources.find(y=>y.source.git_blob===x.source.git_blob);
  check("Lean4.19 locator "+x.qualified_name,!!body&&body.complete_source_utf8.slice(x.source_start_utf16,x.source_end_utf16)===x.full_declaration);
  check("Lean4.19 declaration pin "+x.qualified_name,H.equal(H.textPin(x.full_declaration),x.declaration_identity));
  check("Lean4.19 header pin "+x.qualified_name,H.equal(H.textPin(x.full_header),x.header_identity));
 }
 check("same row n in reserve extraction",s.includes("hStart.2 i")&&s.includes("have h := congrArg List.length hStart.1.2.1")&&s.includes("i : Fin (actualRuns q L n).length"));
 check("full reserve bound",s.includes("2*p+3≤maximalRunLength q L n"));
 check("exact floor bound",s.includes("p≤(maximalRunLength q L n-3)/2"));
 check("no ActualProfile or uniformLow premise",!a.public_types.some(x=>/ActualProfile|uniformLow|MinorityBound|hLow/.test(x.complete_type)));
 check("fresh source unconsumed",!load("native2_current1000").excluded_source_ids.includes(a.subject.source.git_blob));
 const overlay=load("native3_short_overlay");
 check("current overlay pins retained",JSON.stringify(overlay).includes(load("native2_actual94_pin").git_blob)&&JSON.stringify(overlay).includes(load("native2_current1000_pin").git_blob)&&JSON.stringify(overlay).includes(a.subject.source.git_blob)&&JSON.stringify(overlay).includes("9ae3a56be97c1773694f2891afa4feb51ef83fdb"));
 return {schema:"P196_FINITE_PERIOD_BOUND_ROOT_STATIC_PEER_CHECKS_V1",subject:{...a.subject,API:load("native3_bound_api_pin")},checks,comparison_count:checks.length,findings:checks.filter(x=>!x.pass),scope:"Complete source/driver, exact defining-source locators, official Lean4.19 Std contracts, and current-parent overlay. Static review only; no native compilation asserted."};
}
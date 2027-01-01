function reviewOriginalModNinePhase(input) {
  const H = input.textPin, checks = [], failures = [];
  function check(name, pass) { const row = {name, pass:!!pass}; checks.push(row); if(!pass) failures.push(row); }
  const same=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
  const pin=(a,b)=>!!a&&!!b&&a.git_blob===b.git_blob&&a.bytes===b.bytes&&a.sha256===b.sha256;
  const imports=s=>[...s.matchAll(/^import\s+(\S+)\s*$/gm)].map(m=>m[1]);
  const audits=s=>[...s.matchAll(/^#print axioms\s+(\S+)\s*$/gm)].map(m=>m[1]);
  const {source,driver,api,decl,types,contracts,sdk,closure,addition,reuse,actual116,donorParity,donorMask}=input;
  const sourcePin=H(source),driverPin=H(driver),byProvider=new Map(actual116.providers.map((x,i)=>[x.module,{...x,table_index:i}]));
  check("exact subject source",pin(api.subject.source,sourcePin));
  check("exact subject driver",pin(api.subject.driver,driverPin));
  check("API whole source",api.whole_source_utf8===source);
  check("API whole imported driver",api.complete_public_type_driver.whole_utf8===driver);
  check("single direct import",same(imports(source),["P196.Direct196Overflow.MaskPopulation"]));
  check("driver imports current source",same(imports(driver),["P196.OriginalModNinePhase"]));
  check("two source audits",same(audits(source),api.public_type_order)&&audits(source).length===2);
  check("two driver audits",same(audits(driver),api.public_type_order)&&audits(driver).length===2);
  check("exact API audit order",same(api.ordered_audits,api.public_type_order));
  check("three own declarations",decl.declarations.length===3&&api.own_declarations.length===3);
  check("two complete public types",types.types.length===2&&api.public_types.length===2);
  for(const r of decl.declarations){
    check(r.name+" source span",source.slice(r.source_start_utf16,r.source_end_utf16)===r.full_declaration);
    check(r.name+" header identity",pin(H(r.full_header),r.header_identity));
    check(r.name+" declaration identity",pin(H(r.full_declaration),r.declaration_identity));
    check(r.name+" header inclusion",r.full_declaration.startsWith(r.full_header));
    check(r.name+" source owner",pin(r.source,sourcePin));
    const ar=api.own_declarations.find(x=>x.name===r.name);
    check(r.name+" API literal declaration",ar?.full_declaration===r.full_declaration&&ar?.full_header===r.full_header);
  }
  for(const r of types.types){
    const own=decl.declarations.find(x=>x.name===r.source_declaration_name);
    check(r.name+" complete source type",own?.full_header===r.full_header&&own?.full_declaration===r.full_declaration);
    check(r.name+" source owner",pin(r.source,sourcePin));
    check(r.name+" driver owner",pin(r.driver,driverPin));
    check(r.name+" driver exact example",driver.slice(r.driver_start_utf16,r.driver_end_utf16)===r.full_imported_example);
    check(r.name+" example identity",pin(H(r.full_imported_example),r.example_identity));
    check(r.name+" whole quantified example",r.full_imported_example.startsWith("example : ∀")&&r.full_imported_example.endsWith("@"+r.qualified_name));
    const ar=api.public_types.find(x=>x.name===r.name);
    check(r.name+" API complete example",ar?.full_imported_example===r.full_imported_example);
  }
  const ownMid=decl.declarations.find(x=>x.name==="phase_midpoint_even");
  const ownStep=decl.declarations.find(x=>x.name==="phase_step");
  check("midpoint exact accepted body",ownMid.full_declaration===input.literalMidpoint.replace(/^private /,""));
  check("phase-step exact accepted declaration",ownStep.full_declaration===input.literalStep);
  const ov=decl.declarations.find(x=>x.name==="orbit_value_phase");
  check("orbit-value exact natural residue conclusion",ov.full_header.includes("Lychrel196.orbit 196 n % 9 = phase n"));
  check("orbit-value original induction",ov.full_declaration.includes("induction n with")&&ov.full_declaration.includes("rw [step_mod9, phase_step]"));
  check("no profile or recurrence assumption",api.public_types.every(x=>!/(ActualProfile|GreatestActual|Low|Candidate|MotifDynamics)/.test(x.full_header)));
  for(const w of contracts.whole_sources)check(w.module+" complete supplier identity",pin(H(w.full_source_utf8),w.source));
  for(const r of contracts.contracts){
    const w=contracts.whole_sources.find(x=>x.source.git_blob===r.source.git_blob);
    check(r.qualified_name+" owner present",!!w);
    check(r.qualified_name+" complete source span",!!w&&w.full_source_utf8.slice(r.source_start_utf16,r.source_end_utf16)===r.full_declaration);
    check(r.qualified_name+" header exact",r.full_declaration.startsWith(r.full_header)&&pin(H(r.full_header),r.header_identity));
    check(r.qualified_name+" declaration identity",pin(H(r.full_declaration),r.declaration_identity));
    const pr=byProvider.get(r.module);
    check(r.qualified_name+" actual116 source owner",!!pr&&pin(pr.source,r.source));
    check(r.qualified_name+" actual116 locator",r.current_qualification.provider_index===pr?.table_index);
    check(r.qualified_name+" API contract literal",api.direct_defining_contracts.find(x=>x.qualified_name===r.qualified_name)?.full_declaration===r.full_declaration);
  }
  check("eight defining contracts",contracts.contracts.length===8);
  check("all three source owners",contracts.whole_sources.length===3);
  for(const w of sdk.whole_sources)check("SDK whole "+w.source.git_blob,pin(H(w.full_source_utf8),w.source)&&w.url.includes("v4.19.0"));
  for(const r of sdk.contracts){
    const w=sdk.whole_sources.find(x=>x.source.git_blob===r.source.git_blob);
    check(r.qualified_name+" SDK span",!!w&&w.full_source_utf8.slice(r.source_start_utf16,r.source_end_utf16)===r.full_declaration);
    check(r.qualified_name+" SDK header",r.full_declaration.startsWith(r.full_header)&&pin(H(r.full_header),r.header_identity));
    check(r.qualified_name+" SDK body",pin(H(r.full_declaration),r.declaration_identity));
  }
  check("four SDK contracts",sdk.contracts.length===4);
  const tablePin=input.actual116Pin;
  check("exact actual116 authority",pin(api.current_authority.qualified116,tablePin));
  check("five-module graph",closure.nodes.length===5);
  check("four qualified import parents",closure.nodes.filter(n=>n.module!=="P196.OriginalModNinePhase").length===4);
  const seen=new Set;
  for(const n of closure.nodes){
    check(n.module+" whole graph source",pin(H(n.full_source_utf8),n.source));
    check(n.module+" literal imports",same(imports(n.full_source_utf8),n.imports));
    check(n.module+" unique node",!seen.has(n.module));seen.add(n.module);
    if(n.module==="P196.OriginalModNinePhase"){
      check("own source-only node",n.status==="SOURCE_ONLY_UNCOMPILED"&&n.object===null&&pin(n.source,sourcePin));
    }else{
      const pr=byProvider.get(n.module);
      check(n.module+" qualified source",!!pr&&pin(n.source,pr.source));
      check(n.module+" qualified object",!!pr&&pin(n.object,pr.object));
      check(n.module+" original import scope",!!pr&&same(n.imports,pr.imports));
    }
  }
  const order=closure.topological_order;
  check("whole graph order",same(order,closure.nodes.map(n=>n.module)));
  for(const e of closure.edges)check(e.from+" -> "+e.to,order.indexOf(e.to)<order.indexOf(e.from)&&order.includes(e.to));
  check("exact four project edges",closure.edges.length===4);
  check("exact Std edge",same(closure.standard_edges,[{from:"P196.Foundations.LychrelDigitSums",to:"Std"}]));
  for(const name of ["source","driver"]){
    const text=name==="source"?source:driver,x=addition[name];
    check(name+" empty origin",x.before.text===""&&pin(H(""),x.before.identity));
    check(name+" whole forward",x.after.text===text&&pin(H(text),x.after.identity));
  }
  check("two literal donor rows",reuse.rows.length===2);
  for(const r of reuse.rows){
    const donor=r.name==="phase_midpoint_even"?donorParity:donorMask;
    check(r.name+" exact donor span",donor.slice(r.before.source_start_utf16,r.before.source_end_utf16)===r.before.full_declaration);
    check(r.name+" exact target span",source.slice(r.after.source_start_utf16,r.after.source_end_utf16)===r.after.full_declaration);
    check(r.name+" exact prescribed substitution",r.expected_after===r.after.full_declaration);
  }
  check("all author execution counters zero",Object.values(api.execution).every(v=>v===0));
  return {schema:"P196_ORIGINAL_MOD_NINE_PHASE_DISTINCT_PEER_CHECKS_V1",status:failures.length?"OPEN_FINDINGS":"CLOSED",comparisons:checks.length,findings:failures,checks,execution:{native:0,compiler:0,phase_grid:0,original_endpoints:0,refs:0}};
}

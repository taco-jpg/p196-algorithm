function checkCalendarGrowthBudget(I,H) {
  const checks=[];
  function ck(name,value){checks.push({name,ok:!!value});}
  function eq(name,a,b){ck(name,H.equal(a,b));}
  function pin(name,raw,p){eq(name,H.textPin(raw),p);}
  const D=Object.fromEntries(Object.entries(I.documents).map(([k,v])=>[k,v.document]));
  pin("source whole identity",I.source_utf8,I.subject.source);
  pin("driver whole identity",I.driver_utf8,I.subject.driver);
  for(const[k,v]of Object.entries(I.documents)){
    pin("document whole identity "+k,v.full_raw,v.pin);
    eq("document parse "+k,JSON.parse(v.full_raw),v.document);
    if(k!=="WORK")eq("document subject "+k,v.document.subject,I.subject);
  }
  const A=I.authority;
  for(const[k,v]of Object.entries(A)){pin("authority whole identity "+k,v.full_raw,v.pin);eq("authority parse "+k,JSON.parse(v.full_raw),v.document);}
  const auth=Object.fromEntries(Object.entries(A).map(([k,v])=>[k,v.pin]));
  eq("closure current authority",D.CLOSURE.current_authority,auth);
  eq("qualification current authority",D.QUALIFICATION.current_authority,auth);
  eq("contract current authority",D.CONTRACTS.current_authority,auth);
  ck("actual214 provider count",A.providers.document.providers.length===214);
  ck("actual current1163",A.current.document.count===1163);
  ck("actual214 adopted count",A.adoption.document.provider_count_after_admission===214);
  eq("provider adoption",A.providers.document.adoption,A.adoption.pin);
  eq("provider current",A.providers.document.current1163,A.current.pin);
  eq("current adoption",A.current.document.native42_adoption,A.adoption.pin);
  eq("ratification provider",A.ratification.document.providers,A.providers.pin);
  eq("ratification current",A.ratification.document.current,A.current.pin);
  eq("ratification adoption",A.ratification.document.adoption,A.adoption.pin);
  const sourceMask=H.maskLean(I.source_utf8);
  ck("no sorry/admit/unsafe/new axiom",!/(?:^|\s)(?:sorry|admit|unsafe|axiom|native_decide)(?:\s|$)/m.test(sourceMask));
  ck("explicit source-only status",I.source_utf8.includes("SOURCE_ONLY_UNCOMPILED"));
  const parsed=H.contractDeclarations(I.source_utf8);
  ck("five declarations",parsed.length===5&&D.DECLARATIONS.declarations.length===5);
  ck("two private declarations",D.DECLARATIONS.declarations.filter(d=>d.private).length===2);
  const audit=s=>[...s.matchAll(/^#print axioms ([^\r\n]+)$/gm)].map(m=>m[1]);
  const expected=D.DECLARATIONS.declarations.filter(d=>!d.private).map(d=>d.qualified_name);
  ck("three public types",expected.length===3&&D.TYPES.types.length===3);
  eq("source ordered audits",audit(I.source_utf8),expected);
  eq("driver ordered audits",audit(I.driver_utf8),expected);
  eq("type ordered audits",D.TYPES.ordered_axiom_audits,expected);
  eq("complete driver",D.TYPES.full_driver_utf8,I.driver_utf8);
  function extent(label,r,raw){
    ck(label+" UTF16 range",r.source_start_utf16>=0&&r.source_end_utf16<=raw.length&&r.source_start_utf16<r.source_end_utf16);
    eq(label+" complete declaration",raw.slice(r.source_start_utf16,r.source_end_utf16),r.full_declaration);
    ck(label+" full header prefix",r.full_declaration.startsWith(r.full_header));
    ck(label+" byte start",H.utf8(raw.slice(0,r.source_start_utf16)).length===r.source_start_byte);
    ck(label+" byte end",H.utf8(raw.slice(0,r.source_end_utf16)).length===r.source_end_byte);
    pin(label+" header identity",r.full_header,r.header_identity);
    pin(label+" declaration identity",r.full_declaration,r.declaration_identity);
  }
  for(let j=0;j<parsed.length;j++){
    const d=D.DECLARATIONS.declarations[j],p=parsed[j];
    eq("own parsed name "+j,d.name,p.name);eq("own parsed header "+j,d.full_header,p.full_header);
    eq("own parsed body "+j,d.full_declaration,p.full_declaration);
    eq("own source pin "+j,d.source,I.subject.source);
    extent("own "+j,d,I.source_utf8);
  }
  for(const t of D.TYPES.types){
    const d=D.DECLARATIONS.declarations.find(d=>d.qualified_name===t.qualified_name);
    ck("type public owner "+t.name,!!d&&!d.private);
    eq("type source pin "+t.name,t.source,I.subject.source);
    eq("full source header "+t.name,t.complete_source_header,d.full_header);
    eq("complete quantified source type "+t.name,t.complete_source_type,H.typeFromHeader(d.full_header));
    eq("complete imported type "+t.name,t.complete_imported_type,t.complete_source_type);
    eq("exact driver example "+t.name,I.driver_utf8.slice(t.driver_start_utf16,t.driver_end_utf16),t.complete_imported_example);
    eq("full example formula "+t.name,t.complete_imported_example,"example : "+t.complete_imported_type+" :=\n  @"+t.qualified_name);
    ck("driver byte start "+t.name,H.utf8(I.driver_utf8.slice(0,t.driver_start_utf16)).length===t.driver_start_byte);
    ck("driver byte end "+t.name,H.utf8(I.driver_utf8.slice(0,t.driver_end_utf16)).length===t.driver_end_byte);
    ck("type source extent "+t.name,t.source_start_utf16===d.source_start_utf16&&t.source_end_utf16===d.source_end_utf16&&t.source_start_byte===d.source_start_byte&&t.source_end_byte===d.source_end_byte);
    pin("type hash "+t.name,t.complete_source_type,t.type_identity);
    pin("example hash "+t.name,t.complete_imported_example,t.example_identity);
    eq("type audit "+t.name,t.axiom_audit,t.qualified_name);
  }
  const nodes=D.CLOSURE.nodes,by=new Map(nodes.map(n=>[n.module,n]));
  ck("21 exact dependency nodes",nodes.length===21&&by.size===21);
  eq("complete topological order",D.CLOSURE.topological_order,nodes.map(n=>n.module));
  const imports=s=>[...s.matchAll(/^import[ \t]+([^\r\n]+)$/gm)].flatMap(m=>m[1].trim().split(/\s+/));
  const edges=[],standard=[];
  for(let j=0;j<nodes.length;j++){
    const n=nodes[j];ck("node index "+n.module,n.index===j);
    pin("whole node source "+n.module,n.full_source_utf8,n.source);
    eq("exact direct imports "+n.module,n.imports,imports(n.full_source_utf8));
    for(const dep of n.imports){
      if(by.has(dep)){edges.push({from:n.module,to:dep});ck("topology "+n.module+" -> "+dep,by.get(dep).index<j);}
      else {standard.push({from:n.module,to:dep});ck("official SDK boundary "+dep,/^(Init|Lean|Std)(\.|$)/.test(dep));}
    }
    if(n.status==="QUALIFIED_ACTUAL214"){
      const q=n.qualification,p=A.providers.document.providers[q.provider_index];
      ck("qualified actual row exists "+n.module,!!p);
      eq("qualified authority "+n.module,q.authority,A.providers.pin);
      eq("qualified path "+n.module,q.path,"providers["+q.provider_index+"]");
      eq("qualified module "+n.module,p.module,n.module);
      eq("qualified source "+n.module,p.source,n.source);
      eq("qualified object "+n.module,p.object,n.object);
      eq("qualified API "+n.module,p.source_API,n.source_API);
      eq("qualified peer "+n.module,p.source_peer,n.source_peer);
      eq("qualified full source record "+n.module,q.source,n.source);
      eq("qualified full object record "+n.module,q.object,n.object);
      eq("qualified full API record "+n.module,q.source_API,p.source_API);
      eq("qualified full peer record "+n.module,q.source_peer,p.source_peer);
    }else{
      ck("pending/own object absent "+n.module,n.object===null);
      ck("only exact pending or own module "+n.module,n.module===I.pending_parent.module||n.module===I.subject.module);
    }
  }
  eq("all project edges",D.CLOSURE.edges,edges);
  eq("all standard edges",D.CLOSURE.standard_edges,standard);
  ck("19 qualified imports",nodes.filter(n=>n.status==="QUALIFIED_ACTUAL214").length===19);
  ck("one explicit pending import",nodes.filter(n=>n.status==="PENDING_SOURCE_ONLY_UNCOMPILED").length===1);
  ck("one own source",nodes.filter(n=>n.status==="OWN_SOURCE_ONLY_UNCOMPILED").length===1);
  eq("own source node",by.get(I.subject.module).source,I.subject.source);
  const pp=I.pending_parent;
  pin("pending parent full source",pp.full_source_utf8,pp.source);
  pin("pending parent full driver",pp.full_driver_utf8,pp.driver);
  pin("pending parent whole work",pp.working_packet_raw,pp.working_packet);
  eq("pending source node",by.get(pp.module).source,pp.source);
  ck("pending parent not admitted",!A.providers.document.providers.some(p=>p.module===pp.module));
  ck("no invented pending parent API/peer",pp.API===null&&pp.peer===null);
  eq("qualified import qualification list",D.QUALIFICATION.qualified_imports,nodes.filter(n=>n.status==="QUALIFIED_ACTUAL214").map(n=>n.qualification));
  const owners=new Map(D.CONTRACTS.whole_sources.map(o=>[o.module,o]));
  ck("eight project contracts",D.CONTRACTS.contracts.length===8);
  ck("five project whole owners",owners.size===5);
  for(const o of owners.values()){
    pin("project whole owner "+o.module,o.full_source_utf8,o.source);
    eq("project owner node "+o.module,o.source,by.get(o.module).source);
    eq("project owner source text "+o.module,o.full_source_utf8,by.get(o.module).full_source_utf8);
    eq("project owner qualification "+o.module,o.qualification,by.get(o.module).qualification);
  }
  for(const c of D.CONTRACTS.contracts){
    const o=owners.get(c.module);
    ck("contract owner exists "+c.qualified_name,!!o);
    eq("contract exact owner source "+c.qualified_name,c.source,o.source);
    eq("contract owner qualification "+c.qualified_name,c.current_qualification,o.qualification);
    extent("project "+c.qualified_name,c,o.full_source_utf8);
    ck("project public supplier "+c.qualified_name,c.visibility==="public"&&!c.private);
  }
  for(const b of D.CONTRACTS.generated_field_bindings){
    const c=D.CONTRACTS.contracts[b.contract_index];
    ck("generated project field "+b.name,c.full_declaration.includes(b.field));
  }
  const sd=D.SDK,so=new Map(sd.whole_sources.map(o=>[o.module,o]));
  ck("17 SDK contracts",sd.contracts.length===17);
  ck("four complete SDK owners",so.size===4);
  for(const o of so.values()){
    pin("whole SDK owner "+o.module,o.full_source_utf8,o.source);
    ck("official SDK owner URL "+o.module,/(?:github.com\/leanprover\/lean4\/blob|raw.githubusercontent.com\/leanprover\/lean4)\/v4\.19\.0\/src\//.test(o.official_url));
  }
  for(const c of sd.contracts){
    const o=so.get(c.module);
    ck("SDK owner exists "+c.qualified_name,!!o);
    eq("SDK source identity "+c.qualified_name,c.source,o.source);
    extent("SDK "+c.qualified_name,c,o.full_source_utf8);
    ck("SDK public declaration "+c.qualified_name,!c.private);
  }
  for(const g of sd.generated_declaration_bindings){
    const c=sd.contracts[g.contract_index];
    ck("SDK generated owner "+g.name,c.qualified_name===g.owner);
    eq("SDK generated source "+g.name,g.source,c.source);
    eq("SDK generated owner header "+g.name,g.owner_header,c.full_header);
  }
  for(const o of sd.default_import_route.whole_route_sources)pin("whole default SDK route "+o.module,o.full_source_utf8,o.source);
  pin("exact Omega boundary",sd.omega.full_boundary.full_source_utf8,sd.omega.full_boundary.source);
  pin("exact Omega frontend",sd.omega.full_boundary.frontend.full_source_utf8,sd.omega.full_boundary.frontend.source);
  ck("no literal private donor copied",D.REUSE.literal_private_donors.length===0);
  eq("two local conversion adapters",D.REUSE.new_private_adapters,["budgetSum_wordSum","budgetSum_congr_bounded"]);
  for(const r of D.REUSE.public_theorem_reuse)eq("public reuse "+r.theorem,D.CONTRACTS.contracts[r.contract_index].qualified_name,r.theorem);
  pin("historical budget API",I.qualified_budget_history.full_API_utf8,I.qualified_budget_history.API);
  pin("historical budget source cone",I.qualified_budget_history.full_closure_utf8,I.qualified_budget_history.closure);
  const history=JSON.parse(I.qualified_budget_history.full_closure_utf8);
  for(const n of history.nodes)eq("admitted budget source unchanged "+n.module,by.get(n.module).source,n.source);
  const body=name=>D.DECLARATIONS.declarations.find(d=>d.name===name).full_declaration;
  ck("qualified finite-word shift invoked",body("budgetSum_cyclic_next").includes("DecimalMass.wordSum_shift h n"));
  ck("qualified full growth budget invoked",body("returned_calendar_growth_budget").includes("returned_cycle_overflow_budget\n    p f e hreturn h gain hh hgain"));
  ck("exact next-edge seam supplier invoked",body("returned_next_edges_singleton_growth").includes("returned_next_edge_overflow p hp f e hreturn j hj (next j hj).2"));
  ck("singleton specializes only length",body("returned_next_edges_singleton_growth").includes("simpa only [hsingleton, Nat.one_mul] using hb"));
  ck("full original return in both consumers",D.TYPES.types.slice(1).every(t=>t.complete_source_header.includes("(hreturn : f p = f 0)")));
  ck("no actual execution",Object.values(I.execution).every(v=>v===0));
  const findings=checks.filter(c=>!c.ok);
  return {schema:"P196_CALENDAR_GROWTH_BUDGET_STATIC_CHECKS_V1",subject:I.subject,comparison_count:checks.length,checks,findings,status:findings.length?"FINDINGS":"PASS_STATIC_ONLY",source_only:true,Lean_invocations:0,native_invocations:0};
}

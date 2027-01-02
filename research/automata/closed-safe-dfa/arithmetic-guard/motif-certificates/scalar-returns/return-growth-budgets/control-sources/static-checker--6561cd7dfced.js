function expandGrowthCalendarInput(J) {
 const w=v=>({document:JSON.parse(v.full_raw),pin:v.pin,full_raw:v.full_raw});
 return {subject:J.subject,source_utf8:J.source_utf8,driver_utf8:J.driver_utf8,
 documents:Object.fromEntries(Object.entries(J.documents).map(([k,v])=>[k,w(v)])),
 authority:Object.fromEntries(Object.entries(J.authority).map(([k,v])=>[k,w(v)])),
 parents:J.parents.map(r=>({...r,API:w(r.API),peer:w(r.peer),closure:w(r.closure)})),
 budget_parent_join:w(J.budget_parent_join),working_packet:J.working_packet,execution:J.execution};
}
function checkReturnedScalarGrowthCalendar(J,H) {
  const I=expandGrowthCalendarInput(J);
  const checks=[],ck=(name,value)=>checks.push({name,ok:!!value}),eq=(name,a,b)=>ck(name,H.equal(a,b)),pin=(name,raw,p)=>eq(name,H.textPin(raw),p);
  const D=Object.fromEntries(Object.entries(I.documents).map(([k,v])=>[k,v.document]));
  pin("whole source",I.source_utf8,I.subject.source);pin("whole driver",I.driver_utf8,I.subject.driver);
  for(const[k,v]of Object.entries(I.documents)){pin("whole document "+k,v.full_raw,v.pin);eq("parsed document "+k,JSON.parse(v.full_raw),v.document);eq("document subject "+k,v.document.subject,I.subject);}
  const A=I.authority,auth=Object.fromEntries(Object.entries(A).map(([k,v])=>[k,v.pin]));
  for(const[k,v]of Object.entries(A)){pin("whole authority "+k,v.full_raw,v.pin);eq("parsed authority "+k,JSON.parse(v.full_raw),v.document);}
  for(const k of ["CLOSURE","QUALIFICATION","CONTRACTS"])eq(k+" authority",D[k].current_authority,auth);
  ck("actual214 count",A.providers.document.providers.length===214);
  ck("current1163 count",A.current.document.count===1163);
  ck("actual214 adopted count",A.adoption.document.provider_count_after_admission===214);
  eq("provider adoption",A.providers.document.adoption,A.adoption.pin);eq("provider current",A.providers.document.current1163,A.current.pin);
  eq("current adoption",A.current.document.native42_adoption,A.adoption.pin);
  eq("ratification providers",A.ratification.document.providers,A.providers.pin);eq("ratification current",A.ratification.document.current,A.current.pin);eq("ratification adoption",A.ratification.document.adoption,A.adoption.pin);
  ck("ordinary proof only",!/(?:^|\s)(?:sorry|admit|unsafe|axiom|native_decide)(?:\s|$)/m.test(H.maskLean(I.source_utf8)));
  ck("source-only status",D.WORK.status==="SOURCE_ONLY_UNCOMPILED");
  const parsed=H.contractDeclarations(I.source_utf8);
  for(const p of parsed)p.full_header=p.full_declaration.slice(0,p.full_declaration.indexOf(" := by"));
  ck("one public declaration",parsed.length===1&&D.DECLARATIONS.declarations.length===1&&!parsed[0].private);
  const audit=s=>[...s.matchAll(/^#print axioms ([^\r\n]+)$/gm)].map(m=>m[1]),expected=D.DECLARATIONS.declarations.map(d=>d.qualified_name);
  eq("source ordered audit",audit(I.source_utf8),expected);eq("driver ordered audit",audit(I.driver_utf8),expected);eq("type audit",D.TYPES.ordered_axiom_audits,expected);
  ck("one full type",D.TYPES.types.length===1);eq("full driver UTF8",D.TYPES.full_driver_utf8,I.driver_utf8);
  function extent(label,r,raw){
    ck(label+" valid extent",r.source_start_utf16>=0&&r.source_end_utf16<=raw.length&&r.source_start_utf16<r.source_end_utf16);
    eq(label+" whole declaration",raw.slice(r.source_start_utf16,r.source_end_utf16),r.full_declaration);
    ck(label+" whole header",r.full_declaration.startsWith(r.full_header));
    ck(label+" byte start",H.utf8(raw.slice(0,r.source_start_utf16)).length===r.source_start_byte);
    ck(label+" byte end",H.utf8(raw.slice(0,r.source_end_utf16)).length===r.source_end_byte);
    pin(label+" header identity",r.full_header,r.header_identity);pin(label+" body identity",r.full_declaration,r.declaration_identity);
  }
  const d=D.DECLARATIONS.declarations[0],p=parsed[0],t=D.TYPES.types[0];
  eq("parsed name",p.name,d.name);eq("parsed full header",p.full_header,d.full_header);eq("parsed full body",p.full_declaration,d.full_declaration);eq("own source pin",d.source,I.subject.source);extent("own",d,I.source_utf8);
  eq("type current source",t.source,I.subject.source);eq("full source header",t.complete_source_header,d.full_header);
  eq("full quantified source type",t.complete_source_type,H.typeFromHeader(d.full_header));eq("full imported type",t.complete_imported_type,t.complete_source_type);
  eq("full imported example",t.complete_imported_example,"example : "+t.complete_imported_type+" :=\n  @"+t.qualified_name);
  eq("driver exact example",I.driver_utf8.slice(t.driver_start_utf16,t.driver_end_utf16),t.complete_imported_example);
  ck("type source extents",t.source_start_utf16===d.source_start_utf16&&t.source_end_utf16===d.source_end_utf16&&t.source_start_byte===d.source_start_byte&&t.source_end_byte===d.source_end_byte);
  ck("type driver byte start",H.utf8(I.driver_utf8.slice(0,t.driver_start_utf16)).length===t.driver_start_byte);
  ck("type driver byte end",H.utf8(I.driver_utf8.slice(0,t.driver_end_utf16)).length===t.driver_end_byte);
  pin("type identity",t.complete_source_type,t.type_identity);pin("example identity",t.complete_imported_example,t.example_identity);
  const nodes=D.CLOSURE.nodes,by=new Map(nodes.map(n=>[n.module,n])),imports=s=>[...s.matchAll(/^import[ \t]+([^\r\n]+)$/gm)].flatMap(m=>m[1].trim().split(/\s+/)),edges=[],standard=[];
  ck("53 unique nodes",nodes.length===53&&by.size===53);eq("topological order",D.CLOSURE.topological_order,nodes.map(n=>n.module));
  for(let j=0;j<nodes.length;j++){
    const n=nodes[j];ck("node index "+n.module,n.index===j);pin("whole source "+n.module,n.full_source_utf8,n.source);eq("direct imports "+n.module,n.imports,imports(n.full_source_utf8));
    for(const dep of n.imports){if(by.has(dep)){edges.push({from:n.module,to:dep});ck("topology "+n.module+" -> "+dep,by.get(dep).index<j);}else{standard.push({from:n.module,to:dep});ck("SDK import boundary "+dep,/^(Init|Lean|Std)(\.|$)/.test(dep));}}
    if(n.status==="QUALIFIED_ACTUAL214"){
      const q=n.qualification,r=A.providers.document.providers[q.provider_index];ck("actual owner exists "+n.module,!!r);eq("actual authority "+n.module,q.authority,A.providers.pin);eq("actual provider path "+n.module,q.path,"providers["+q.provider_index+"]");
      eq("actual module "+n.module,r.module,n.module);eq("actual source "+n.module,r.source,n.source);eq("actual object "+n.module,r.object,n.object);eq("actual API "+n.module,r.source_API,n.source_API);eq("actual peer "+n.module,r.source_peer,n.source_peer);
      eq("qualification source "+n.module,q.source,n.source);eq("qualification object "+n.module,q.object,n.object);eq("qualification API "+n.module,q.source_API,r.source_API);eq("qualification peer "+n.module,q.source_peer,r.source_peer);
    }else{
      ck("uncompiled object absent "+n.module,n.object===null);
      ck("not admitted "+n.module,!A.providers.document.providers.some(r=>r.module===n.module));
      if(n.module===I.subject.module)eq("own pending source",n.source,I.subject.source);
      else{ck("pending status "+n.module,n.status==="PENDING_SOURCE_ONLY_UNCOMPILED"&&n.qualification.status==="PENDING_SOURCE_ONLY_UNCOMPILED");eq("pending source "+n.module,n.qualification.source,n.source);eq("pending API "+n.module,n.qualification.API,n.source_API);eq("pending peer "+n.module,n.qualification.peer,n.source_peer);ck("pending full identity "+n.module,!!n.source_API.git_blob&&!!n.source_peer.git_blob);}
    }
  }
  eq("all project edges",D.CLOSURE.edges,edges);eq("all standard edges",D.CLOSURE.standard_edges,standard);
  ck("44 qualified owners",nodes.filter(n=>n.status==="QUALIFIED_ACTUAL214").length===44);ck("eight pending imports",nodes.filter(n=>n.status==="PENDING_SOURCE_ONLY_UNCOMPILED").length===8);ck("one own module",nodes.filter(n=>n.status==="OWN_SOURCE_ONLY_UNCOMPILED").length===1);
  eq("qualified list",D.QUALIFICATION.qualified_imports,nodes.filter(n=>n.status==="QUALIFIED_ACTUAL214").map(n=>n.qualification));eq("pending list",D.QUALIFICATION.pending_imports,nodes.filter(n=>n.status==="PENDING_SOURCE_ONLY_UNCOMPILED").map(n=>n.qualification));
  ck("two exact parent records",I.parents.length===2);
  for(const r of I.parents){
    for(const k of ["API","peer","closure"]){pin("whole parent "+r.module+" "+k,r[k].full_raw,r[k].pin);eq("parsed parent "+r.module+" "+k,JSON.parse(r[k].full_raw),r[k].document);}
    const a=r.API.document,peer=r.peer.document,s=peer.subject;
    eq("parent API source "+r.module,a.source,by.get(r.module).source);eq("parent peer source "+r.module,s.source,a.source);eq("parent peer driver "+r.module,s.driver,a.driver);eq("parent peer API "+r.module,s.API,r.API.pin);
    ck("parent peer closed pending "+r.module,/^CLOSED_.*PENDING_NATIVE$/.test(peer.status));
    eq("parent source raw "+r.module,r.source_utf8,by.get(r.module).full_source_utf8);
    pin("parent driver raw "+r.module,r.driver_utf8,a.driver);
    eq("parent closure API "+r.module,a.dependency_closure.document||a.dependency_closure,r.closure.pin);
    for(const old of r.closure.document.nodes){eq("parent cone source retained "+r.module+" -> "+old.module,by.get(old.module).source,old.source);eq("parent cone UTF8 retained "+r.module+" -> "+old.module,by.get(old.module).full_source_utf8,old.full_source_utf8);}
  }
  pin("whole budget parent adjunct",I.budget_parent_join.full_raw,I.budget_parent_join.pin);
  const bj=I.budget_parent_join.document;
  eq("budget adjunct parsed",JSON.parse(I.budget_parent_join.full_raw),bj);
  eq("budget adjunct exact API",bj.subject.API,I.parents[1].API.pin);eq("budget adjunct own peer",bj.own_distinct_peer,I.parents[1].peer.pin);
  eq("budget adjunct seam source",bj.current_parent.source,by.get("P196.OriginalMotifReturnSeam").source);eq("budget adjunct seam API",bj.current_parent.API,by.get("P196.OriginalMotifReturnSeam").source_API);eq("budget adjunct seam peer",bj.current_parent.peer,by.get("P196.OriginalMotifReturnSeam").source_peer);ck("budget adjunct no findings",bj.findings.length===0);
  const owners=new Map(D.CONTRACTS.whole_sources.map(o=>[o.module,o]));
  ck("13 complete defining contracts",D.CONTRACTS.contracts.length===13);ck("nine whole project owners",owners.size===9);
  for(const o of owners.values()){pin("whole project owner "+o.module,o.full_source_utf8,o.source);eq("owner node source "+o.module,o.source,by.get(o.module).source);eq("owner node UTF8 "+o.module,o.full_source_utf8,by.get(o.module).full_source_utf8);eq("owner qualification "+o.module,o.qualification,by.get(o.module).qualification);}
  for(const c of D.CONTRACTS.contracts){const o=owners.get(c.module);ck("contract owner exists "+c.qualified_name,!!o);eq("contract defining source "+c.qualified_name,c.source,o.source);eq("contract qualification "+c.qualified_name,c.current_qualification,o.qualification);extent("project "+c.qualified_name,c,o.full_source_utf8);if(c.private){ck("private definition dependency only "+c.qualified_name,c.qualified_name==="P196.OriginalMotifScalarCoreProjection.coreCenter"&&c.visibility==="PRIVATE_DEFINITIONAL_DEPENDENCY_ONLY");ck("private name not invoked",!H.maskLean(I.source_utf8).includes("coreCenter"));}else ck("public supplier "+c.qualified_name,/^(public|PUBLIC_)/.test(c.visibility));}
  for(const g of D.CONTRACTS.generated_field_bindings){const c=D.CONTRACTS.contracts[g.contract_index];eq("generated field owner "+g.name,g.owner,c.qualified_name);ck("generated field declared "+g.name,c.full_declaration.includes(g.field));}
  const sd=D.SDK,so=new Map(sd.whole_sources.map(o=>[o.module,o]));ck("14 SDK contracts",sd.contracts.length===14);ck("five whole SDK owners",so.size===5);
  for(const o of so.values()){pin("whole official SDK owner "+o.module,o.full_source_utf8,o.source);ck("official4.19 owner "+o.module,/(?:github.com\/leanprover\/lean4\/blob|raw.githubusercontent.com\/leanprover\/lean4)\/v4\.19\.0\/src\//.test(o.official_url));}
  for(const c of sd.contracts){const o=so.get(c.module);ck("SDK owner exists "+c.qualified_name,!!o);eq("SDK owner source "+c.qualified_name,c.source,o.source);extent("SDK "+c.qualified_name,c,o.full_source_utf8);ck("public SDK "+c.qualified_name,!c.private);}
  for(const g of sd.generated_declaration_bindings){const c=sd.contracts[g.contract_index];eq("generated SDK owner "+g.name,g.owner,c.qualified_name);eq("generated SDK source "+g.name,g.source,c.source);eq("generated SDK header "+g.name,g.owner_header,c.full_header);}
  for(const o of sd.default_import_route.whole_route_sources)pin("whole official import route "+o.module,o.full_source_utf8,o.source);
  ck("no Omega proof",sd.omega.used===false&&!/\bomega\b/.test(H.maskLean(I.source_utf8)));
  ck("no copied private proofs",D.REUSE.literal_private_donors.length===0&&D.REUSE.new_private_adapters.length===0);
  for(const r of D.REUSE.public_theorem_reuse)eq("public theorem reuse "+r.theorem,D.CONTRACTS.contracts[r.contract_index].qualified_name,r.theorem);
  const b=d.full_declaration;
  ck("exact original return",d.full_header.includes("(hreturn : f p = f 0)"));ck("exact singleton alternatives",d.full_header.includes("(hinitial : (f 0).motif = [6] ∨ (f 0).motif = [12])"));
  ck("six complete public lets",(d.full_header.match(/^\s+let /gm)||[]).length===6);
  ck("original gain defined directly",d.full_header.includes("if hj : j < p then (e j hj).added else 0"));
  ck("same original gain witness",b.includes("have hgain : ∀ j (hj : j < p), gain j = (e j hj).added"));
  ck("same supplied calendar reused",b.includes("returned_scalar_core_legal_calendar_with_growth\n    p hp f e hreturn hinitial"));
  ck("same existential witness retained",b.includes("obtain ⟨hS, hx, hy, hd, grow, hGrow, hLegal⟩ := h")&&b.includes("exact ⟨hS, hx, hy, hd, grow, hGrow, hLegal, htotal⟩"));
  ck("exact next overflow including seam",d.full_header.includes("grow j = (e ((j+1) % p) (Nat.mod_lt (j+1) hp)).overflow"));
  ck("existing original budget reused",b.includes("returned_calendar_growth_budget\n    p hp f e hreturn grow gain hGrow hgain"));
  ck("singleton-only budget specialization",b.includes("simpa only [hsingleton, Nat.one_mul] using hb"));
  ck("whole addition before absent",D.ADDITION.before===null);eq("whole addition source",D.ADDITION.after.source.full_utf8,I.source_utf8);eq("whole addition driver",D.ADDITION.after.driver.full_utf8,I.driver_utf8);
  pin("initial complete working packet",I.working_packet.full_raw,I.working_packet.pin);
  ck("no actual execution",Object.values(I.execution).every(v=>v===0));
  const findings=checks.filter(c=>!c.ok);
  return{schema:"P196_RETURNED_SCALAR_GROWTH_CALENDAR_STATIC_CHECKS_V1",subject:I.subject,comparison_count:checks.length,checks,findings,status:findings.length?"FINDINGS":"PASS_STATIC_ONLY",mathematical_topics:8,source_only:true,Lean_invocations:0,native_invocations:0};
}
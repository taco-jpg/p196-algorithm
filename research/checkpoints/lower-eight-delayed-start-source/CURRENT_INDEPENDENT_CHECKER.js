function genuineDelayedLowerEightReview(I){
  const observations=[], same=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
  const check=(name,pass,detail=null)=>observations.push({name,pass:!!pass,detail});
  const R=(0,eval)(I.reader+"\nmakeTypeReader()");
  const H=(0,eval)(I.hash+"\n({fingerprint})");
  const norm=a=>R.normalizer(I.types.definitions)(a);
  const current=R.declaration(I.source,"same_selected_five_four_nine_delayed_start");
  const literal=R.declaration(I.audit,"same_selected_five_four_nine_delayed_start_literal");
  const parent=R.declaration(I.parent,"same_selected_five_four_nine_immediate_endpoint");
  const parentLiteral=R.declaration(I.parentAudit,"same_selected_five_four_nine_immediate_endpoint_literal");
  check("source and full literal each have all 22 original inputs",current.groups.length===22&&literal.groups.length===22&&parent.groups.length===22);
  for(let i=0;i<22;i++){
    const a=current.groups[i],b=literal.groups[i],p=parent.groups[i];
    check("complete literal input "+i+" "+a.name,a.name===b.name&&same(norm(a.ast),norm(b.ast)));
    check("complete original parent input "+i+" "+a.name,a.name===p.name&&same(a.ast,p.ast));
  }
  check("complete literal result lexical-alpha expansion",same(norm(current.resultAst),norm(literal.resultAst)));
  check("entire parent source result is the exact first conjunct",current.resultAst[0]==="op"&&current.resultAst[1]==="∧"&&same(current.resultAst[2],parent.resultAst));
  check("entire parent literal result retained under lexical alpha",same(norm(literal.resultAst[2]),norm(parentLiteral.resultAst)));
  check("all inherited 29 templates plus four new definitions",Object.keys(I.types.definitions).length===33&&Object.keys(I.parentTypes.definitions).length===29);
  for(const [name,d] of Object.entries(I.parentTypes.definitions)){
    const c=I.types.definitions[name];
    check("unchanged inherited template "+name,!!c&&same(c.params,d.params)&&same(c.ast,d.ast));
  }
  for(const name of I.types.new_definition_names){
    const d=R.defFrom(I.source,name),t=I.types.definitions[name];
    check("actual new source definition "+name,same(d.params,t.params)&&same(d.ast,t.ast)&&t.origin.source===I.origins.source.pin.git_blob_sha1);
  }
  const reached=new Set();
  function visit(a){
    if(!Array.isArray(a))return;
    if(a[0]==="id"&&I.types.definitions[a[1]]&&!reached.has(a[1])){
      reached.add(a[1]);visit(I.types.definitions[a[1]].ast);
    }
    for(const x of a)if(Array.isArray(x))visit(x);
  }
  for(const g of current.groups)visit(g.ast);visit(current.resultAst);
  check("all 32 reached templates and explicit unused UpperMismatch",reached.size===32&&same([...reached].sort(),I.types.reached_names.slice().sort())&&same(Object.keys(I.types.definitions).filter(n=>!reached.has(n)),["UpperMismatch"]));
  check("current type reader equals retained exact reader",I.types.reader.text===I.reader&&same(H.fingerprint(I.reader),I.types.reader.pin));
  check("current parent source and full audit pins exact",same(H.fingerprint(I.parent),I.types.parent_source)&&same(H.fingerprint(I.parentAudit),I.types.parent_full_audit));
  check("parent complete type and genuine source authority exact",I.types.parent_type_input===I.origins.immediate_complete_type_input.pin.git_blob_sha1&&same(I.types.parent_genuine_peer,I.origins.immediate_genuine_peer.pin));
  const names=["row_bit","row_high","row_low","row_ng","row_grow","same_zero_nine_B_transport","same_lower_exit_has_high_return","same_lower_eight_immediate_endpoint"];
  check("exact eight retained private interfaces",same(I.types.private_api_inputs.map(x=>x.name),names));
  for(let i=0;i<names.length;i++){
    const name=names[i],record=I.types.private_api_inputs[i],header=R.declaration(I.parent,name).header;
    check("exact retained API header "+name,record.header===header&&same(H.fingerprint(header),record.header_pin)&&same(record.source,I.types.parent_source)&&record.new_credit===0);
    const call='local macro "retained'+i+'" : term =>\n  pure (Lean.mkIdent (Lean.mkPrivateNameCore\n    `OneEightLow111LowerEightImmediateEndpointCore\n    `P196.Research.OneEightLow111LowerEightImmediateEndpoint.'+name+'))';
    check("exact private module and declaration binding "+name,I.source.includes(call));
  }
  const query=s=>[...R.strip(s).matchAll(/^#(?:check|print axioms) .+$/gm)].map(x=>x[0]);
  check("exact two source queries",same(query(I.source),["#check same_selected_five_four_nine_delayed_start","#print axioms same_selected_five_four_nine_delayed_start"]));
  check("exact two audit queries",same(query(I.audit),["#check same_selected_five_four_nine_delayed_start_literal","#print axioms same_selected_five_four_nine_delayed_start_literal"]));
  check("only intended imports",same([...I.source.matchAll(/^import (.+)$/gm)].map(x=>x[1]),["OneEightLow111LowerEightImmediateEndpointCore","Lean.PrivateName"])&&same([...I.audit.matchAll(/^import (.+)$/gm)].map(x=>x[1]),["OneEightLow111LowerEightDelayedStartCore"]));
  check("strict options retained without suppression",["autoImplicit false","Elab.async false","maxRecDepth 2048","maxHeartbeats 8000000"].every(x=>I.source.includes("set_option "+x)&&I.audit.includes("set_option "+x))&&!/set_option\s+(?:warningAsError|linter\.\S+)\s+false/.test(I.source));
  check("no admissions or computational proof shortcuts",!/\b(?:sorry|admit|axiom|native_decide|unsafe)\b/.test(R.strip(I.source)));
  const local=R.declaration(I.source,"same_lower_eight_delayed_start").body;
  const finite=R.declaration(I.source,"refine_same_zero_nine_finite_delayed_start").body;
  const selected=current.body;
  const structure=[
    ["new return bounds and zero interval are conclusion guards",local.includes("refine ⟨immediate,?_⟩\n  intro returnFinish delayed room zeros qFourteen")],
    ["actual local R/Q/B/C/D alias changes",["change Admissible L R at hR","change Admissible L Q at hQ","change carry B N=0 at hcB","change carry C N=0 at hcC","change ∀ s,s<N → D s≤9 at hsmall","change B j=Q j%10 at bValue"].every(x=>local.includes(x))],
    ["internal j/k room from same interval",["have jL : j<L","have kL : k<L","have kN : k<N","zeros k (by dsimp only [k]; omega) delayed"].every(x=>local.includes(x))],
    ["qualified actual B/C admissibility",local.includes("NormalizationBridge.admissible_next Q L hQ")&&local.includes("NormalizationBridge.admissible_next B N hB")],
    ["R17 and Q14 establish both incoming ones",local.includes("change R j=17 at rSeventeen")&&local.includes("have rIn : carry R k=1")&&local.includes("have qIn : carry Q k=1")],
    ["Q14 and transported B fix B4 then next carry zero",local.includes("have bFour : B j=4")&&local.includes("have bIn : carry B k=0")&&local.includes("[bFour,bCarry,Nat.reduceAdd,Nat.reduceDiv]")],
    ["four distinct actual reflected carries bounded",["cBit","eBit","betaBit","gammaBit"].every(x=>local.includes("have "+x+" :"))&&local.includes("have cInBit := retained0 C N k")],
    ["physical Q-next row and reflected Q zero",local.includes("have qRow : Q k=1+c")&&local.includes("have qHigh : carry Q (L-k)=0")],
    ["physical growing B and flat C rows exact",local.includes("have bRow : B k=Q k+5")&&local.includes("have cRow : C k=2*B k+beta")],
    ["actual D row and full smallness exclude C15",local.includes("have dRow : D k=(C k+carry C k)%10+(C k+gamma)%10")&&local.includes("have small : D k≤9 := hsmall k kN")],
    ["precise two correlated row alternatives retained",local.includes("(Q k=1 ∧ B k=6 ∧ (C k=12 ∨ C k=13)) ∨\n      (Q k=2 ∧ B k=7 ∧ C k=14)")],
    ["outgoing C carry is derived at j+2",local.includes("have cAfter : carry C (j+2)=1")&&local.includes("have nextIndex : k+1=j+2")],
    ["Q2 uses SAME interval next-zero contradiction",local.includes("have twoStep : Q k=2 → returnFinish=j+2")&&local.includes("zeros (k+1)")&&local.includes("change c=(R (k+1)+carry R (L-((k+1)+1)))/10 at row")],
    ["finite refinement destructs the old selected witness",finite.includes("obtain ⟨last,startLe,room,frames,edges,exit⟩ := finite")],
    ["same last, interval, edges and exit reconstructed",finite.includes("refine ⟨last,startLe,room,frames,edges,exit,?_⟩")],
    ["retained transport is applied once at same last",finite.split("retained5 P U W L start last").length===2],
    ["high return and immediate APIs each applied once",finite.split("retained6 P U W L last").length===2&&finite.split("retained7 P U W L (last+1)").length===2],
    ["new delayed lemma applied at exactly last+1",finite.includes("same_lower_eight_delayed_start P U W L (last+1)")],
    ["whole public parent applied and retained once",selected.split("same_selected_five_four_nine_immediate_endpoint").length===2&&selected.includes("refine ⟨whole,?_⟩")],
    ["original parent branch guards unchanged",selected.includes("intro pOne qEleven uNineBefore qFifteen uFive qFour qNineBefore")],
    ["initial B9 derives from actual Q9 and B transport",selected.includes("change Q l=9 at qNine")&&selected.includes("change carry B l=1 at bCarry")&&selected.includes("change B l=Q l%10 at bRow")],
    ["selected finite witness passed intact",selected.includes("⟨last,startLe,room,frames,edges,exit⟩ bCarry bNine")],
    ["direct Lower8 alternative retained",selected.endsWith("exact Or.inr lower")],
    ["no new finite-existence search or scalar enumeration",!/Nat\.(?:find|strongRecOn)|\bFin\b|\bdecide\b/.test(local+finite)]
  ];
  for(const [name,pass] of structure)check(name,pass);
  check("literal proof applies exactly current full caller",literal.body==="by\n  exact same_selected_five_four_nine_delayed_start\n    P U W L finish hP hU hT hR hQ hLW hGrowP hPU hP0 hcU hcT hcR hcQ hcB hcC hsmall atExit");
  for(const row of I.members)check("whole current body "+row.path,same(H.fingerprint(row.text),row.pin)&&row.directly_whole_read===true);
  for(const [name,record] of Object.entries(I.origins))check("whole direct origin "+name,same(H.fingerprint(record.body),record.pin));
  const descriptor=JSON.parse(I.descriptor.body),index=JSON.parse(I.index.body),readback=JSON.parse(I.readback.body);
  check("current descriptor binds exact source/audit/carrier/index",same(descriptor.source,H.fingerprint(I.source))&&same(descriptor.full_audit,H.fingerprint(I.audit))&&same(descriptor.carrier,I.carrier.pin)&&same(descriptor.index,I.index.pin));
  check("current sidecar whole fingerprints",[I.carrier,I.descriptor,I.index,I.readback].every(r=>same(H.fingerprint(r.body),r.pin)));
  check("current seven bodies agree with bounded index",index.current_count===7&&index.current.every(r=>I.members.some(m=>m.path===r.path&&same(m.pin,r.pin))));
  check("all eleven parent origins authenticated",index.direct_origin_count===11&&index.direct_origins.every(r=>Object.values(I.origins).some(o=>same(o.pin,r.pin))));
  check("whole-read manifest matches all current bodies",readback.status==="EXACT"&&readback.current.length===7&&readback.current.every(r=>r.whole_blob_read_exact===true&&I.members.some(m=>m.path===r.path&&same(m.pin,r.pin))));
  check("source-only and author/constructor roles remain explicit",descriptor.status==="SOURCE_ONLY_INDEPENDENT_REVIEW_AND_NATIVE_PENDING"&&descriptor.roles.source_author==="Root797"&&descriptor.roles.literal_constructor==="Cap950"&&descriptor.roles.genuine_source_peer===null&&descriptor.native===0&&descriptor.provider===0);
  return {schema:"p196-genuine-delayed-lower-eight-current-comparisons-v1",status:observations.every(x=>x.pass)?"PASS":"FAIL",count:observations.length,observations,author_or_historical_suites_executed:0,native:0,provider:0};
}

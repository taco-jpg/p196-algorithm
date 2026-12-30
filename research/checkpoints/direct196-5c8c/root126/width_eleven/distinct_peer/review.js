/* Independent source/API/dependency review. No Lean/compiler/checker or proof replay. */
function reviewWidthEleven(I) {
  const checks = [];
  const check = (id, condition, detail = null) => checks.push({id, passed:!!condition, detail});
  const json = key => JSON.parse(I[key].body);
  const norm = s => s.replace(/\s+/g,"");
  const same = (a,b) => JSON.stringify(a)===JSON.stringify(b);
  const digest = r => r && (r.git_blob || r.blob);
  const samePin = (a,b) => !!a && !!b && a.bytes===b.bytes && a.sha256===b.sha256 && digest(a)===digest(b);
  const matches = (body,p) => samePin(pin(body),p);
  const imports = body => [...body.matchAll(/^import\s+([A-Za-z0-9_.]+)/gm)].map(x=>x[1]);
  const sorted = a => [...a].sort();
  const P=json("plan"), packet=json("source_packet"), s=I.source.body, audit=I.audit.body;
  const namespace="Direct196Overflow.BSixEightSevenFifteenWidthEleven";
  const module="P196."+namespace;
  const expectedPins={
    source:{bytes:4649,sha256:"bb604f6f9c4af6e87291570268ef345a416e41c18b29d232ebe75a9f82720a63",git_blob:"ad6cedb666e333b0464536a314d0437ecbb161dd"},
    audit:{bytes:991,sha256:"458728aacdb90a2cf248a1502bd93be735f5c53eaacac62d4be33a5308684e1d",git_blob:"ab56bbbbf518abb4c38c556208547fea6d43946a"},
    plan:{bytes:323647,sha256:"0182be2107ebfe78b9e97a99439b7e63a958ff4c7f0cbcd73d78e3643679c7d5",git_blob:"5c88911f67c0bdf23ca363e282072c69cceaeb0e"}
  };
  for(const [key,item] of Object.entries(I)) {
    check("input:"+key,matches(item.body,item.pin),{relative_path:item.relative_path,pin:pin(item.body)});
  }
  for(const [key,p] of Object.entries(expectedPins)) check("selected:"+key,matches(I[key].body,p),p);
  check("packet:source",samePin(packet.source,expectedPins.source));
  check("packet:audit",samePin(packet.audit,expectedPins.audit));
  check("packet:plan",packet.plan.git_blob===expectedPins.plan.git_blob);
  check("packet:source-only",packet.status==="SOURCE_ONLY_UNCOMPILED"&&packet.native_actions===0&&packet.p196==="UNDECIDED");
  const sourceFiles={ "argument.md":"argument", "checkpoint.json":"historical_checkpoint",
    "BSixEightSevenFifteenWidthEleven.lean":"source",
    "BSixEightSevenFifteenWidthEleven.full2.audit.lean":"audit","dependency_plan.json":"plan"};
  check("packet:complete-five-files",packet.files.length===5&&new Set(packet.files.map(x=>x.name)).size===5);
  for(const row of packet.files) check("packet-file:"+row.name,!!sourceFiles[row.name]&&pin(I[sourceFiles[row.name]].body).blob===row.sha);
  check("source:namespace",s.includes("namespace "+namespace)&&s.trimEnd().endsWith("end "+namespace));
  check("source:imports",same(imports(s),P.target.imports));
  check("audit:single-import",same(imports(audit),[module]));
  check("source:options",s.includes("set_option autoImplicit false")&&s.includes("set_option Elab.async false"));
  check("audit:options",audit.includes("set_option autoImplicit false")&&audit.includes("set_option Elab.async false"));
  check("source:no-holes-or-custom-axioms",!/\b(sorry|admit|native_decide|sorryAx|unsafe|axiom)\b/.test(s.replace(/\/-[\s\S]*?-\//g,"").replace(/--[^\n]*/g,"").replace(/#print axioms[^\n]*/g,"")));
  check("audit:no-holes-or-custom-axioms",!/\b(sorry|admit|native_decide|sorryAx|unsafe|axiom)\b/.test(audit.replace(/#print axioms[^\n]*/g,"")));
  const publicDecls=[...s.matchAll(/^theorem\s+(\w+)([\s\S]*?):= by/gm)].map(m=>({name:m[1],type:m[2].trim()}));
  const expected=[
    {name:"actual_fifteen_eleven_five_nine_nine_center_zero",type:"(t : Nat) (d : Nat → Nat) (can : Canonical (orbit 196 t) d 9) (head : wordPrefix (columnSum d 9) 4=[15,11,5,9]) : columnSum d 9 4=0",args:"t d can head"},
    {name:"actual_six_eight_seven_fifteen_width_eleven",type:"(t n : Nat) (d : Nat → Nat) (can : Canonical (orbit 196 t) d n) (head : wordPrefix (columnSum d n) 4=[6,8,7,15]) : 11≤n",args:"t n d can head"}
  ];
  check("contracts:two-public-theorems",publicDecls.length===2&&same(publicDecls.map(x=>x.name),expected.map(x=>x.name)));
  check("contracts:no-new-predicates",!/^def\s/m.test(s)&&P.target.definition_count===0&&P.target.definition_endpoints.length===0);
  check("contracts:plan-counts",P.target.full_theorem_count===2&&packet.full_theorems===2&&packet.predicates===0);
  // Split at declaration boundaries; no dependent parser or theorem execution.
  const starts=[...audit.matchAll(/^example\b/gm)].map(m=>m.index);
  const examplesExact=starts.map((start,i)=>audit.slice(start+7,i+1<starts.length?starts[i+1]:audit.indexOf("#print",start)));
  check("audit:two-complete-examples",examplesExact.length===2);
  for(let i=0;i<expected.length;i++){
    const e=expected[i],decl=publicDecls[i],a=examplesExact[i]||"",at=a.indexOf(":=");
    check("contract:source:"+e.name,!!decl&&norm(decl.type)===norm(e.type));
    check("contract:plan:"+e.name,P.target.theorem_endpoints[i]?.name===namespace+"."+e.name&&norm(P.target.theorem_endpoints[i]?.raw_type||"")===norm(e.type));
    check("contract:audit:"+e.name,at>0&&norm(a.slice(0,at))===norm(e.type));
    check("audit:direct-call:"+e.name,at>0&&norm(a.slice(at+2))===norm("BSixEightSevenFifteenWidthEleven."+e.name+" "+e.args));
  }
  const sourcePrints=[...s.matchAll(/^#print axioms\s+([A-Za-z0-9_.]+)/gm)].map(m=>m[1]);
  const auditPrints=[...audit.matchAll(/^#print axioms\s+([A-Za-z0-9_.]+)/gm)].map(m=>m[1]);
  check("axioms:source-endpoints",same(sourcePrints,expected.map(x=>x.name)));
  check("axioms:audit-endpoints",same(auditPrints,expected.map(x=>namespace+"."+x.name)));
  check("source:one-new-private-scalar",same([...s.matchAll(/^private theorem\s+(\w+)/gm)].map(m=>m[1]),["middle_digit"]));
  const rows={...P.providers,...P.pending_providers,[module]:P.target}, names=Object.keys(rows), roots=new Set(P.standard_runtime_roots);
  check("plan:149-accepted-four-pending",Object.keys(P.providers).length===149&&Object.keys(P.pending_providers).length===4&&P.accepted_provider_count===149&&P.pending_provider_count===4);
  check("plan:154-nodes",names.length===154&&P.node_count===154&&Object.keys(P.graph).length===154);
  check("plan:standard-roots",same(sorted([...roots]),["Lean","Std"]));
  check("plan:disjoint",Object.keys(P.providers).every(m=>!(m in P.pending_providers))&&!(module in P.providers)&&!(module in P.pending_providers));
  check("plan:source-only-target",P.target.status==="SOURCE_ONLY_UNCOMPILED"&&samePin(P.target.source,expectedPins.source)&&samePin(P.target.audit,expectedPins.audit));
  check("plan:zero-new-actions",P.native_actions===0&&P.accepted_provider_replays===0&&P.object_acquisitions===0&&P.p196==="UNDECIDED");
  check("plan:old-plans-unchanged",P.original_parent_plans_unchanged===true&&P.shared_row_metadata_differences.length===0);
  const order=new Map(P.topological_order.map((m,i)=>[m,i]));
  check("plan:complete-distinct-order",P.topological_order.length===154&&order.size===154&&same(sorted(P.topological_order),sorted(names)));
  const edges=[];
  for(const [m,row] of Object.entries(rows)){
    check("graph-row:"+m,same(P.graph[m],row.imports),{imports:row.imports});
    check("row-pins:"+m,!!row.source&&Number.isInteger(row.source.bytes)&&/^[0-9a-f]{64}$/.test(row.source.sha256)&&/^[0-9a-f]{40}$/.test(digest(row.source)||""));
    for(const d of P.graph[m]||[]) {
      if(d.startsWith("P196.")){edges.push([m,d]);check("edge:"+m+" -> "+d,d in rows&&order.has(d)&&order.get(d)<order.get(m));}
      else check("runtime-import:"+m+" -> "+d,roots.has(d));
    }
  }
  check("plan:237-project-edges",edges.length===237&&P.project_edges===237);
  const reach=new Set();
  function visit(m){if(reach.has(m))return;reach.add(m);for(const d of P.graph[m]||[])if(!roots.has(d))visit(d);}
  visit(module);
  check("plan:minimal-reachable-closure",reach.size===154&&names.every(m=>reach.has(m)));
  const inherited={growing:json("growing_plan").providers,prehistory:json("prehistory_plan").providers,accepted131:json("accepted131").providers};
  check("origins:prehistory-plan",P.original_tables.prehistory===I.prehistory_plan.pin.git_blob);
  check("origins:growing-plan",P.original_tables.growing===I.growing_plan.pin.git_blob);
  check("origins:accepted131",samePin(P.original_tables.accepted131,I.accepted131.pin));
  check("origins:generic-map",P.original_tables.accepted_generic_original===I.generic_evidence_map.pin.git_blob);
  for(const [m,row] of Object.entries(P.providers)){
    const origin=P.literal_provider_origins[m]||[];
    if(m==="P196.Direct196Overflow.BOneFiveNineFifteenReturn")check("origin:"+m,same(origin,["original51536"]));
    else check("origin:"+m,origin.length>0&&origin.every(o=>inherited[o]&&same(inherited[o][m],row)),{origins:origin,qualification:"Complete inherited records preserved; no new supplier proof review."});
  }

  const pendingInputs={
    "P196.Direct196Overflow.BSixEightSevenSelectedGrowing":"selected_source",
    "P196.Direct196Overflow.BSixEightSevenFifteenHistory":"saturated_source",
    "P196.Direct196Overflow.BSevenFifteenTwelvePrehistory":"prehistory_source",
    "P196.Direct196Overflow.BSevenFifteenTwelveGrowing":"growing_source"
  };
  for(const [m,key] of Object.entries(pendingInputs)){
    const row=P.pending_providers[m];
    check("pending-source:"+m,!!row&&matches(I[key].body,row.source));
    check("pending-object:"+m,row.object===null&&/SOURCE_ONLY|PENDING/.test(row.verification_status||row.status||""));
    const declared=[...(row.standard_runtime_imports||[]),...row.imports];
    check("pending-imports:"+m,same(sorted(imports(I[key].body)),sorted(declared)));
  }
  const alpha=json("alpha_repair"),alphaPeer=json("alpha_peer");
  check("alpha:plan-record",P.source_repair===I.alpha_repair.pin.git_blob&&alphaPeer.repair_record===I.alpha_repair.pin.git_blob);
  check("alpha:existing-peer",alphaPeer.status==="PASS_SOURCE_DELTA_NATIVE_PENDING"&&alphaPeer.checks.passed===78&&alphaPeer.checks.failed===0&&alphaPeer.checks.assessments===4&&alphaPeer.native_actions===0);
  for(const short of ["selected","saturated"]){
    const row=alpha.rows.find(r=>r.short===short), key=short+"_source", selected=I[key].body;
    check("alpha:selected:"+short,matches(selected,row.selected_source));
    const inverse=selected.replace(/\bsourcePrefix\b/g,"prefix");
    check("alpha:literal-inverse:"+short,matches(inverse,row.original_source)&&(selected.match(/\bsourcePrefix\b/g)||[]).length===row.replacements);
    const pending=P.pending_providers[row.module],peerRow=alphaPeer.source_pins.find(r=>r.module===row.module);
    check("alpha:pending-binding:"+short,samePin(pending.source,row.selected_source)&&samePin(pending.audit,row.unchanged_audit)&&samePin(peerRow.selected,row.selected_source));
  }
  const prePeer=json("prehistory_peer"),growPeer=json("growing_peer");
  check("reuse:prehistory-whole-peer",prePeer.passed===1009&&prePeer.failed===0&&prePeer.assessment_count===24&&samePin(prePeer.source,I.prehistory_source.pin));
  check("reuse:growing-whole-peer",growPeer.counts.passed===1315&&growPeer.counts.failed===0&&growPeer.counts.mathematical_assessments===24&&samePin(growPeer.source,I.growing_source.pin));
  const generic="P196.Direct196Overflow.BOneFiveNineFifteenReturn",g=P.providers[generic],out=json("generic_outcome"),reg=json("generic_registry")[generic],map=json("generic_evidence_map");
  check("generic:exact-original-records",g.original_outcome===I.generic_outcome.pin.git_blob&&g.original_registry===I.generic_registry.pin.git_blob&&g.original_evidence_map===I.generic_evidence_map.pin.git_blob);
  check("generic:individual-acceptance",out.status==="SCOPED_RESEARCH_ACCEPTANCE"&&out.module===generic&&g.recorded_actions===4&&out.actions.length===4&&out.all_actions===4);
  check("generic:source-audit-object",samePin(g.source,reg.source)&&samePin(g.audit,reg.audit)&&samePin(g.object,reg.object)&&samePin(out.source,reg.source)&&samePin(out.audit,reg.audit)&&samePin(out.object,reg.object));
  const gates=["strict-build","official-same-object-replay","imported-axiom-audit","full-type-audit"];
  check("generic:four-original-gates",same(out.actions.map(a=>a.name),gates)&&out.actions.every(a=>a.status==="passed"&&a.exit_code===0&&!a.wall_timeout));
  check("generic:no-batch-completion",map.original_session===51536&&map.collected_exit_code===1&&map.completion===null&&same(map.accepted_targets,[generic])&&map.failed_targets.includes("P196.Direct196Overflow.BSixEightSevenSelectedGrowing"));
  check("generic:qualification-preserved",g.qualification==="ORIGINAL51536_GENERIC_FOUR_GATES_ACCEPTED_OTHER_TARGET_FAILED_NO_BATCH_COMPLETION"&&samePin(map.accepted_registry,I.generic_registry.pin));
  const old=json("historical_checkpoint");
  check("history:checkpoint-exact-subject",old.source===I.source.pin.git_blob&&old.audit===I.audit.pin.git_blob&&old.native_actions===0&&old.global_exclusion_claim===false);
  check("history:older-pending-pin-retained",old.pending_sources.BSixEightSevenFifteenHistory==="4a9abbb8a632988672e713a0041077df8e6d7874"&&P.pending_providers["P196.Direct196Overflow.BSixEightSevenFifteenHistory"].source.git_blob==="e05b6503e4527ff1d533836d996adfbcc51b44cd");
  const suppliers=json("supplier_inputs"),ten=suppliers["P196.Direct196Overflow.BTenEighteenZeroNineReturn"],ports=suppliers["P196.Actual196TwoFourteenPZeroAOneNext"];
  for(const [m,item] of [["P196.Direct196Overflow.BTenEighteenZeroNineReturn",ten],["P196.Actual196TwoFourteenPZeroAOneNext",ports]]){
    check("supplier-full-body:"+m,matches(item.body,item.source)&&samePin(item.source,P.providers[m].source));
  }
  function declaration(body,kind,name){
    const start=body.indexOf(kind+" "+name); if(start<0)return "";
    const rest=body.slice(start),end=rest.slice(1).search(/^(?:private theorem|theorem|def |macro|#print|end )/m);
    return end<0?rest:rest.slice(0,end+1);
  }

  const declarations=[
    ["prehistory-body",declaration(I.prehistory_source.body,"def","FifteenElevenFiveNineHistory"),"4db5c215cabbc307b839c6709e86736a657bf496bd5ad3428547d317554856f2"],
    ["growing-body",declaration(I.growing_source.body,"def","SevenFifteenTwelveGrowingHistory"),"a41cfdde36b8fc6aabfdbef2a1da93797ccc6e386d6755b9ac0173a511e05945"],
    ["saturated-body",declaration(I.saturated_source.body,"def","SixEightSevenFifteenHistory"),"122666d1efcad0727095708ed4ef79e100a26aa74d4a7319c91f12704841b06e"],
    ["ports-body",declaration(ports.body,"def","SixteenAOneNextPorts"),"5cabda05f2f69b57de5e9d877fc1f1ea84a9d6336554a6b9c0a68254db278ee3"],
    ["ng-cell-definition",declaration(ten.body,"private def","NgCell"),"61e68b26fdf96419e13b21724782198b1a747f7aa58c6f6b5eecb6e4788fbbab"],
    ["growing-emission-full-api",declaration(ten.body,"private theorem","growing_emission"),"d62729d337bd847381890efac768c092f81930d8240959c9a404bf97fb2650f0"],
    ["ng-cell-full-api",declaration(ten.body,"private theorem","ng_cell"),"f099f82be70145c8d61e7e900a68692cbf98483799ed31fca36938073978ddca"]
  ];
  for(const [id,body,sha] of declarations) check("declaration:"+id,body.length>0&&pin(body).sha256===sha,{bytes:pin(body).bytes,sha256:sha});
  check("alias:official-construction",s.includes("Lean.mkPrivateNameCore supplier (space ++ n.getId)")&&s.includes(String.fromCharCode(96)+"P196.Direct196Overflow.BTenEighteenZeroNineReturn")&&s.includes(String.fromCharCode(96)+"Direct196Overflow.BTenEighteenZeroNineReturn"));
  check("alias:only-two-existing-helpers",same([...s.matchAll(/accepted687WidthTen\[([a-z_]+)\]/g)].map(m=>m[1]),["growing_emission","ng_cell"]));
  const obtain=[...s.matchAll(/obtain ⟨([\s\S]*?)⟩ :=/g)].map(m=>m[1].replace(/\s+/g,"").split(","));
  const expectedObtain=[
    "_can,_head,_room,_clock,u,U,b,canU,adU,widthU,_roomU,_clockU,bbit,_cornerU,_largerU,middleU,_nextU,mapsU,zeroU,prefixU,_relationU,_low1U,_far1U,_low2U,_far2U,_low3U,_far3U,low4U,far4U,_backU,_outU,_cut1U,_cut2U,_cut3U,_cut4U",
    "_canU,_headU,_bitU,_roomU',_clockU',v,V,a,l,m,z,_canV,adV,widthV,_roomV,_clockV,_nextV,mapsV,ports,prefixV,low4V,_ordersV,_corner7V,_corner8V,_cut1V,_cut2V,_cut3V,_cut4V",
    "_abit,_lbit,mbit,_zbit,_wbound,oneV,_low1V,_low2V,_low3V,_far1V,_far2V,_far3V,_far4V,_rawV,_reverse2V,_reverse3V,_emissionV,_orderV",
    "_xbound,_lowbit,_farbit,_forward,_reverse,balance",
    "_can,_head3,_room,_clock,_bound,_head4,wide,_clock4,r,R,canR,_adR,_roomR,width,_nextR,_mapsR,_oneR,_outerR,_tailR,a,b,_abit,_bbit,_selected,_prefixR,_low1R,_low2R,_low3R,_a1,_b0,_wideR,_clockR,sourceR,_far1R,_far2R,_far3R,_low4R,_far4R,_cut1R,_cut2R,_cut3R,_cut4R,smallFifth,_middleR"
  ].map(t=>t.split(","));
  check("destructuring:five-complete-patterns",obtain.length===5);
  for(let i=0;i<expectedObtain.length;i++)check("destructuring:pattern-"+i,same(obtain[i],expectedObtain[i]),{fields:expectedObtain[i].length});
  const bindings=[
    ["first-parent-same-witness","actual_fifteen_eleven_five_nine_history t 9 d can head"],
    ["second-parent-same-witness","actual_seven_fifteen_twelve_growing_history (t-1) 9 b u bbit canU prefixU"],
    ["width-eight","have V8 : V=8 := by omega"],
    ["outer-carry","change carry q 8=1 at oneV"],
    ["physical-low-four","change carry q 4=m at low4V"],
    ["physical-reflection","have reflect := adV.2.2.2.1 3 (by decide)\n  change q 3=q 4 at reflect"],
    ["growing-center","accepted687WidthTen[growing_emission] q 8 4 adV\n    (by decide) (by decide) oneV"],
    ["growing-map","p 4 = nextColumns q 8 4 := (mapsV 4 (by decide)).symm"],
    ["inherited-center-bound","have bound : p 4≤8 := (middleU rfl).1"],
    ["low-carry-zero","have low0 : carry p 4=0 := low4U.trans b0"],
    ["far-carry-zero","have high0 : carry p 5=0 := far4U"],
    ["nongrowing-center","accepted687WidthTen[ng_cell] p 9 4 0 0 (columnSum d 9 4)\n    adU (by decide) zeroU low0 far4U (mapsU 4 (by decide))"],
    ["nongrowing-balance","change columnSum d 9 4+10*(carry p 5+0)=2*p 4+0+carry p 4 at balance"],
    ["saturated-same-witness","actual_six_eight_seven_fifteen_history t n d can head"],
    ["width-ten-case","have n10 : n=10 := by omega\n    have R9 : R=9 := by omega"],
    ["small-fifth-bound","have lower := smallFifth (Or.inl R9)"],
    ["same-predecessor-clock","actual_fifteen_eleven_five_nine_nine_center_zero (t-1) r\n      (by simpa only [R9] using canR) (by simpa only [R9] using sourceR)"]
  ];
  for(const[id,text]of bindings)check("proof-binding:"+id,norm(s).includes(norm(text)));

  const scalarCases=[];
  for(let b=0;b<2;b++)for(let m=0;m<2;m++){
    const w=5*b+9*m,lhs=2*((w+m)%10),rhs=10*b;
    const row={b,m,source_fourth:w,shared_carry:m,growing_center:lhs,ten_times_b:rhs};
    scalarCases.push(row);check("scalar:middle-"+b+"-"+m,lhs===rhs,row);
  }
  check("scalar:bound-selects-b-zero",scalarCases.filter(r=>r.growing_center<=8).every(r=>r.b===0));
  check("indices:width-eight-middle",8-1-3===4&&8-4===4&&4-1===3);
  check("indices:width-nine-middle",9-4===5&&4+1===5&&9-(4+1)===4);
  check("arithmetic:nongrowing-center-zero",2*0+0+0-10*(0+0)===0);
  check("arithmetic:width-ten-forces-parent-nine",10-1===9&&9+1===10);
  check("arithmetic:terminal-contradiction",!(10<=0));
  return {
    schema:"p196.six-eight-seven-width-eleven.actual-review-checks.v1",
    status:checks.every(c=>c.passed)?"PASS_SOURCE_API_REVIEW_NATIVE_PENDING":"REVIEW_FINDINGS",
    scope:"Independent text/source/API/finite scalar and recorded-authority review. No Lean proof action.",
    subject:{module,source:expectedPins.source,audit:expectedPins.audit,plan:expectedPins.plan},
    counts:{checks:checks.length,passed:checks.filter(c=>c.passed).length,failed:checks.filter(c=>!c.passed).length,
      full_theorems:2,new_predicates:0,axiom_endpoints:2,accepted_providers:149,pending_providers:4,nodes:154,project_edges:237},
    scalar_cases:scalarCases,checks,
    findings:checks.filter(c=>!c.passed),
    native_actions:0,accepted_provider_builds:0,accepted_provider_replays:0,raw_provider_objects_read:0,
    limitations:[
      "Static and arithmetic checks do not establish Lean elaboration or kernel acceptance.",
      "Four parent modules remain pending exactly as frozen in the final dependency plan.",
      "Existing complete parent-source peers are reused; accepted provider proof bodies are not replayed.",
      "The generic15915 individual original acceptance does not imply completion of its failed containing cohort.",
      "The historical checkpoint is retained unchanged and predates the final dependency plan."
    ]
  };
}

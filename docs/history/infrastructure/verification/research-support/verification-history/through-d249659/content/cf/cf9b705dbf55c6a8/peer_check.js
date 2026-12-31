function review(I, H) {
  const checks=[];
  const ck=(name,pass,detail={})=>checks.push({name,pass:!!pass,detail});
  const same=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
  const blob=p=>p.git_blob||p.blob;
  const pin=(name,body,p)=>ck(name,typeof body==="string"&&H.utf8(body).length===p.bytes&&H.sha256(body)===p.sha256,{blob:blob(p),bytes:p.bytes,sha256:p.sha256});
  const P=JSON.parse(I.plan_text), B=JSON.parse(I.origin_plan_text), M=JSON.parse(I.author_map_text);
  const OM=JSON.parse(I.origin_author_map_text), PM=JSON.parse(I.origin_peer_map_text), PR=JSON.parse(I.origin_peer_report_text);
  const S=I.source,A=I.audit, target="P196.Direct196Overflow.BSixteenSeventeenThirteenFourthBound";
  const space="Direct196Overflow.BSixteenSeventeenThirteenFourthBound";
  const endpoint="actual_sixteen_seventeen_thirteen_fourth_ge_five";
  const compress=s=>s.replace(/\s+/g,"");
  const strip=s=>s.replace(/\/-[\s\S]*?-\//g,"").replace(/--[^\n]*/g,"");
  const imports=s=>[...s.matchAll(/^import\s+([A-Za-z0-9_.]+)/gm)].map(m=>m[1]);
  const declaration=(s,n)=>{
    const m=new RegExp("^(?:private )?(?:theorem|def|lemma) "+n+"\\b","m").exec(s);
    if(!m)return null;
    const rest=s.slice(m.index+m[0].length);
    const end=/\n(?:private |protected |noncomputable )?(?:theorem|def|lemma|macro|namespace|end)\b|\n#print\b/.exec(rest);
    return s.slice(m.index,end?m.index+m[0].length+end.index:s.length).trimEnd();
  };
  pin("candidate source exact",S,I.pins.source);
  pin("full1 audit exact",A,I.pins.audit);
  pin("selected plan exact",I.plan_text,I.pins.plan);
  pin("author map exact",I.author_map_text,I.pins.author_map);
  pin("original151 plan exact",I.origin_plan_text,I.pins.origin_plan);
  pin("original author map exact",I.origin_author_map_text,I.pins.origin_author_map);
  pin("prior distinct peer map exact",I.origin_peer_map_text,I.pins.origin_peer_map);
  pin("prior distinct peer report exact",I.origin_peer_report_text,I.pins.origin_peer_report);
  ck("selected target source joins received identity",blob(P.target.source)===blob(I.pins.source)&&P.target.source.bytes===I.pins.source.bytes&&P.target.source.sha256===I.pins.source.sha256);
  ck("selected target audit joins received identity",blob(P.target.audit)===blob(I.pins.audit)&&P.target.audit.bytes===I.pins.audit.bytes&&P.target.audit.sha256===I.pins.audit.sha256);
  ck("original map binds literal151 plan",same(OM.dependency_plan,I.pins.origin_plan));
  ck("prior peer binds same original plan",blob(PM.plan)===blob(I.pins.origin_plan)&&blob(PR.plan)===blob(I.pins.origin_plan));
  ck("prior peer is complete source review only",PM.checks===83&&PM.failures===0&&PM.assessments===8&&PR.status==="SOURCE_REVIEW_PASS_NATIVE_PENDING"&&PR.native_actions===0);
  const originalPayloads={...I.author_payloads,"BSixteenSeventeenThirteenFourthBound.lean":S,"BSixteenSeventeenThirteenFourthBound.full1.audit.lean":A,"dependency_plan.json":I.plan_text};
  ck("all author payloads included",M.files.length===8&&M.files.every(p=>typeof originalPayloads[p.path]==="string"));
  for(const p of M.files)pin("author payload "+p.path,originalPayloads[p.path],p);
  const AI=JSON.parse(I.author_payloads["author_inputs.json"]);
  ck("author embedded inputs identical",AI.source===S&&AI.audit===A&&same(AI.plan,P)&&same(AI.basePlan,B));
  ck("candidate module source-only",P.target.module===target&&P.target.status==="SOURCE_ONLY_UNCOMPILED"&&P.target.object===null);
  ck("candidate full1 no predicates",P.target.full_theorem_assertions===1&&P.target.predicate_definitions===0&&P.target.predicate_body_assertions===0);
  ck("one public theorem and no definitions",same([...strip(S).matchAll(/^theorem\s+(\w+)/gm)].map(m=>m[1]),[endpoint])&&!/^(?:noncomputable )?def\s/m.test(strip(S)));
  ck("no introduced proof holes or custom axioms",!/\b(?:sorry|admit|axiom|native_decide|implemented_by|unsafe)\b/.test(strip(S)));
  ck("no bare unavailable by_contra or reserved prefix binder",!/\bby_contra\b/.test(strip(S))&&!/\b(?:have|let|intro)\s+prefix\b/.test(strip(S)));
  const fullHeader="theorem "+endpoint+" (t n v : Nat) (d : Nat → Nat) (can : Canonical (orbit 196 t) d n) (head : wordPrefix (columnSum d n) 4=[16,17,13,v]) : 5≤v";
  const pub=declaration(S,endpoint);
  ck("entire public header canonical/head only",pub!==null&&compress(pub.slice(0,pub.indexOf(":= by"))).replace(/\s+/g,"")===compress(fullHeader));
  const auditAssertion="#check (@"+space+"."+endpoint+" : ∀ (t n v : Nat) (d : Nat → Nat), Canonical (orbit 196 t) d n → wordPrefix (columnSum d n) 4=[16,17,13,v] → 5≤v)";
  ck("full imported type assertion exact",compress(A).includes(compress(auditAssertion)));
  ck("audit has only selected module import",same(imports(A),[target]));
  ck("audit namespaces cover complete type",A.includes("open Lychrel196 DecimalDigits SevenColumnProjection"));
  ck("both single axiom prints complete",same([...S.matchAll(/^#print axioms (.+)$/gm)].map(m=>m[1]),[endpoint])&&same([...A.matchAll(/^#print axioms (.+)$/gm)].map(m=>m[1]),[space+"."+endpoint]));
  ck("target endpoints literal",same(P.target.axiom_endpoints,[space+"."+endpoint]));
  ck("imports exactly declared",same(imports(S),P.target.imports));
  ck("explicit Lean import for private names",imports(S)[0]==="Lean");
  const mods=Object.keys(P.providers), bmods=Object.keys(B.providers);
  ck("151 literal inherited provider keys",mods.length===151&&same(mods,bmods));
  for(const n of mods)ck("literal provider row "+n,same(P.providers[n],B.providers[n]));
  ck("all authority bindings literal",same(P.provider_bindings,B.provider_bindings)&&same(P.authority_tables,B.authority_tables));
  ck("historical qualifications preserved",B.qualifications.slice(0,-1).every(q=>P.qualifications.includes(q))&&P.qualifications.length===B.qualifications.length);
  ck("duplicate-execution correction preserved",same(P.duplicate_execution_correction,B.duplicate_execution_correction));
  ck("no pending16813 dependency",!P.providers[B.target.module]&&!imports(S).includes(B.target.module)&&P.derivation.no_dependency_on_pending_16813===true);
  ck("counts151/152 and zero pending",P.provider_count===151&&P.accepted_provider_count===151&&P.pending_provider_count===0&&P.p196_graph_nodes===152);
  const graph=P.graph, nodes=Object.keys(graph);
  for(const n of mods)ck("unchanged import graph "+n,same(graph[n],B.graph[n])&&same(graph[n],P.providers[n].imports));
  ck("only new graph target",nodes.length===152&&nodes.every(n=>mods.includes(n)||n===target)&&same(graph[target],imports(S)));
  const roots=[...new Set(Object.values(graph).flat().filter(n=>!n.startsWith("P196.")))].sort();
  ck("standard roots only Lean/Std",same(roots,["Lean","Std"])&&same([...P.standard_runtime_roots].sort(),roots));
  const seen=new Set(), active=new Set(), errors=[];
  function visit(n) {
    if(!n.startsWith("P196."))return;
    if(active.has(n)){errors.push("cycle "+n);return;}
    if(seen.has(n))return;
    if(!graph[n]){errors.push("missing "+n);return;}
    active.add(n);for(const d of graph[n])visit(d);active.delete(n);seen.add(n);
  }
  visit(target);
  ck("exact reachable acyclic graph",errors.length===0&&seen.size===152&&nodes.every(n=>seen.has(n)),{nodes:seen.size,errors});
  const projectEdges=Object.values(graph).flat().filter(n=>n.startsWith("P196.")).length;
  ck("235 project import edges",projectEdges===235&&P.project_import_edges===235);
  const order=P.topological_order, positions=Object.fromEntries(order.map((n,i)=>[n,i]));
  ck("complete valid topological order",order.length===152&&new Set(order).size===152&&nodes.every(n=>Object.hasOwn(positions,n))&&nodes.every(n=>graph[n].every(d=>!d.startsWith("P196.")||positions[d]<positions[n])));
  ck("no new execution or object acquisition claims",P.native_actions===0&&P.accepted_provider_rebuilds===0&&P.accepted_provider_replays===0&&P.object_acquisitions===0);
  const supplierModules=Object.keys(I.supplier_sources);
  ck("six complete directly consulted supplier sources",supplierModules.length===6);
  for(const n of supplierModules) {
    pin("complete accepted source "+n,I.supplier_sources[n],P.providers[n].source);
    ck("actual consulted source imports "+n,same(imports(I.supplier_sources[n]),P.providers[n].imports));
  }
  ck("ten complete consulted API declarations",I.consulted_apis.length===10);
  for(const api of I.consulted_apis)ck("literal complete API "+api.name,declaration(I.supplier_sources[api.module],api.name)===api.body);
  const api=n=>I.consulted_apis.find(x=>x.name===n).body;
  ck("width helper has no age premise",compress(api("actual_room_five_of_three")).includes(compress("(outer : a≠c) (middle : b≠c) : 5≤n"))&&!/\(.*(?:1<t|2≤t)/.test(api("actual_room_five_of_three").split(":= by")[0]));
  ck("width helper called at unequal16/17/13",S.includes("t n 16 17 13 d can head3 (by decide) (by decide)")&&16!==13&&17!==13);
  ck("inverse domain excludes only nine",compress(api("nongrowing_inverse_unique")).includes(compress("(hv : 1 ≤ v) (hV : v ≤ 17) (hne : v ≠ 9)")));
  const inverseCalls=[...S.matchAll(/nongrowing_inverse_unique (\d+) a(\d) (\d+) (\d+) z\d/g)].map(m=>m.slice(1).map(Number));
  const expectedCalls=[[16,0,0,0],[17,1,0,0],[13,2,0,1],[8,0,0,0],[8,1,0,0],[16,2,0,0],[4,0,0,0],[4,1,0,0],[8,2,0,0]];
  ck("all nine old inverse calls exact",same(inverseCalls,expectedCalls)&&inverseCalls.every(([v,,x,y])=>v>=1&&v<=17&&v!==9&&x<2&&y<2));
  ck("uncons retains reverse carry and full tail",compress(api("nongrowing_uncons")).includes(compress("SevenColumn.carry a z = y ∧ v = lowDigit a x + lowDigit a z ∧ NoOverflow p r (SevenColumn.carry a x) z")));
  ck("actual relation supplies same canonical row/width/map",compress(api("actual_nongrowing_four_relation")).includes(compress("∃ e K, Canonical (orbit 196 (t-1)) e K ∧ K = L ∧ nextWidth (columnSum e K) K = L ∧ (∀ i, i < L → nextColumns (columnSum e K) K i = columnSum d L i)")));
  ck("actual relation requires own width5",api("actual_nongrowing_four_relation").split(":= by")[0].includes("(hL : 5 ≤ L)"));
  const actualCalls=[...S.matchAll(/actual_nongrowing_four_relation t n (\d+) (\d+) (\d+) v d room can head mode/g)].map(m=>m.slice(1).map(Number));
  ck("exact three actual same-row descents",same(actualCalls,[[4,4,8],[8,8,16],[16,17,13]])&&[...S.matchAll(/⟨r,R,canR,width,_next,_maps,_outer,no⟩/g)].length===3);
  ck("terminal receives returned row and own width",compress(S).includes(compress("accepted161713High[actual_five_family_two_two_four_two_impossible] (t-1) R r (by omega) canR headR")));
  ck("middle calls retain returned row",compress(S).includes(compress("actual_four_four_eight_bounded_impossible (t-1) R E r (by omega) lowE highE canR headE"))&&compress(S).includes(compress("actual_eight_eight_sixteen_bounded_impossible (t-1) R D r (by omega) lowD highD canR headD")));
  ck("CP162 terminal exact head and width only",compress(api("actual_five_family_two_two_four_two_impossible").split(":= by")[0])===compress("private theorem actual_five_family_two_two_four_two_impossible (t L : Nat) (d : Nat → Nat) (hL : 5 ≤ L) (hd : Canonical (orbit 196 t) d L) (hp : wordPrefix (columnSum d L) 4 = [2,2,4,2]) : False"));
  ck("existing first-mode header has no extra argument",compress(api("five_family_head_sixteen_mode").split(":= by")[0]).includes(compress("(v w x : Nat) (q : Nat → Nat) (K : Nat) (ha : Admissible K q) (_hK : 4 ≤ K) (hp : wordPrefix (nextColumns q K) 4 = [16,v,w,x]) : DecimalDigits.carry q K = 0")));
  ck("accepted eight-eight guard satisfied at16",S.includes("five_family_eight_eight_high_growing_impossible 16 v (by decide)")&&16>=11&&api("five_family_eight_eight_high_growing_impossible").includes("(hv : 11 ≤ v)"));
  ck("accepted equal-head guard satisfied forE4/5",compress(S).includes(compress("five_family_equal_head_small_fourth_growing_impossible 4 8 v (by decide) (by decide) (by omega)"))&&[4,5].every(E=>1<=8&&8<=8&&E+1<8));
  const aliasSpecs=[
    ["accepted161713Ten","P196.Direct196Overflow.BTenEighteenZeroNineReturn","Direct196Overflow.BTenEighteenZeroNineReturn",["actual_room_five_of_three"]],
    ["accepted161713High","P196.Actual196TwoFourteenOuterOneZeroFiveFamilySixteenHighFourthObstruction","Actual196TwoFourteenOuterOneZero",["five_family_head_sixteen_mode","actual_five_family_two_two_four_two_impossible"]]
  ];
  for(const [alias,module,ns,uses] of aliasSpecs) {
    ck("official private-name alias "+alias,S.includes('macro "'+alias+'[" n:ident "]" : term => do\n  let supplier := '+String.fromCharCode(96)+module+"\n  let space := "+String.fromCharCode(96)+ns)&&S.includes("Lean.mkPrivateNameCore supplier (space ++ n.getId)")&&I.supplier_sources[module].includes("namespace "+ns));
    ck("exact private alias endpoints "+alias,same([...S.matchAll(new RegExp(alias+"\\[(\\w+)\\]","g"))].map(m=>m[1]).sort(),uses.slice().sort())&&uses.every(n=>api(n).startsWith("private theorem ")));
  }
  const sourceLemmas=["sixteen_seventeen_thirteen_small_source","eight_eight_sixteen_bounded_source","four_four_eight_bounded_source"];
  ck("only three new local inverse lemmas",sourceLemmas.every(n=>declaration(S,n)!==null));
  ck("all last-cell numeric projections unfolded",sourceLemmas.every(n=>declaration(S,n).includes("simp only [SevenColumn.carry,SevenColumn.lowDigit] at hy hvLast")));
  ck("both conjunctive bounds split explicitly",sourceLemmas.slice(0,2).every(n=>declaration(S,n).includes("constructor <;> omega")));
  ck("neutral last cells not forced through unique inverse",sourceLemmas.every(n=>declaration(S,n).includes("obtain ⟨D,z,s4,hs3,hD,hz,hy,hvLast,tail3⟩ := nongrowing_uncons tail2")));
  const inputCells=[];
  function inverse(word) {
    let rows=[{source:[],lower:[0],upper:[0]}];
    for(const output of word) {
      const next=[];
      for(const row of rows) {
        const low=row.lower.at(-1), high=row.upper.at(-1);
        for(let digit=0;digit<=18;digit++)for(let far=0;far<=1;far++) {
          if(Math.floor((digit+far)/10)!==high)continue;
          if((digit+low)%10+(digit+far)%10!==output)continue;
          next.push({source:[...row.source,digit],lower:[...row.lower,Math.floor((digit+low)/10)],upper:[...row.upper,far]});
        }
      }
      rows=next;
    }
    return rows;
  }
  const specs=[
    {prefix:[16,17,13],input:[0,1,2,3,4],head:[8,8,16],fourths:[9,10,10,11,11]},
    {prefix:[8,8,16],input:[9,10,11],head:[4,4,8],fourths:[4,5,5]},
    {prefix:[4,4,8],input:[4,5],head:[2,2,4],fourths:[2,2]}
  ];
  for(const spec of specs) for(let i=0;i<spec.input.length;i++) {
    const word=[...spec.prefix,spec.input[i]], rows=inverse(word);
    inputCells.push({word,rows});
    ck("independent full scalar states "+word.join(","),rows.length===1&&same(rows[0].source,[...spec.head,spec.fourths[i]]),{rows});
  }
  const wrapped=inputCells.find(x=>same(x.word,[16,17,13,0])).rows[0];
  ck("wrappedD9/far1 case retained",same(wrapped.source,[8,8,16,9])&&wrapped.lower.at(-1)===1&&wrapped.upper.at(-1)===1);
  ck("last reflected bits not merged",inputCells.filter(x=>same(x.word.slice(0,3),[4,4,8])).map(x=>x.rows[0].upper.at(-1)).join(",")==="0,1");
  const outside=inverse([16,17,13,9]), outside2=inverse([8,8,16,14]), outside3=inverse([4,4,8,7]);
  ck("v9 not excluded by these new bounds",outside.some(r=>same(r.source,[8,8,16,14]))&&outside2.some(r=>same(r.source,[4,4,8,7]))&&outside3.length>0&&!(7+1<8),{outside,outside2,outside3});
  const assessments=[
    {topic:"Public scope",result:"The single complete public type has only Canonical(orbit 196 t) and the exact four-column head. It proves the lower bound 5<=v without a public age or width premise. The full imported typed #check and both axiom-print endpoints match exactly."},
    {topic:"Derived width and clocks",result:"The accepted unequal-reflection helper applies to 16!=13 and17!=13, deriving n>=5. Each actual NG relation returns its own canonical predecessor at t-1 and equal width. The relation itself supplies the required positivity internally; no 101-time or other external age hypothesis is introduced."},
    {topic:"First mode and inverse",result:"The accepted head16 mode forces NG. The three accepted unique inverses apply only to16,17,13, all in1..17 and different from9. The final original equations retain D9 at current v0 and give D in9..11; neither a final carry bit nor the wrap at9 is discarded."},
    {topic:"Second mode and inverse",result:"The existing growing-eight-eight exclusion is used at third16>=11. The SAME8816D predecessor returns SAME448E with E4/5. The output9 last cell is handled directly with the original NoOverflow equations, not an inverse theorem that excludes9."},
    {topic:"Third mode and terminal",result:"The accepted equal-head growing exclusion applies with A4,third8,E4/5 because E+1<8. The SAME448E row has NG source2242. The existing CP162 terminal requires width>=5 and no extra clock/fourth assumption, exactly supplied on that final canonical row."},
    {topic:"SAME witness preservation",result:"All three calls apply to the returned canonical witness and width. No head-only replacement row is selected, and no independently unpacked existential is equated. The proof needs an obstruction rather than an exported history; the complete maps are returned by each accepted relation but need not be restated in the public inequality."},
    {topic:"API and namespace correctness",result:"Ten used declarations were inspected in six complete accepted sources. Selective opens use actual namespaces, including EighteenZeroReturn. The two private-name macros specify the exact defining module and namespace. The existing2242 proof and growing restrictions are consumed directly, with zero new proof credit."},
    {topic:"Dependency qualification",result:"All151 complete provider records, their graph edges, authority tables, bindings and inherited qualifications are literal from the reviewed16813 plan. The new target has152 reachable acyclic project nodes and235 project edges, with Lean/Std as standard roots. Pending16813 is not imported. Historical CP162 three-gate and inherited-custody limits are preserved without an upgrade or provider replay."},
    {topic:"Independence and native limit",result:"The reviewer did not author the new candidate. Prior authorship of the accepted BTenEighteenZeroNineReturn supplier is disclosed; this review does not re-prove or independently reaccept it. All checks are pure text, identity, graph and bounded original-equation arithmetic. Lean elaboration, kernel replay and native acceptance remain pending."}
  ];
  const failed=checks.filter(x=>!x.pass);
  return {
    schema:"p196.peer161713.distinct-whole-source-api.v1",
    status:failed.length?"REVIEW_FINDINGS":"PASS_SOURCE_API_NATIVE_PENDING",
    reviewer:I.review_disclosure.reviewer, candidate_author:I.review_disclosure.candidate_author,
    source:I.pins.source,audit:I.pins.audit,plan:I.pins.plan,author_packet:I.pins.author_map,
    checks,passed:checks.length-failed.length,failures:failed,assessments,
    provider_count:151,node_count:seen.size,project_edges:projectEdges,
    scalar_tables:inputCells,
    complete_source_count:supplierModules.length,consulted_api_count:I.consulted_apis.length,
    disclosure:I.review_disclosure,
    native_actions:0,accepted_provider_rebuilds:0,accepted_provider_replays:0,object_acquisitions:0,source_edits:0
  };
}
return review;
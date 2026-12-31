function check(I,H) {
  const checks=[];const ck=(name,pass,detail={})=>checks.push({name,pass:!!pass,detail});
  const eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
  const compact=s=>s.replace(/\s+/g,"");
  const pin=(name,s,p)=>ck(name,H.utf8(s).length===p.bytes&&H.sha256(s)===p.sha256,{bytes:p.bytes,sha256:p.sha256,blob:p.git_blob||p.blob});
  const imports=s=>[...s.matchAll(/^import (\S+)/gm)].map(m=>m[1]);
  function declaration(s,n){const m=new RegExp("^(?:private )?(?:def|theorem) "+n+"\\b","m").exec(s);if(!m)return null;const tail=s.slice(m.index+m[0].length),e=/\n(?:private )?(?:def|theorem|macro|end)\b|\n#print\b/.exec(tail);return s.slice(m.index,e?m.index+m[0].length+e.index:s.length).trimEnd();}
  const S=I.source,A=I.audit,P=JSON.parse(I.plan_text),B=JSON.parse(I.original_chain_plan_text),Q=JSON.parse(I.original15327_plan_text);
  const target=Object.values(P.targets)[0],module=target.module,space=module.slice(5),publicNames=I.contracts.theorems.map(x=>x.name);
  pin("complete selected source",S,I.pins.source);pin("complete full5/predicate audit",A,I.pins.audit);pin("complete selected plan",I.plan_text,I.pins.plan);
  ck("source identity bound in target",target.source.git_blob===I.pins.source.git_blob&&target.source.sha256===I.pins.source.sha256&&target.source.bytes===I.pins.source.bytes);
  ck("audit identity bound in target",target.audit.git_blob===I.pins.audit.git_blob&&target.audit.sha256===I.pins.audit.sha256&&target.audit.bytes===I.pins.audit.bytes);
  ck("source-only status and null object",target.status==="SOURCE_ONLY_UNCOMPILED"&&target.object===null);
  ck("five public theorems",eq([...S.matchAll(/^theorem (\w+)/gm)].map(m=>m[1]),publicNames)&&publicNames.length===5);
  ck("one expanded predicate",eq([...S.matchAll(/^def (\w+)/gm)].map(m=>m[1]),["SixNineFiveNineFifthAt"])&&target.predicate_count===1);
  ck("target imports match source",eq(imports(S),target.imports));
  ck("only two direct research parents plusLean",eq(imports(S),["Lean","P196.Direct196Overflow.BFiveSixFiveNineTerminalReturn","P196.Direct196Overflow.BFifteenThreeTwoSevenReturn"]));
  ck("no proof holes or custom axioms",!/\b(?:sorry|admit|axiom|native_decide|implemented_by|unsafe)\b/.test(S.replace(/\/-[\s\S]*?-\//g,"").replace(/--[^\n]*/g,"")));
  ck("no unavailable by_contra or reserved binder",!/\bby_contra\b/.test(S)&&!/\b(?:have|let|intro)\s+prefix\b/.test(S));
  ck("audit imports exact target",eq(imports(A),[module]));
  ck("six typed audit assertions",([...A.matchAll(/^#check /gm)]).length===6);
  for(const t of I.contracts.theorems){
    ck("whole public header "+t.name,declaration(S,t.name)?.split(":= by")[0].trimEnd()===t.header);
    ck("full imported type "+t.name,compact(A).includes(compact("#check (@"+space+"."+t.name+" : "+t.audit_type+")")));
  }
  const def=declaration(S,"SixNineFiveNineFifthAt");
  ck("entire predicate declaration",def===I.contracts.definition.full_declaration);
  ck("entire predicate body asserted by rfl",A.includes("("+I.contracts.definition.rhs+") := rfl"));
  ck("predicate type assertion",compact(A).includes(compact("#check (@"+space+".SixNineFiveNineFifthAt : Nat → Nat → (Nat → Nat) → Prop)")));
  const endpoints=[...publicNames,"SixNineFiveNineFifthAt"].map(x=>space+"."+x);
  ck("all source axiom prints exact",eq([...S.matchAll(/^#print axioms (\S+)/gm)].map(m=>m[1]),endpoints));
  ck("all audit axiom prints exact",eq([...A.matchAll(/^#print axioms (\S+)/gm)].map(m=>m[1]),endpoints));
  for(const n of ["previous_six_nine_five_nine_fifth","actual_six_nine_five_nine_fifth_bounds","actual_fourteen_ten_four_five_impossible","actual_five_six_five_nine_impossible"]){
    const h=declaration(S,n).split(":= by")[0];
    ck("canonical/head-only entrance "+n,h.includes("(t n : Nat) (d : Nat → Nat)")&&h.includes("(can : Canonical (orbit 196 t) d n)")&&h.includes("(head : wordPrefix (columnSum d n) 4=")&&!/\((?:room|age|bit|positive|width)\b/.test(h));
  }
  ck("all153 inherited accepted rows literal",Object.keys(P.providers).length===153&&eq(P.providers,B.providers));
  for(const [m,r] of Object.entries(P.providers))ck("literal accepted row "+m,eq(r,B.providers[m]));
  ck("all original pending rows literal",Object.entries(B.pending_providers).every(([m,r])=>eq(P.pending_providers[m],r)));
  for(const r of B.targets)ck("old target retained literally as pending "+r.module,eq(P.pending_providers[r.module],r));
  for(const [m,r] of Object.entries(Q.targets))ck("15327 target retained literally as pending "+m,eq(P.pending_providers[m],r));
  ck("all13115327 accepted rows are literal subset",Object.entries(Q.providers).length===131&&Object.entries(Q.providers).every(([m,r])=>eq(P.providers[m],r)));
  ck("exact153accepted/10pending/1target counts",P.accepted_provider_count===153&&P.pending_provider_count===10&&P.target_count===1&&P.node_count===164);
  ck("original qualifications preserved",eq(P.inherited_qualification,B.qualification)&&eq(P.inherited_parent_plans,B.parent_plans)&&eq(P.inherited_parent_maps,B.parent_maps)&&eq(P.inherited_parent_source_peers,B.parent_source_peers));
  ck("M203 qualification preserved",eq(P.M203_qualification_map,B.M203_qualification_map)&&eq(P.M203_union143,B.M203_union143));
  const all={...P.providers,...P.pending_providers,...P.targets},graph=P.graph;
  for(const[m,r]of Object.entries(all))ck("graph row equals exact import list "+m,eq(graph[m],r.imports));
  const seen=new Set(),active=new Set(),order=[],errors=[];
  function visit(m){if(!m.startsWith("P196."))return;if(active.has(m)){errors.push("cycle "+m);return;}if(seen.has(m))return;if(!graph[m]){errors.push("missing "+m);return;}active.add(m);for(const d of graph[m])visit(d);active.delete(m);seen.add(m);order.push(m);}
  visit(module);
  ck("minimal complete acyclic graph",errors.length===0&&seen.size===164&&Object.keys(graph).length===164&&Object.keys(all).every(m=>seen.has(m)),{errors,nodes:seen.size});
  ck("topological order exactly recomputed",eq(order,P.topological_order));
  const edges=Object.values(graph).flat().filter(x=>x.startsWith("P196.")).length;
  ck("254 project import edges",edges===254&&P.project_import_edges===254);
  ck("Lean/Std standard roots only",eq([...new Set(Object.values(graph).flat().filter(x=>!x.startsWith("P196.")))].sort(),["Lean","Std"]));
  ck("no native/provider operations",P.native_actions===0&&P.checker_actions===0&&P.accepted_provider_rebuilds===0&&P.accepted_provider_replays===0&&P.object_acquisitions===0&&P.restoration_actions===0&&P.original_transition_queries===0);
  for(const [m,p]of Object.entries(I.complete_parent_sources_and_audits)){
    pin("complete pending parent source "+m,p.source,p.record.source);pin("complete pending parent audit "+m,p.audit,p.record.audit);
    ck("pending parent record exact "+m,eq(p.record,P.pending_providers[m]));
    ck("pending parent actual imports "+m,eq(imports(p.source),p.record.imports));
  }
  for(const [m,p]of Object.entries(I.complete_accepted_sources)){
    pin("complete used accepted source "+m,p.source,p.record.source);
    ck("accepted supplier whole record exact "+m,eq(p.record,P.providers[m]));
    ck("actual supplier import list "+m,eq(imports(p.source),p.record.imports));
  }
  for(const a of I.accepted_apis)ck("complete accepted API "+a.name,declaration(I.complete_accepted_sources[a.module].source,a.name)===a.body);
  for(const a of I.parent_apis)ck("complete pending-parent API "+a.name,declaration(I.complete_parent_sources_and_audits[a.module].source,a.name)===a.body);
  ck("five accepted and nine parent API bodies",I.accepted_apis.length===5&&I.parent_apis.length===9);
  const inv=I.definition_inverse;
  ck("parent definition inverse exact",inv.old_definition===inv.restored_definition&&inv.new_definition===def);
  ck("old6959 complete witness one literal conjunct",def.includes("("+inv.old_witness_body+") ∧")&&def.indexOf("("+inv.old_witness_body+") ∧")===def.lastIndexOf("("+inv.old_witness_body+") ∧"));
  const ext=declaration(S,"extend_six_nine_five_nine_history");
  ck("only supplied6959 history unpacked",ext.includes("rcases history with ⟨canD,headD,oldRoomD,oldClockD,r,R,f,whole⟩")&&!ext.includes("previous_six_nine_five_nine_selected")&&!ext.includes("previous_columns"));
  ck("exact original r/R/f returned",ext.includes("have wholeSaved := whole")&&ext.includes("⟨canD,headD,oldRoomD,oldClockD,r,R,f,wholeSaved,earlierSaved,"));
  ck("15327 applied once to supplied r/R",([...ext.matchAll(/previous_fifteen_three_two_seven/g)]).length===1&&ext.includes("(t-1) R r canR headR"));
  ck("entire15327 history returned",ext.includes("have earlierSaved := earlier")&&def.includes("FifteenThreeTwoSevenEarlierAt\n      (t-1) R r"));
  ck("two distinct final bits retained",ext.includes("r,R,f,whole")&&ext.includes("e,K,b,c,g,")&&ext.includes("gbit")&&def.includes("(f=0 → columnSum r R 4=9 ∧ columnSum d n 4=16)"));
  ck("same s/S fifth emitted from same e/K",ext.includes("have outE := mapsE 4 (by omega)")&&ext.includes("columnSum s S 4=\n        lowDigit (columnSum e K 4) c+lowDigit (7+9*c) g"));
  ck("accepted general lower reused with retained reverse",ext.includes("7 c (columnSum s S 4) (columnSum e K 4) g cbit gbit backE fifthEmission"));
  ck("original NG cell at same fifth",ext.includes("(columnSum s S) S 4 1 0 (columnSum r R 4)")&&ext.includes("zeroS lowS4 farS4 (mapsS 4 (by omega))"));
  ck("outer emission uses same r/R and d/n",ext.includes("have outR := mapsR 4 (by omega)")&&ext.includes("columnSum d n 4=lowDigit (columnSum r R 4) 0+lowDigit 7 f"));
  ck("physical reverse fifth carry retained",ext.includes("(folded_carry_transition (columnSum r R) R 4")&&ext.includes("R-1-4=R-5")&&ext.includes("farR4] at reverseR"));
  ck("accepted upper reused atA7p0",ext.includes("7 0 (columnSum d n 4) (columnSum r R 4) f"));
  ck("neutral middle case explicit",declaration(S,"middle_fifth_options").includes("by_cases nine : Z=9")&&declaration(S,"middle_fifth_options").includes("Y=9 ∨ 13≤Y ∧ Y≤18"));
  ck("zero final branch explicit not discarded",declaration(S,"outer_fifth_lower").includes("f=0 → Y=9 ∧ X=16"));
  const imp=declaration(S,"supplied_fourteen_ten_four_five_impossible");
  ck("141045 retains original terminal witness",imp.includes("x,X,\n    _wholeU,_wholeV,_wholeW,wholeX,terminal")&&imp.includes("extend_six_nine_five_nine_history (t-4) X x terminal"));
  ck("141045 uses SAME x/X far4 against SAME x/X fifth",imp.includes("adX,_widthX,roomX")&&imp.includes("_lowX4,farX4")&&imp.includes("(folded_carry_transition (columnSum x X) X 4")&&imp.includes("columnSum x X 4≤9"));
  const five=declaration(S,"actual_five_six_five_nine_impossible");
  ck("5659 consumes existing inner141045 history",five.includes("previous_five_six_five_nine_terminal")&&five.includes("sameFourteenHistory")&&five.includes("supplied_fourteen_ten_four_five_impossible (t-1) R r sameFourteenHistory")&&!five.includes("previous_fourteen_ten_four_five"));
  const alias='macro "accepted5659FifthTen[" n:ident "]" : term => do';
  ck("official exact accepted private alias",S.includes(alias)&&S.includes("let supplier := "+String.fromCharCode(96)+"P196.Direct196Overflow.BTenEighteenZeroNineReturn")&&S.includes("let space := "+String.fromCharCode(96)+"Direct196Overflow.BTenEighteenZeroNineReturn")&&S.includes("Lean.mkPrivateNameCore supplier (space ++ n.getId)"));
  ck("only existing private helpers are aliased",eq([...new Set([...S.matchAll(/accepted5659FifthTen\[(\w+)\]/g)].map(m=>m[1]))].sort(),["growing_emission","ng_cell"]));
  ck("no accepted helper proof copies",!/^private (?:theorem|def) (?:ng_cell|NgCell|growing_emission|growing_output_bounds|folded_carry_transition)\b/m.test(S));
  const scalar=new Function(I.scalar_program)()();
  ck("complete scalar reproduction literal",eq(scalar,I.scalar_results));
  ck("72 coupled original-equation profiles",scalar.complete_coupled_profiles===72&&scalar.invalid.length===0);
  ck("all fifth ranges explicit",eq(scalar.Z_values,[6,7,8,9])&&eq(scalar.Y_values,[9,13,14,15,16,17,18])&&eq(scalar.X_values,[11,12,13,14,15,16,17]));
  ck("both reflected final bits survive",eq(scalar.final_bits,[0,1])&&scalar.zero_final_example.Y===9&&scalar.zero_final_example.X===16&&scalar.one_final_wrap_example.X===17);
  ck("seven complete NG middle cases",scalar.middle.length===7&&scalar.middle.every(r=>r.Y===9||(r.Y>=13&&r.Y<=18)));
  ck("fourteen complete G outer cases",scalar.outer.length===14&&scalar.outer.every(r=>r.X>=11&&r.X<=17));
  ck("raw56518 scope warning is actual local evidence",scalar.noOverflow56518.some(r=>eq(r.source,[2,13,2,9]))&&I.upstream_survey.raw_local_boundary.includes("not a canonical occurrence"));
  ck("no stronger unrestricted565 statement",!/^theorem actual_five_six_five_impossible\b/m.test(S));
  ck("no downstream43/21 proof added",!/^theorem.*(?:four_three|two_one)/m.test(S));
  const chainPeer=JSON.parse(I.chain_peer_map_text),peer153=JSON.parse(I.new15327_peer_map_text);
  ck("complete parent source peers bound as pending",chainPeer.passed===771&&chainPeer.failed===0&&peer153.checks===46&&peer153.failures===0&&chainPeer.native_actions===0&&peer153.native_actions===0);
  ck("contribution and source-only scope recorded",I.scope.author==="/root/issue_frontier"&&I.scope.source_only===true&&I.scope.native_actions===0&&I.scope.root_ledger_untouched===8136809071);
  const failures=checks.filter(x=>!x.pass);
  const assessments=[
    {topic:"Shared witnesses",finding:"The original6959 r/R/f body is retained literally and receives the whole15327 predicate on that same row. The inner s/S7111013 and e/K1613 histories are unpacked only for their actual fifth equations. The supplied141045 terminal and supplied5659 inner history are consumed without reselection."},
    {topic:"Resolving arithmetic",finding:"The accepted A7 growing bound gives6<=Z; the retained15327 relation givesZ<=9. The original NG fifth givesY9 orY13..18. The same outer G fifth and reverse carry giveX11..17. Its old141045 far4=0 simultaneously givesX<=9, so the contradiction is on one actual row."},
    {topic:"Neutral boundary",finding:"Z9 andY9 are retained. The outer f0 branch yieldsX16 and remains in the generic history; f1/Y9 yieldsX17. The argument never substitutes f1 globally or confuses outerf with innerg."},
    {topic:"Widths and clocks",finding:"The complete new15327 history supplies R>=10 at t-1, so the generic current6959 width>=11 and t>=6 follow from the original growth equality. Every index4 map or folded transition is justified by its own row's retained width. The False endpoints add no public room or age premises."},
    {topic:"API reuse",finding:"Both needed generic growing_output_bounds applications, the original ng_cell/growing_emission utilities and folded_carry_transition are reused directly. The two numeric composition lemmas are new; no accepted helper proof is copied or replayed."},
    {topic:"Authority",finding:"All153 accepted rows and their inherited qualification are literal. Six old pending rows, three old targets, and15327 remain ten literal pending parents. The graph is a minimal acyclic164-node union with254 project edges, Lean/Std roots. Source review and pure checks do not upgrade any pending parent."},
    {topic:"Scope limit",finding:"The known565 selected interface already assumes fourth9/14. The bounded lookup found no applicable arbitrary-fourth classification, so the packet proves5659False rather than unrestricted565False. The raw56518 profile is local evidence only; no actual occurrence is asserted."},
    {topic:"Execution boundary",finding:"All work is source construction, text/identity/API inspection and pure finite original-equation arithmetic. No Lean/compiler/kernel action, accepted proof replay, restoration or object acquisition occurred. Independent source peer and native gates remain pending."}
  ];
  return{schema:"p196.deep5659.author-source-and-original-cell-check.v1",status:failures.length?"AUTHOR_FINDINGS":"AUTHOR_PASS_SOURCE_ONLY_NATIVE_PENDING",checks,passed:checks.length-failures.length,failures,assessments,source:I.pins.source,audit:I.pins.audit,plan:I.pins.plan,accepted_providers:153,pending_parents:10,nodes:seen.size,project_edges:edges,full_theorems:5,predicates:1,native_actions:0,accepted_provider_rebuilds:0,accepted_provider_replays:0,object_acquisitions:0,restorations:0};
}
return check;
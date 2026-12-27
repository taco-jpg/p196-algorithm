function auditSelected220EarlySupport(input,H) {
  const checks=[];
  function ck(id,condition,evidence) {
    checks.push({id,pass:!!condition,...(evidence===undefined?{}:{evidence})});
    if(!condition)throw Error(id);
  }
  function eq(a,b){return JSON.stringify(a)===JSON.stringify(b);}
  function pinEq(a,b){return !!a&&!!b&&a.git_blob===b.git_blob&&a.bytes===b.bytes&&a.sha256===b.sha256;}
  const subject=input.subject, api=input.api, graph=input.graph;
  const allFiles=[subject,...input.references];
  const byPath=new Map(allFiles.map(f=>[f.path,f]));
  const byPin=new Map(allFiles.map(f=>[f.pin.git_blob,f]));
  for(const f of allFiles)ck("source.full_identity."+f.path,pinEq(H.pin(f.text),f.pin),f.pin);
  ck("source.exact_subject",subject.pin.git_blob==="2fb48970a4124e22de1335f00f9163d611a424bb");
  ck("source.exact_imports",eq(subject.text.split("\n").filter(l=>l.startsWith("import ")).map(l=>l.slice(7)),graph.direct_imports));
  ck("source.namespace",subject.text.includes("namespace W20ScalarT240.Terminal22Selected220Early\n")&&subject.text.endsWith("end W20ScalarT240.Terminal22Selected220Early\n"));
  ck("source.resolved_opens",subject.text.includes("open ExceptionalPrefix PrefixWindow45 JointChargeSupport ActualPrefixForward\nopen ThreeColumnFiveRowCarrySupport Terminal22Selected220IncomingCover\n"));
  ck("source.options",subject.text.includes("set_option autoImplicit false\nset_option Elab.async false\nset_option maxHeartbeats 4000000\nset_option maxRecDepth 10000\n"));
  ck("source.no_new_axiom_or_bypass",!/\b(sorry|admit|axiom|unsafe|native_decide)\b/.test(subject.text.replace(/^#print axioms.*$/gm,"")));
  ck("source.two_exact_prints",eq(subject.text.split("\n").filter(l=>l.startsWith("#print ")),["#print axioms caps_gate_three","#print axioms caps_initial_triple_cover"]));
  ck("api.three_own",api.own.length===3);
  ck("api.twenty_project_contracts",api.called.length===20);
  ck("api.eight_std_contracts",api.standard_library.length===8);
  const records=[...api.own,...api.called,...api.standard_library];
  for(const r of records){
    const name=r.qualified_name||r.name;
    const sourcePin=r.source||r.source_pin, f=byPin.get(sourcePin.git_blob);
    ck("api.source_present."+name,!!f);
    ck("api.source_pin."+name,pinEq(f.pin,sourcePin));
    ck("api.full_pin."+name,pinEq(H.pin(r.full),r.full_pin));
    ck("api.type_pin."+name,pinEq(H.pin(r.type),r.type_pin));
    ck("api.body_pin."+name,pinEq(H.pin(r.body),r.body_pin));
    ck("api.whole_reconstruction."+name,r.type+r.separator+r.body===r.full);
    const start=r.start_utf8_byte??r.start_byte,end=r.end_utf8_byte??r.end_byte;
    const bytes=H.utf8(f.text),part=H.utf8(r.full);
    ck("api.exact_byte_interval."+name,Number.isInteger(start)&&Number.isInteger(end)&&end-start===part.length&&part.every((v,j)=>bytes[start+j]===v),{start,end});
  }
  const own=Object.fromEntries(api.own.map(r=>[r.name,r]));
  const called=Object.fromEntries(api.called.map(r=>[r.name,r]));
  ck("gate.definition",own.gateThree.full==="def gateThree (required : Nat) (q : List Nat) (eta : Nat) : Bool :=\n  decide ((q.getD 12 0+\n    (q.getD 13 0+(q.getD 14 0+eta)/10)/10)/10=required)\n");
  const gate=own.caps_gate_three;
  for(const [label,fragment] of [
    ["caps","(hc : capsB width rows=true)"],
    ["physical_bases","(hb : b=0 ∨ b=80 ∨ b=160)"],
    ["bounded_phase","(s : Nat) (hs : s≤52)"],
    ["width15","(hw15 : 15≤width)"],
    ["same_depth12","(hcarry : highCarry (b+s) (rows.getD (b+s) []) 12=required)"],
    ["same_prefix15","gateThree required ((rows.getD (b+s) []).take 15)"],
    ["same_inlet15","(highCarry (b+s) (rows.getD (b+s) []) 15)=true"]
  ])ck("gate.type."+label,gate.type.includes(fragment));
  for(const [label,fragment] of [
    ["facts_at12","caps_three_column_row_facts width rows hc b hb s hs 12 hw15"],
    ["same_equation","have equation := facts.projected_eq"],
    ["unfold_projected","dsimp only [projectedInlet] at equation"],
    ["actual_crop","((rows.getD (b+s) []).take 15).getD j 0=\n        (rows.getD (b+s) []).getD j 0"],
    ["crop_contract","List.getElem?_take_of_lt hj"],
    ["all_three_crops","rw [crop 12 (by decide),crop 13 (by decide),crop 14 (by decide)]"],
    ["correct_direction","exact equation.symm.trans hcarry"]
  ])ck("gate.proof."+label,gate.body.includes(fragment));
  const cover=own.caps_initial_triple_cover;
  for(const [label,fragment] of [
    ["caps","(hc : capsB width rows=true)"],
    ["bases","(hb : b=0 ∨ b=80 ∨ b=160)"],
    ["explicit_width15","(hw15 : 15≤width)"],
    ["all_four_actual_cases","(i : Fin 4) (hcase : CaseFacts rows b i)"],
    ["three_arbitrary_covers","(oneSrcs twoSrcs threeSrcs : List (List Nat))"],
    ["all_actual_unknowns","(hcover : ∀ u v w : Fin 19, ∀ eta : Fin 2,"],
    ["linked_actual_inlet","(u.val+(v.val+(w.val+eta.val)/10)/10)/10=caseCarry i →"],
    ["one_image","(partialRaw 21 (sourcePrefix i++[u.val,v.val,w.val]) eta.val).take 13∈oneSrcs"],
    ["two_image","(partialRaw 21 (sourcePrefix i++[u.val,v.val,w.val]) eta.val).take 14∈twoSrcs"],
    ["three_image","partialRaw 21 (sourcePrefix i++[u.val,v.val,w.val]) eta.val∈threeSrcs"],
    ["actual_one","(rows.getD (b+22) []).take 13∈oneSrcs"],
    ["actual_two","(rows.getD (b+22) []).take 14∈twoSrcs"],
    ["actual_three","(rows.getD (b+22) []).take 15∈threeSrcs"]
  ])ck("cover.type."+label,cover.type.includes(fragment));
  for(const [label,fragment] of [
    ["same_row_alias","let Q (s : Nat) := rows.getD (b+s) []"],
    ["actual_facts21","caps_three_column_row_facts width rows hc b hb 21 (by decide) 12 hw15"],
    ["CaseFacts_prefix_projection","have prefix21 : (Q 21).take 12=sourcePrefix i := hcase.1"],
    ["CaseFacts_carry_projection","have carry21 : highCarry (b+21) (Q 21) 12=caseCarry i := hcase.2.1"],
    ["first_actual_value","let u : Fin 19 := ⟨(Q 21).getD 12 0,Nat.lt_succ_of_le facts.first_le⟩"],
    ["second_actual_value","let v : Fin 19 := ⟨(Q 21).getD 13 0,Nat.lt_succ_of_le facts.second_le⟩"],
    ["third_actual_value","let w : Fin 19 := ⟨(Q 21).getD 14 0,Nat.lt_succ_of_le facts.third_le⟩"],
    ["actual_inlet","let eta : Fin 2 := ⟨highCarry (b+21) (Q 21) 15,\n    Nat.lt_succ_of_le facts.inward_le⟩"],
    ["actual_long_prefix","have prefix15 : (Q 21).take 15=sourcePrefix i++[u.val,v.val,w.val] := by\n    simpa only [prefix21] using facts.prefix_eq"],
    ["physical_edge21","have edge := caps_window_partial_edge width rows hc b hb 21 (by decide)\n    15 (by decide) hw15"],
    ["same_raw_carry","change partialEdgeB 21 ((Q 21).take 15) ((Q 22).take 15) eta.val=true at edge"],
    ["full_actual_forward","have forward := partial_edge_forward 21 _ _ eta.val edge"],
    ["exact_stationary_phase","show advance 21=0 from rfl,List.drop_zero"],
    ["same_projected_equation","equation.symm.trans carry21"],
    ["all_case_membership","rcases hcover u v w eta linked with hOne | hTwo | hThree"],
    ["one_actual_projection","rw [←raw,List.take_take] at hOne\n    exact Or.inl hOne"],
    ["two_actual_projection","rw [←raw,List.take_take] at hTwo\n    exact Or.inr (Or.inl hTwo)"],
    ["three_actual_projection","rw [←raw] at hThree\n    exact Or.inr (Or.inr hThree)"]
  ])ck("cover.proof."+label,cover.body.includes(fragment));
  ck("RowFacts.complete_actual_bounds",["first_le : Q.getD n 0≤18","second_le : Q.getD (n+1) 0≤18","third_le : Q.getD (n+2) 0≤18","inward_le : highCarry t Q (n+3)≤1"].every(x=>called.RowFacts.full.includes(x)));
  ck("RowFacts.same_prefix",called.RowFacts.full.includes("prefix_eq : Q.take (n+3)=Q.take n++\n    [Q.getD n 0,Q.getD (n+1) 0,Q.getD (n+2) 0]"));
  ck("RowFacts.same_projected_inlet",called.RowFacts.full.includes("projected_eq : highCarry t Q n=projectedInlet t Q n"));
  ck("projectedInlet.exact_three_nested_quotients",called.projectedInlet.full.includes("(Q.getD n 0+\n    (Q.getD (n+1) 0+\n      (Q.getD (n+2) 0+highCarry t Q (n+3))/10)/10)/10"));
  ck("CaseFacts.exact_first_two_conjuncts",called.CaseFacts.full.includes("(rows.getD (b+21) []).take 12=sourcePrefix i ∧\n    highCarry (b+21) (rows.getD (b+21) []) 12=caseCarry i ∧"));
  ck("CaseFacts.remaining_fields_retained",called.CaseFacts.full.includes("lowCarry (b+21)")&&called.CaseFacts.full.includes("(rows.getD (b+22) []).take 12=targetPrefix i"));
  ck("physical_edge.actual_norm_inlet",called.caps_window_partial_edge.full.includes("(norm ((rows.getD (b+s) []).drop k).reverse (scalarCarry (b+s))).2 = true"));
  ck("highCarry.same_definition",called.highCarry.full.includes("(norm (Q.drop j).reverse (scalarCarry t)).2"));
  ck("forward.exact_output_direction",called.partial_edge_forward.type.includes("c ≤ 1 ∧ dst = (partialRaw s src c).drop (advance s)"));
  ck("advance21.is_stationary_definition",called.advance.full==="def advance (t : Nat) : Nat := if t % 4 = 0 then 1 else 0\n");
  ck("take_take.min_direction",api.standard_library.find(x=>x.name==="List.take_take").full.includes("take i (take j l) = take (min i j) l"));
  ck("drop_zero.exact",api.standard_library.find(x=>x.name==="List.drop_zero").full==="@[simp] theorem drop_zero {l : List α} : l.drop 0 = l := rfl\n");
  ck("decide_eq_true.accepts_prop",api.standard_library.find(x=>x.name==="decide_eq_true").full.startsWith("theorem decide_eq_true : [inst : Decidable p] → p → Eq (decide p) true\n"));
  ck("scope.cover_is_premise_not_proved",cover.type.includes("(hcover : ∀")&&!cover.body.includes("decide +kernel"));
  ck("scope.no_saved_representative_premise",!/\b(witness|saved|recordIndex|preimageId|futureIndex|selectedSeeds)\b/.test(cover.type));
  const inherited=new Map(input.inheritedGraph.records.map(r=>[r.module,r]));
  const seen=new Set;function visit(m){if(graph.external.includes(m)||seen.has(m))return;seen.add(m);const r=inherited.get(m);ck("graph.present."+m,!!r);for(const d of r.imports)visit(d);}
  for(const m of graph.direct_imports)visit(m);
  ck("graph.closure_exact",eq(graph.records.map(r=>r.module),input.inheritedGraph.records.filter(r=>seen.has(r.module)).map(r=>r.module)));
  for(const r of graph.records)ck("graph.whole_qualification_preserved."+r.module,eq(r,inherited.get(r.module)));
  ck("graph.current_arithmetic_repair",graph.records.some(r=>r.module==="P196.W20ScalarT240.Terminal21IncomingTwoColumnArithmetic"&&r.source.git_blob==="17f4724e9939e2d00f4f8de49852e01100fd892d"));
  ck("graph.no_missing",graph.missing.length===0);
  ck("source_status.not_invoked",api.source_native_status==="NOT_INVOKED"&&graph.new_source_native_status==="NOT_INVOKED");
  return {
    schema:"p196-selected220-early-support-independent-comparison-v1",
    checks,counts:{checks:checks.length,own_declarations:api.own.length,project_APIs:api.called.length,stdlib_APIs:api.standard_library.length,inherited_import_nodes:graph.records.length},
    source:subject.pin,complete_own_declarations:api.own,complete_called_APIs:api.called,complete_standard_library_APIs:api.standard_library,import_closure:graph,
    qualification:"Whole-source/math/API reading and exact text/metadata comparisons only. The finite hcover premise remains an external proof obligation. No Lean, query, transition model or artifact execution occurred."
  };
}

function inspectCoupledSeventh(I) {
  const checks=[], add=(id,pass)=>checks.push({id,pass:Boolean(pass)});
  const norm=s=>s.replace(/\s+/g,"");
  const source=I.source, prior=I.prior, full=I.full, imported=I.imported;
  const pred="OneSevenSevenEightNineCoupledHistoryAt";
  const oldPred="OneSevenSevenEightNineSeventhHistoryAt";
  const names=["nongrowing_seventh_two_zero_high_ports",
    "one_seven_seven_eight_nine_coupled_of_history",
    "actual_one_seven_seven_eight_nine_coupled_history"];
  const space="Direct196Overflow.BOneSevenSevenEightNineCoupledSeventh";
  function header(s,n) {
    const i=s.indexOf("theorem "+n), j=s.indexOf(":=",i);
    if(i<0||j<0)throw Error("missing theorem "+n);
    return s.slice(i,j);
  }
  function predicate(s,n) {
    const i=s.indexOf("def "+n), j=s.indexOf(": Prop :=\n",i)+": Prop :=\n".length;
    return s.slice(j,s.indexOf("\ntheorem ",j)).trim();
  }
  const oldBody=predicate(prior,oldPred), body=predicate(source,pred);
  const marker="\n      ∧ (v=12 → carry (columnSum d n) n=0 →";
  const cut=body.indexOf(marker);
  add("entire_prior_predicate_literal",cut>=0&&body.slice(0,cut)===oldBody);
  add("same_existential_count", (body.match(/∃/g)||[]).length===(oldBody.match(/∃/g)||[]).length);
  const gate=body.slice(cut).split("(columnSum d n 6≤4")[0];
  const expectedGate="\n      ∧ (v=12 → carry (columnSum d n) n=0 →\n"+
    "        carry (columnSum d n) 6=1 → carry (columnSum d n) (n-6)=0 →\n"+
    "        carry (nextColumns (columnSum d n) n) (n-6)=0 →\n        ";
  add("v12_and_all_four_explicit_ports",gate===expectedGate);
  const got=source.match(/obtain ⟨lower,([\s\S]*?),seventh⟩ := history/);
  const ret=source.match(/refine ⟨lower,([\s\S]*?),seventh,\?_⟩/);
  add("same_tuple_fields_literal_order",got&&ret&&got[1]===ret[1]);
  const ofBegin=source.indexOf("theorem "+names[1]);
  const wrapperBegin=source.indexOf("theorem "+names[2]);
  const ofBody=source.slice(ofBegin,wrapperBegin), wrapper=source.slice(wrapperBegin);
  add("of_history_consumes_once", (ofBody.match(/:= history/g)||[]).length===1 &&
      !ofBody.includes("actual_one_seven_seven_eight_nine_seventh_history"));
  add("prior_conditional_used_once",(ofBody.match(/:= seventh twelve/g)||[]).length===1);
  add("wrapper_calls_prior_once",(wrapper.match(/actual_one_seven_seven_eight_nine_seventh_history t n v d room can head/g)||[]).length===1);
  add("wrapper_calls_of_history_once",(wrapper.match(/one_seven_seven_eight_nine_coupled_of_history t n v d can/g)||[]).length===1);
  const params=h=>h.slice(h.indexOf("\n"),h.lastIndexOf(" :\n"));
  add("original_caller_parameters_literal",params(header(source,names[2]))===
      params(header(prior,"actual_one_seven_seven_eight_nine_seventh_history")));
  add("generic_raw_assumptions_explicit",norm(header(source,names[0])).includes(
      "(zero:carryqn=0)(low6:carryq6=1)(high6:carryq(n-6)=0)(nextHigh6:carry(nextColumnsqn)(n-6)=0)(bound:q6≤9):q6≤4∨q6=9"));
  add("admissible_next_exact_contract",norm(header(I.foundation,"admissible_next"))===
      "theoremadmissible_next(q:Nat→Nat)(L:Nat)(ha:AdmissibleLq):Admissible(nextWidthqL)(nextColumnsqL)");
  add("next_own_width_from_current_NG",source.includes(
      "have forward := admissible_next q n ad\n    simpa [nextWidth,zero] using forward"));
  add("actual_next_reflected_port_used",source.includes(
      "folded_carry_transition Q n 6 (by omega) adNext.2.2.2.1") &&
      source.includes("change carry Q (n-6)=0 at nextHigh6\n  rw [nextHigh6] at nextReverse"));
  add("NgCell_ports_exact",source.includes(
      "reuse17789CoupledTen[ng_cell] q n 6 1 0 (Q 6)\n      ad (by omega) zero low6 high6 rfl"));
  add("NgCell_balance_index_exact",source.includes(
      "change Q 6+10*(carry q 7+0)=2*q 6+1+carry q (n-7) at balance"));
  add("generic_neutral9_retained",source.includes("by_cases nine : q 6=9\n  · exact Or.inr nine"));
  add("current_and_older_rows_distinct_and_fixed",source.includes(
      "nongrowing_seventh_two_zero_high_ports (columnSum d n) n adCurrent\n      (by omega) zero currentLow6 currentHigh6 nextHigh6 outputBound") &&
      source.includes("have sourceBound : columnSum e K 6≤14"));
  add("only_original_SeventhPorts_import",JSON.stringify(Array.from(source.matchAll(/^import (.+)$/gm),m=>m[1]))===
      JSON.stringify(["Lean","P196.Direct196Overflow.BOneSevenSevenEightNineSeventhPorts"]));
  const examples=full.split(/^example/gm).slice(1);
  add("three_full_theorem_examples",examples.length===4&&names.every((n,i)=>
      norm(examples[i].slice(0,examples[i].indexOf(":=")))===norm(header(source,n).slice(("theorem "+n).length))));
  const eq=full.indexOf(pred+" t n v d ="), open=full.indexOf("(",eq), close=full.indexOf(") := rfl",open);
  add("full_predicate_literal",full.slice(open+1,close).trim()===body);
  const prints=s=>Array.from(s.matchAll(/^#print axioms (.+)$/gm),m=>m[1]);
  const expected=names.map(n=>space+"."+n);
  add("full_three_prints",JSON.stringify(prints(full))===JSON.stringify(expected));
  add("imported_three_prints",JSON.stringify(prints(imported))===JSON.stringify(expected));
  add("source_only_no_admission",source.includes("SOURCE_ONLY_UNCOMPILED")&&
      !/^(?:axiom|opaque|unsafe|partial)\b|\b(?:sorry|admit|native_decide)\b/m.test(source));
  const rows=[];
  for(let current=0;current<=9;current++)for(let far7=0;far7<2;far7++){
    const low7=Math.floor((current+1)/10),next=2*current+1+far7-10*low7;
    if(Math.floor((current+far7)/10)===0&&next>=0&&next<=9)
      rows.push({current,far7,low7,next});
  }
  add("new_raw_cell_conclusion",rows.length===10&&rows.every(r=>r.current<=4||r.current===9));
  add("new_raw_neutral_retained",rows.some(r=>r.current===9&&r.next===9));
  const transfers=[];
  for(let older=9;older<=18;older++){
    const current=older%10;
    if(current<=4||current===9)transfers.push({older,current});
  }
  add("new_transfer_upper14",JSON.stringify(transfers.map(r=>r.older))==="[9,10,11,12,13,14]");
  const inheritedCenter=[10,12,14,16,18];
  const refinedCenter=inheritedCenter.filter(x=>x<=14);
  add("new_center_refinement",JSON.stringify(refinedCenter)==="[10,12,14]");
  return {schema:"p196.coupled-seventh.new-static-and-local-checks.v1",checks,
      passed:checks.filter(c=>c.pass).length,failed:checks.filter(c=>!c.pass).length,
      new_local_checks:{tested_current_far_pairs:20,raw_rows:rows,transfer_rows:transfers,
        inherited_center_premise:inheritedCenter,refined_center:refinedCenter},
      scope:"New raw-cell inequality and thin conditional transfer only. No old40, prior model, inverse graph, certificate, Lean parser, or native execution."};
}

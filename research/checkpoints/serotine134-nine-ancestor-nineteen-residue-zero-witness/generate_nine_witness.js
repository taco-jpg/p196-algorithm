function buildNineWitness(spec, orbit, baseline) {
  const moduleName = "P196.Actual196NongrowthAdjacency.NineAncestorNineteenResidueZeroWitness";
  const seed = spec.seed, width = 31, incoming = 9, terminal = 18, palindrome = 19;
  const list = xs => "[" + xs.join(", ") + "]";
  const asStart = baseline.indexOf("private def asColumns");
  const asEnd = baseline.indexOf("private def row0", asStart);
  const asColumnsBlock = baseline.slice(asStart, asEnd);
  const helperStart = baseline.indexOf("private theorem next_state_congr");
  const helperEnd = baseline.indexOf("private theorem initial_admissible", helperStart);
  const helpers = baseline.slice(helperStart, helperEnd);
  let source = "import P196.Foundations.LychrelDigitSums\n\nnamespace " + moduleName +
    "\n\nopen DecimalDigits FoldedDecimal\nopen OverflowCarryNormalization CarryHistory\n\n" +
    "set_option autoImplicit false\nset_option Elab.async false\nset_option maxRecDepth 100000\nset_option maxHeartbeats 4000000\n\n" +
    "/-! A canonical residue-zero numeral with nine SAME predecessors and the\nretained nine-step terminal-low window. The first numerical palindrome is at19.\nEvery fixed transition is certified directly. No accepted numeric-tail join\nor original196 orbit attachment is asserted. Native verification is pending. -/\n\n" +
    asColumnsBlock;
  for (let t=0;t<=terminal;t++) source += "private def row"+t+" : List Nat := "+list(orbit.rows[t])+"\n";
  source += "\ndef initialColumns : Nat → Nat := asColumns row0\n\ndef initialDigits : Nat → Nat :=\n  asColumns "+list(orbit.digits)+"\n\n"+helpers;
  source += "private theorem initial_admissible : Admissible 31 initialColumns := by\n"+
    "  have hf : ∀ i : Fin 31,\n      initialColumns i.val ≤ 18 ∧\n      initialColumns i.val = initialColumns (30 - i.val) ∧\n      (i.val = 30 - i.val → initialColumns i.val % 2 = 0) := by decide\n"+
    "  refine ⟨by decide, by decide, ?_, ?_, ?_⟩\n  · intro i hi\n    exact (hf ⟨i, hi⟩).1\n  · intro i hi\n    exact (hf ⟨i, hi⟩).2.1\n  · intro i hi he\n    exact (hf ⟨i, hi⟩).2.2 he\n\n";
  const publics = [];
  function addPublic(name,type,body) {
    publics.push({name,fqn:moduleName+"."+name,type:(" :\n"+type).trim(),rawtype:" :\n"+type});
    source += "theorem "+name+" :\n"+type+" := by\n"+body+"\n\n#print axioms "+moduleName+"."+name+"\n\n";
  }
  addPublic("residue_zero_ancestor_numeral_realizes_columns",
    "    Canonical "+seed+" initialDigits 31 ∧\n      (∀ i : Fin 31, columnSum initialDigits 31 i.val = initialColumns i.val) ∧\n      "+seed+" % 11 = 0 ∧ "+seed+" % 9 = 4",
    "  have hb : ∀ i : Fin 31, initialDigits i.val ≤ 9 := by decide\n  refine ⟨⟨by decide, ?_, by decide, by decide⟩, ?_, by decide, by decide⟩\n  · intro i hi\n    exact hb ⟨i, hi⟩\n  · decide");
  for(let t=0;t<terminal;t++) source +=
    "private theorem step"+t+" :\n    nextWidth (asColumns row"+t+") row"+t+".length = row"+(t+1)+".length ∧\n"+
    "      (∀ i : Fin row"+(t+1)+".length,\n        nextColumns (asColumns row"+t+") row"+t+".length i.val =\n          asColumns row"+(t+1)+" i.val) := by decide\n\n";

  const windowType =
    "    Admissible 31 initialColumns ∧\n"+
    "    (∀ k : Fin 9,\n      carry (iterPairs initialColumns 31 k.val).2 (iterPairs initialColumns 31 k.val).1 =\n        ("+list(spec.incoming_growth)+" : List Nat).getD k.val 0) ∧\n"+
    "    (iterPairs initialColumns 31 9).1 = 34 ∧\n"+
    "    (∀ i : Fin 34,\n      (iterPairs initialColumns 31 9).2 i.val =\n        ("+list(spec.distinguished_row)+" : List Nat).getD i.val 0) ∧\n"+
    "    (∀ i : Fin 11,\n      (iterPairs initialColumns 31 9).2 i.val = ("+list(spec.distinguished_prefix)+" : List Nat).getD i.val 0) ∧\n"+
    "    carry (iterPairs initialColumns 31 9).2 ((iterPairs initialColumns 31 9).1 - 6) = 1 ∧\n"+
    "    (∀ k : Fin 9,\n      carry (iterPairs initialColumns 31 (9 + k.val)).2\n        (iterPairs initialColumns 31 (9 + k.val)).1 =\n          ("+list(spec.future_growth)+" : List Nat).getD k.val 0) ∧\n"+
    "    (∀ k : Fin 7,\n      (iterPairs initialColumns 31 (9 + k.val)).2 0 =\n        ("+list(spec.head0)+" : List Nat).getD k.val 0 ∧\n"+
    "      (iterPairs initialColumns 31 (9 + k.val)).2 1 =\n        ("+list(spec.head1)+" : List Nat).getD k.val 0) ∧\n"+
    "    (iterPairs initialColumns 31 18).1 = 37 ∧\n"+
    "    (∀ i, i < (iterPairs initialColumns 31 18).1 →\n      (iterPairs initialColumns 31 18).2 i ≤ 9)";
  let wb = "  have h0 : (iterPairs initialColumns 31 0).1 = row0.length ∧\n"+
    "      (∀ i, i < row0.length →\n        (iterPairs initialColumns 31 0).2 i = asColumns row0 i) :=\n    ⟨rfl, fun _ _ => rfl⟩\n";
  for(let t=0;t<terminal;t++) wb += "  have h"+(t+1)+" := advance initialColumns 31 "+t+" row"+t+" row"+(t+1)+" h"+t+" step"+t+"\n";
  for(let t=0;t<terminal;t++) wb +=
    "  have hc"+t+" : carry (iterPairs initialColumns 31 "+t+").2\n      (iterPairs initialColumns 31 "+t+").1 = "+orbit.growth[t]+" :=\n"+
    "    (carry_of_state initialColumns 31 "+t+" row"+t+" h"+t+").trans (by decide)\n";
  for(let k=0;k<7;k++){
    const t=9+k;
    wb += "  have hd"+t+" : (iterPairs initialColumns 31 "+t+").2 0 = "+spec.head0[k]+" ∧\n"+
      "      (iterPairs initialColumns 31 "+t+").2 1 = "+spec.head1[k]+" :=\n"+
      "    ⟨(h"+t+".2 0 (by decide)).trans (by decide),\n      (h"+t+".2 1 (by decide)).trans (by decide)⟩\n";
  }
  function finiteCases(n, first, prefix) {
    let b="  · intro k\n    have hkbound := k.isLt\n    have hcases : "+
      Array.from({length:n},(_,k)=>"k.val = "+k).join(" ∨ ")+" := by omega\n"+
      "    rcases hcases with "+Array.from({length:n},(_,k)=>"hk"+k).join(" | ")+"\n";
    for(let k=0;k<n;k++) b+="    · rw [hk"+k+"]\n      exact "+prefix+(first+k)+"\n";
    return b;
  }
  wb += "  refine ⟨initial_admissible, ?_, h9.1, ?_, ?_, ?_, ?_, ?_, h18.1, ?_⟩\n";
  wb += finiteCases(9,0,"hc");
  wb += "  · intro i\n    exact h9.2 i.val i.isLt\n";
  wb += "  · intro i\n    have hp : ∀ j : Fin 11, asColumns row9 j.val =\n        ("+list(spec.distinguished_prefix)+" : List Nat).getD j.val 0 := by decide\n"+
    "    exact (h9.2 i.val (Nat.lt_of_lt_of_le i.isLt\n      (by decide : 11 ≤ row9.length))).trans (hp i)\n";
  wb += "  · rw [h9.1]\n    exact (carry_congr_upto (iterPairs initialColumns 31 9).2\n"+
    "      (asColumns row9) row9.length h9.2 (row9.length - 6)\n      (Nat.sub_le row9.length 6)).trans (by decide)\n";
  wb += finiteCases(9,9,"hc");
  wb += finiteCases(7,9,"hd");
  wb += "  · intro i hi\n    have hfit : i < row18.length := by rw [← h18.1]; exact hi\n"+
    "    rw [h18.2 i hfit]\n    have hsmall : ∀ j : Fin 37, asColumns row18 j.val ≤ 9 := by decide\n    exact hsmall ⟨i, hfit⟩";
  addPublic("nine_predecessor_nine_step_window",windowType,wb);

  for(let t=0;t<palindrome;t++) source +=
    "private theorem numeric_step"+t+" :\n    Lychrel196.step "+orbit.orbit[t]+" = "+orbit.orbit[t+1]+" := by decide\n";
  source += "\nprivate theorem numeric_orbit0 : Lychrel196.orbit "+seed+" 0 = "+seed+" := rfl\n\n";
  for(let t=1;t<=palindrome;t++) source +=
    "private theorem numeric_orbit"+t+" :\n    Lychrel196.orbit "+seed+" "+t+" = "+orbit.orbit[t]+" := by\n"+
    "  change Lychrel196.step (Lychrel196.orbit "+seed+" "+(t-1)+") = "+orbit.orbit[t]+"\n"+
    "  rw [numeric_orbit"+(t-1)+"]\n  exact numeric_step"+(t-1)+"\n\n";
  const palType="    Lychrel196.orbit "+seed+" 19 = "+orbit.orbit[19]+" ∧\n"+
    "    Lychrel196.Palindrome (Lychrel196.orbit "+seed+" 19) ∧\n"+
    "      (∀ k : Fin 19, ¬ Lychrel196.Palindrome (Lychrel196.orbit "+seed+" k.val))";
  let pb="  refine ⟨numeric_orbit19, ?_, ?_⟩\n  · rw [numeric_orbit19]\n    decide\n  · intro k\n    have hkbound := k.isLt\n"+
    "    have hcases : "+Array.from({length:19},(_,k)=>"k.val = "+k).join(" ∨ ")+" := by omega\n"+
    "    rcases hcases with "+Array.from({length:19},(_,k)=>"hk"+k).join(" | ")+"\n";
  for(let k=0;k<19;k++) pb += "    · rw [hk"+k+", numeric_orbit"+k+"]\n      decide\n";
  addPublic("numeric_first_palindrome_at_nineteen",palType,pb.trimEnd());
  const counterType =
    "    ¬ (∀ (n : Nat) (d f : Nat → Nat) (L : Nat), Canonical n d L →\n"+
    "      (∀ i : Fin L, columnSum d L i.val = f i.val) →\n"+
    "      n % 11 = 0 → n % 9 = 4 → Admissible L f →\n"+
    "      (∀ k : Fin 9,\n        carry (iterPairs f L k.val).2 (iterPairs f L k.val).1 =\n          ("+list(spec.incoming_growth)+" : List Nat).getD k.val 0) →\n"+
    "      (∀ i : Fin 11,\n        (iterPairs f L 9).2 i.val = ("+list(spec.distinguished_prefix)+" : List Nat).getD i.val 0) →\n"+
    "      carry (iterPairs f L 9).2 ((iterPairs f L 9).1 - 6) = 1 →\n"+
    "      (∀ k : Fin 9,\n        carry (iterPairs f L (9 + k.val)).2 (iterPairs f L (9 + k.val)).1 =\n          ("+list(spec.future_growth)+" : List Nat).getD k.val 0) →\n"+
    "      (∀ k : Fin 7,\n        (iterPairs f L (9 + k.val)).2 0 =\n          ("+list(spec.head0)+" : List Nat).getD k.val 0 ∧\n"+
    "        (iterPairs f L (9 + k.val)).2 1 =\n          ("+list(spec.head1)+" : List Nat).getD k.val 0) →\n"+
    "      ¬ (∀ i, i < (iterPairs f L 18).1 → (iterPairs f L 18).2 i ≤ 9))";
  const cb="  intro hall\n"+
    "  rcases residue_zero_ancestor_numeral_realizes_columns with ⟨hcanonical, hfold, hmod11, hmod9⟩\n"+
    "  rcases nine_predecessor_nine_step_window with\n"+
    "    ⟨ha, hincoming, _hwidth9, _hfullrow9, hprefix, hupper, hclock, hheads, _hwidth18, hterminal⟩\n"+
    "  exact hall "+seed+" initialDigits initialColumns 31\n"+
    "    hcanonical hfold hmod11 hmod9 ha hincoming hprefix hupper hclock hheads hterminal";
  addPublic("nine_predecessors_and_residues_do_not_exclude_forward_terminal",counterType,cb);
  source += "end "+moduleName+"\n";
  let audit="import "+moduleName+"\n\nopen DecimalDigits FoldedDecimal\nopen OverflowCarryNormalization CarryHistory\nopen "+moduleName+"\n\n"+
    "set_option autoImplicit false\nset_option Elab.async false\nset_option maxRecDepth 100000\nset_option maxHeartbeats 4000000\n\n";
  for(const p of publics) audit += "example"+p.rawtype+" := by\n  exact "+p.fqn+"\n\n#print axioms "+p.fqn+"\n\n";
  return {source,audit,publics,asColumnsBlock,helpers};
}


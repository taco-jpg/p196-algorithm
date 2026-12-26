function buildTenWitness(spec, orbit, baselineEight, priorNine) {
  const moduleName="P196.Actual196NongrowthAdjacency.TenAncestorTwentyResidueZeroWitness";
  const oldModule="P196.Actual196NongrowthAdjacency.NineAncestorNineteenResidueZeroWitness";
  const seed=spec.seed, oldSeed=priorNine.seed, joinValue=orbit.orbit[4];
  const list=xs=>"["+xs.join(", ")+"]";
  function between(a,b){return baselineEight.slice(baselineEight.indexOf(a),baselineEight.indexOf(b));}
  const asColumnsBlock=between("private def asColumns","private def row0");
  const helpers=between("private theorem next_state_congr","private theorem initial_admissible");
  const originalJoinBlock=between("private theorem old_numeric_join","private theorem incoming_index_cases");
  const joinBlock=originalJoinBlock
    .replaceAll("P196.Actual196NongrowthAdjacency.SevenAncestorSeventeenResidueZeroWitness",oldModule)
    .replaceAll("1932799399290870008604100010",seed)
    .replaceAll("3049191999135602001740806000",oldSeed)
    .replaceAll("35092086520047364102468920043",joinValue)
    .replaceAll("numeric_orbit5","numeric_orbit4")
    .replaceAll("width_at_least_twenty_seven","width_at_least_thirty")
    .replace(/\b(28|27|5|4)\b/g,x=>({"28":"31","27":"30","5":"4","4":"3"}[x]));
  let source="import "+oldModule+"\n\nnamespace "+moduleName+"\n\n"+
    "open DecimalDigits FoldedDecimal\nopen OverflowCarryNormalization CarryHistory\n\n"+
    "set_option autoImplicit false\nset_option Elab.async false\nset_option maxRecDepth 100000\nset_option maxHeartbeats 4000000\n\n"+
    "/-! Ten SAME predecessors with the retained future window. The exact\nnumerical join is new time4 = Nine time3. The public Nine full-row window\nand first-palindrome theorem supply the later tail. No original196 orbit\nattachment is asserted. Native verification remains pending. -/\n\n"+asColumnsBlock;
  for(let t=0;t<4;t++)source+="private def row"+t+" : List Nat := "+list(orbit.rows[t])+"\n";
  source+="\ndef initialColumns : Nat → Nat := asColumns row0\n\ndef initialDigits : Nat → Nat :=\n  asColumns "+list(orbit.digits)+"\n\n"+
    "private abbrev oldColumns : Nat → Nat :=\n  "+oldModule+".initialColumns\n\n"+helpers;
  source+="private theorem initial_admissible : Admissible 31 initialColumns := by\n"+
    "  have hf : ∀ i : Fin 31,\n      initialColumns i.val ≤ 18 ∧\n      initialColumns i.val = initialColumns (30 - i.val) ∧\n      (i.val = 30 - i.val → initialColumns i.val % 2 = 0) := by decide\n"+
    "  refine ⟨by decide, by decide, ?_, ?_, ?_⟩\n  · intro i hi\n    exact (hf ⟨i, hi⟩).1\n  · intro i hi\n    exact (hf ⟨i, hi⟩).2.1\n  · intro i hi he\n    exact (hf ⟨i, hi⟩).2.2 he\n\n";
  const publics=[];
  function addPublic(name,type,body){
    publics.push({name,fqn:moduleName+"."+name,type:(" :\n"+type).trim(),rawtype:" :\n"+type});
    source+="theorem "+name+" :\n"+type+" := by\n"+body+"\n\n#print axioms "+moduleName+"."+name+"\n\n";
  }

  addPublic("residue_zero_ancestor_numeral_realizes_columns",
    "    Canonical "+seed+" initialDigits 31 ∧\n      (∀ i : Fin 31, columnSum initialDigits 31 i.val = initialColumns i.val) ∧\n      "+seed+" % 11 = 0 ∧ "+seed+" % 9 = 2",
    "  have hb : ∀ i : Fin 31, initialDigits i.val ≤ 9 := by decide\n  refine ⟨⟨by decide, ?_, by decide, by decide⟩, ?_, by decide, by decide⟩\n  · intro i hi\n    exact hb ⟨i, hi⟩\n  · decide");
  for(let t=0;t<4;t++)source+="private theorem numeric_step"+t+" :\n    Lychrel196.step "+orbit.orbit[t]+" = "+orbit.orbit[t+1]+" := by decide\n";
  source+="\nprivate theorem numeric_orbit0 : Lychrel196.orbit "+seed+" 0 = "+seed+" := rfl\n\n";
  for(let t=1;t<=4;t++)source+="private theorem numeric_orbit"+t+" :\n    Lychrel196.orbit "+seed+" "+t+" = "+orbit.orbit[t]+" := by\n"+
    "  change Lychrel196.step (Lychrel196.orbit "+seed+" "+(t-1)+") = "+orbit.orbit[t]+"\n  rw [numeric_orbit"+(t-1)+"]\n  exact numeric_step"+(t-1)+"\n\n";
  source+=joinBlock;
  source+="private theorem incoming_index_cases (k : Fin 10) :\n    "+
    Array.from({length:10},(_,k)=>"k.val = "+k).join(" ∨ ")+" := by\n  have hk := k.isLt\n  omega\n\n";
  for(let t=0;t<3;t++)source+="private theorem step"+t+" :\n    nextWidth (asColumns row"+t+") row"+t+".length = row"+(t+1)+".length ∧\n"+
    "      (∀ i : Fin row"+(t+1)+".length,\n        nextColumns (asColumns row"+t+") row"+t+".length i.val =\n          asColumns row"+(t+1)+" i.val) := by decide\n\n";
  const windowType=
    "    Admissible 31 initialColumns ∧\n"+
    "    (∀ k : Fin 10,\n      carry (iterPairs initialColumns 31 k.val).2 (iterPairs initialColumns 31 k.val).1 =\n        ("+list(spec.incoming_growth)+" : List Nat).getD k.val 0) ∧\n"+
    "    (iterPairs initialColumns 31 10).1 = 34 ∧\n"+
    "    (∀ i : Fin 34,\n      (iterPairs initialColumns 31 10).2 i.val =\n        ("+list(spec.distinguished_row)+" : List Nat).getD i.val 0) ∧\n"+
    "    (∀ i : Fin 11,\n      (iterPairs initialColumns 31 10).2 i.val = ("+list(spec.distinguished_prefix)+" : List Nat).getD i.val 0) ∧\n"+
    "    carry (iterPairs initialColumns 31 10).2 ((iterPairs initialColumns 31 10).1 - 6) = 1 ∧\n"+
    "    (∀ k : Fin 9,\n      carry (iterPairs initialColumns 31 (10 + k.val)).2\n        (iterPairs initialColumns 31 (10 + k.val)).1 =\n          ("+list(spec.future_growth)+" : List Nat).getD k.val 0) ∧\n"+
    "    (∀ k : Fin 7,\n      (iterPairs initialColumns 31 (10 + k.val)).2 0 =\n        ("+list(spec.head0)+" : List Nat).getD k.val 0 ∧\n"+
    "      (iterPairs initialColumns 31 (10 + k.val)).2 1 =\n        ("+list(spec.head1)+" : List Nat).getD k.val 0) ∧\n"+
    "    (iterPairs initialColumns 31 19).1 = 37 ∧\n"+
    "    (∀ i, i < (iterPairs initialColumns 31 19).1 →\n      (iterPairs initialColumns 31 19).2 i ≤ 9)";

  let wb="  have h0 : (iterPairs initialColumns 31 0).1 = row0.length ∧\n"+
    "      (∀ i, i < row0.length →\n        (iterPairs initialColumns 31 0).2 i = asColumns row0 i) :=\n    ⟨rfl, fun _ _ => rfl⟩\n";
  for(let t=0;t<3;t++)wb+="  have h"+(t+1)+" := advance initialColumns 31 "+t+" row"+t+" row"+(t+1)+" h"+t+" step"+t+"\n";
  for(let t=0;t<4;t++)wb+="  have hc"+t+" : carry (iterPairs initialColumns 31 "+t+").2\n"+
    "      (iterPairs initialColumns 31 "+t+").1 = "+orbit.growth[t]+" :=\n"+
    "    (carry_of_state initialColumns 31 "+t+" row"+t+" h"+t+").trans (by decide)\n";
  wb+="  rcases "+oldModule+".nine_predecessor_nine_step_window with\n"+
    "    ⟨holdAdmissible, holdIncoming, holdWidth9, holdFullRow, holdPrefix, holdUpper,\n"+
    "      holdClock, holdHeads, holdWidth18, holdTerminal⟩\n";
  for(let t=4;t<10;t++)wb+="  have hc"+t+" : carry (iterPairs initialColumns 31 "+t+").2\n"+
    "      (iterPairs initialColumns 31 "+t+").1 = "+orbit.growth[t]+" :=\n"+
    "    (tail_carry "+(t-4)+").trans (holdIncoming ⟨"+(t-1)+", by decide⟩)\n";
  wb+="  have h10 := tail_state 6\n  have h19 := tail_state 15\n"+
    "  have hwidth10 : (iterPairs initialColumns 31 10).1 = 34 := h10.1.trans holdWidth9\n"+
    "  have hwidth19 : (iterPairs initialColumns 31 19).1 = 37 := h19.1.trans holdWidth18\n"+
    "  refine ⟨initial_admissible, ?_, hwidth10, ?_, ?_, ?_, ?_, ?_, hwidth19, ?_⟩\n"+
    "  · intro k\n    rcases incoming_index_cases k with "+Array.from({length:10},(_,k)=>"hk"+k).join(" | ")+"\n";
  for(let k=0;k<10;k++)wb+="    · rw [hk"+k+"]\n      exact hc"+k+"\n";
  wb+="  · intro i\n    have hfit : i.val < (iterPairs oldColumns 31 9).1 := by\n      rw [holdWidth9]\n      exact i.isLt\n"+
    "    exact (h10.2 i.val hfit).trans (holdFullRow i)\n"+
    "  · intro i\n    have hfit : i.val < (iterPairs oldColumns 31 9).1 := by\n"+
    "      rw [holdWidth9]\n      exact Nat.lt_of_lt_of_le i.isLt (by decide : 11 ≤ 34)\n"+
    "    exact (h10.2 i.val hfit).trans (holdPrefix i)\n";
  wb+="  · rw [h10.1]\n    exact (carry_congr_upto (iterPairs initialColumns 31 10).2\n"+
    "      (iterPairs oldColumns 31 9).2 (iterPairs oldColumns 31 9).1 h10.2\n"+
    "      ((iterPairs oldColumns 31 9).1 - 6)\n      (Nat.sub_le (iterPairs oldColumns 31 9).1 6)).trans holdUpper\n";
  wb+="  · intro k\n    have hc :\n"+
    "        carry (iterPairs initialColumns 31 (10 + k.val)).2\n          (iterPairs initialColumns 31 (10 + k.val)).1 =\n"+
    "        carry (iterPairs oldColumns 31 (9 + k.val)).2\n          (iterPairs oldColumns 31 (9 + k.val)).1 := by\n"+
    "      simpa only [← Nat.add_assoc, Nat.reduceAdd] using tail_carry (6 + k.val)\n"+
    "    exact hc.trans (holdClock k)\n";
  wb+="  · intro k\n    have hs :\n"+
    "        (iterPairs initialColumns 31 (10 + k.val)).1 =\n          (iterPairs oldColumns 31 (9 + k.val)).1 ∧\n"+
    "        (∀ i, i < (iterPairs oldColumns 31 (9 + k.val)).1 →\n"+
    "          (iterPairs initialColumns 31 (10 + k.val)).2 i =\n            (iterPairs oldColumns 31 (9 + k.val)).2 i) := by\n"+
    "      simpa only [← Nat.add_assoc, Nat.reduceAdd] using tail_state (6 + k.val)\n"+
    "    have hw := width_at_least_thirty oldColumns (9 + k.val) holdAdmissible\n"+
    "    have hi0 : 0 < (iterPairs oldColumns 31 (9 + k.val)).1 :=\n      Nat.lt_of_lt_of_le (by decide : 0 < 30) hw\n"+
    "    have hi1 : 1 < (iterPairs oldColumns 31 (9 + k.val)).1 :=\n      Nat.lt_of_lt_of_le (by decide : 1 < 30) hw\n"+
    "    exact ⟨(hs.2 0 hi0).trans (holdHeads k).1,\n      (hs.2 1 hi1).trans (holdHeads k).2⟩\n";
  wb+="  · intro i hi\n    have hfit : i < (iterPairs oldColumns 31 18).1 := by rw [← h19.1]; exact hi\n"+
    "    calc\n      (iterPairs initialColumns 31 19).2 i = (iterPairs oldColumns 31 18).2 i :=\n"+
    "        h19.2 i hfit\n      _ ≤ 9 := holdTerminal i hfit";
  addPublic("ten_predecessor_nine_step_window",windowType,wb);

  source+="private theorem early_index_cases (k : Nat) (hk : k < 4) :\n    k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 := by omega\n\n"+
    "private theorem tail_index (k : Nat) (hk : 4 ≤ k) :\n    4 + (k - 4) = k ∧ 3 + (k - 4) = k - 1 := by omega\n\n"+
    "private theorem old_index_fit (k : Fin 20) : k.val - 1 < 19 := by\n  have hk := k.isLt\n  omega\n\n";
  const palType="    Lychrel196.orbit "+seed+" 20 = "+spec.first_palindrome+" ∧\n"+
    "    Lychrel196.Palindrome (Lychrel196.orbit "+seed+" 20) ∧\n"+
    "      (∀ k : Fin 20, ¬ Lychrel196.Palindrome\n        (Lychrel196.orbit "+seed+" k.val))";
  let pb="  have hold := "+oldModule+".numeric_first_palindrome_at_nineteen\n"+
    "  have hj : Lychrel196.orbit "+seed+" 20 =\n      Lychrel196.orbit "+oldSeed+" 19 := numeric_tail 16\n"+
    "  refine ⟨hj.trans hold.1, ?_, ?_⟩\n  · rw [hj]\n    exact hold.2.1\n  · intro k\n    by_cases hk : k.val < 4\n"+
    "    · rcases early_index_cases k.val hk with hk0 | hk1 | hk2 | hk3\n";
  for(let k=0;k<4;k++)pb+="      · rw [hk"+k+", numeric_orbit"+k+"]\n        decide\n";
  pb+="    · have hk4 : 4 ≤ k.val := Nat.le_of_not_gt hk\n"+
    "      have ht := tail_index k.val hk4\n      have htail := numeric_tail (k.val - 4)\n"+
    "      rw [ht.1, ht.2] at htail\n      have hfit : k.val - 1 < 19 := old_index_fit k\n"+
    "      rw [htail]\n      exact hold.2.2 ⟨k.val - 1, hfit⟩";
  addPublic("numeric_first_palindrome_at_twenty",palType,pb);
  const counterType="    ¬ (∀ (n : Nat) (d f : Nat → Nat) (L : Nat), Canonical n d L →\n"+
    "      (∀ i : Fin L, columnSum d L i.val = f i.val) →\n"+
    "      n % 11 = 0 → n % 9 = 2 → Admissible L f →\n"+
    "      (∀ k : Fin 10,\n        carry (iterPairs f L k.val).2 (iterPairs f L k.val).1 =\n"+
    "          ("+list(spec.incoming_growth)+" : List Nat).getD k.val 0) →\n"+
    "      (∀ i : Fin 11,\n        (iterPairs f L 10).2 i.val = ("+list(spec.distinguished_prefix)+" : List Nat).getD i.val 0) →\n"+
    "      carry (iterPairs f L 10).2 ((iterPairs f L 10).1 - 6) = 1 →\n"+
    "      (∀ k : Fin 9,\n        carry (iterPairs f L (10 + k.val)).2 (iterPairs f L (10 + k.val)).1 =\n"+
    "          ("+list(spec.future_growth)+" : List Nat).getD k.val 0) →\n"+
    "      (∀ k : Fin 7,\n        (iterPairs f L (10 + k.val)).2 0 =\n"+
    "          ("+list(spec.head0)+" : List Nat).getD k.val 0 ∧\n"+
    "        (iterPairs f L (10 + k.val)).2 1 =\n"+
    "          ("+list(spec.head1)+" : List Nat).getD k.val 0) →\n"+
    "      ¬ (∀ i, i < (iterPairs f L 19).1 → (iterPairs f L 19).2 i ≤ 9))";
  const cb="  intro hall\n"+
    "  rcases residue_zero_ancestor_numeral_realizes_columns with ⟨hcanonical, hfold, hmod11, hmod9⟩\n"+
    "  rcases ten_predecessor_nine_step_window with\n"+
    "    ⟨ha, hincoming, _hwidth10, _hfullrow10, hprefix, hupper, hclock, hheads, _hwidth19, hterminal⟩\n"+
    "  exact hall "+seed+" initialDigits initialColumns 31\n"+
    "    hcanonical hfold hmod11 hmod9 ha hincoming hprefix hupper hclock hheads hterminal";
  addPublic("ten_predecessors_and_residues_do_not_exclude_forward_terminal",counterType,cb);
  source+="end "+moduleName+"\n";
  let audit="import "+moduleName+"\n\nopen DecimalDigits FoldedDecimal\nopen OverflowCarryNormalization CarryHistory\nopen "+moduleName+"\n\n"+
    "set_option autoImplicit false\nset_option Elab.async false\nset_option maxRecDepth 100000\nset_option maxHeartbeats 4000000\n\n";
  for(const p of publics)audit+="example"+p.rawtype+" := by\n  exact "+p.fqn+"\n\n#print axioms "+p.fqn+"\n\n";
  return {source,audit,publics,asColumnsBlock,helpers,originalJoinBlock,joinBlock};
}


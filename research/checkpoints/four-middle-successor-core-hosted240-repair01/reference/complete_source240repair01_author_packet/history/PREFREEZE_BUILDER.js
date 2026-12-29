function build240Repair01(original){
 const ops=[];
 function replace(before,after,label){
  if(before===after)throw Error("Empty delta "+label);
  const count=original.split(before).length-1;
  if(count!==1)throw Error(label+" occurrence count "+count);
  original=original.replace(before,after);ops.push({label,before,after,occurrences:1});
 }
 replace("  have iL : i<L := by omega\n  have uChoices : U i=5 ∨ U i=6 := by omega",
 "  have iL : i<L := by\n    rw [hLW]\n    exact Nat.lt_trans inside (Nat.lt_succ_self W)\n  have pBit := row_bit P W (W-i) hP (Nat.sub_le _ _)\n  have pValue := matched.1\n  obtain ⟨uChoices,baseBound,notHead⟩ :=\n    four_middle_entry_arithmetic base (U i) (P i) (carry P (W-i))\n      baseChoices uCurrent pBit pValue","entry_and_domain");
 replace("  have currentBalance : Q i+29=8*base+4*a+2*b+c := by omega",
 "  have currentBalance : Q i+29=8*base+4*a+2*b+c :=\n    four_middle_balance_arithmetic base (U i) (Q i) a b c uCurrent qBalance","current_balance");
 replace("  have pBit := row_bit P W (W-i) hP (Nat.sub_le _ _)\n  have pValue := matched.1\n  have notHead : P i≠10 := by omega\n","", "remove_old_context_not_head");
 replace("  have jL : j<L := by omega",
 "  have jL : j<L := by\n    rw [hLW]\n    exact Nat.lt_trans room (Nat.lt_succ_self W)","next_domain");
 replace("    hP room hGrowP hPU (by omega) matched).2",
 "    hP room hGrowP hPU baseBound matched).2","phase_base_bound");
 replace("  have nextBounds : 3≤U j ∧ U j≤15 := by\n    rcases phase with ⟨nextBase,nextBound,_nextMatch,value⟩ |\n      ⟨_nextLower,value⟩ | ⟨_nextUpper,value⟩ <;> omega",
 "  have nextBounds : 3≤U j ∧ U j≤15 :=\n    four_middle_phase_bounds base (U j) baseChoices (by\n      rcases phase with ⟨nextBase,nextBound,_nextMatch,value⟩ |\n        ⟨_nextLower,value⟩ | ⟨_nextUpper,value⟩\n      · exact Or.inl ⟨nextBase,nextBound,value⟩\n      · exact Or.inr (Or.inl value)\n      · exact Or.inr (Or.inr value))","phase_scalar_projection");
 replace("      (by omega) naBit nbBit ncBit hu ht hr rfl nextT nextR\n    have lower := range.2 rfl\n    omega",
 "      (Nat.le_trans nextBounds.2 (by decide)) naBit nbBit ncBit hu ht hr rfl nextT nextR\n    have lower := range.2 rfl\n    exact (by decide : ¬(17≤15)) (Nat.le_trans lower nextBounds.2)","all_one_contradiction");
 replace("  have baseFourRange : base=4 → 3≤Q i ∧ Q i≤9 := by\n    intro four\n    omega\n  have baseFiveRange : base=5 → 11≤Q i ∧ Q i≤17 := by\n    intro five\n    omega",
 "  have qArithmetic :=\n    four_middle_current_q_arithmetic base (Q i) a b c\n      aBit bBit cBit currentBalance notAllOne\n  have baseFourRange : base=4 → 3≤Q i ∧ Q i≤9 := qArithmetic.1\n  have baseFiveRange : base=5 → 11≤Q i ∧ Q i≤17 := qArithmetic.2.1","current_q_projection");
 replace("    · have terminal : W=j+1 := by omega\n      have cut : L-(j+1)=1 := by omega\n      have headLow := head_ten_next_low_zero P U W hP hGrowP hPU hP0\n      have zero : na=0 := by simpa only [na,cut] using headLow\n      omega",
 "    · have cut : L-(j+1)=1 :=\n        four_middle_terminal_cut W L j hLW room roomAfter\n      have headLow := head_ten_next_low_zero P U W hP hGrowP hPU hP0\n      have zero : na=0 := by simpa only [na,cut] using headLow\n      exact False.elim ((by decide : (1:Nat)≠0) (one.symm.trans zero))","terminal_cut");
 replace("    have zeros : a=0 ∧ b=0 ∧ c=0 := by omega",
 "    have zeros : a=0 ∧ b=0 ∧ c=0 := qArithmetic.2.2.1 selected","minimum_bits");
 replace("      (U j) (T j) (R j) (Q j) na nb nc (by omega) naBit",
 "      (U j) (T j) (R j) (Q j) na nb nc\n      (Nat.le_trans (by decide : 2≤3) nextBounds.1) naBit","minimum_lower_bound");
 replace("      · obtain ⟨uTwo,_rest⟩ := small\n        omega",
 "      · obtain ⟨uTwo,_rest⟩ := small\n        exact False.elim\n          ((by decide : ¬(3≤2)) (by simpa only [uTwo] using nextBounds.1))","minimum_two_exclusion");
 replace("      rcases phase with ⟨nextBase,_bound,nextMatched,value⟩ |\n        ⟨lower,value⟩ | ⟨_upper,value⟩\n      · have baseFour : base=4 := by omega\n        have zeroBase : nextBase=0 := by omega\n        exact Or.inl ⟨baseFour,by simpa only [zeroBase] using nextMatched⟩\n      · exact Or.inr ⟨by omega,lower⟩\n      · omega",
 "      rcases phase with ⟨nextBase,bound,nextMatched,value⟩ |\n        ⟨lower,value⟩ | ⟨_upper,value⟩\n      · have chosen :=\n          (four_middle_matched_selection base (U j) nextBase\n            baseChoices bound value).1 uFour\n        exact Or.inl ⟨chosen.1,by simpa only [chosen.2] using nextMatched⟩\n      · exact Or.inr ⟨\n          (four_middle_lower_selection base (U j) baseChoices value).1 uFour,lower⟩\n      · exact False.elim\n          ((four_middle_upper_selection base (U j) baseChoices value).1 uFour)","minimum_phase_selection");
 replace("    have pattern : a=1 ∧ b=1 ∧ c=0 := by omega",
 "    have pattern : a=1 ∧ b=1 ∧ c=0 := qArithmetic.2.2.2 selected","maximum_bits");
 replace("      have qChoices : Q j=0 ∨ Q j=1 := by omega",
 "      have qChoices : Q j=0 ∨ Q j=1 := by\n        rw [qActual]\n        exact four_middle_bit_choices nc ncBit","maximum_actual_bit_choices");
 replace("        · rcases uAlternatives with nine | fourteen\n          · exact Or.inl ⟨nextBase,nextBound,by omega,nextMatched,nine⟩\n          · have baseFive : base=5 := by omega\n            have nineBase : nextBase=9 := by omega\n            exact Or.inr (Or.inr ⟨baseFive,\n              by simpa only [nineBase] using nextMatched,fourteen⟩)\n        · omega\n        · exact Or.inr (Or.inl ⟨by omega,upper,by omega⟩)",
 "        · have chosen :=\n            four_middle_matched_selection base (U j) nextBase\n              baseChoices nextBound value\n          rcases uAlternatives with nine | fourteen\n          · exact Or.inl ⟨nextBase,nextBound,chosen.2.1 nine,nextMatched,nine⟩\n          · have selected := chosen.2.2.1 fourteen\n            exact Or.inr (Or.inr ⟨selected.1,\n              by simpa only [selected.2] using nextMatched,fourteen⟩)\n        · exact False.elim\n            ((four_middle_lower_selection base (U j) baseChoices value).2.1 uAlternatives)\n        · have chosen :=\n            (four_middle_upper_selection base (U j) baseChoices value).2.1 uAlternatives\n          exact Or.inr (Or.inl ⟨chosen.1,upper,chosen.2⟩)","maximum_regular_phase_selection");
 replace("        rcases phase with ⟨_nextBase,nextBound,_nextMatched,value⟩ |\n          ⟨_lower,value⟩ | ⟨upper,value⟩\n        · omega\n        · omega\n        · exact ⟨by omega,upper⟩",
 "        rcases phase with ⟨nextBase,nextBound,_nextMatched,value⟩ |\n          ⟨_lower,value⟩ | ⟨upper,value⟩\n        · exact False.elim\n            ((four_middle_matched_selection base (U j) nextBase\n              baseChoices nextBound value).2.2.2 uFifteen)\n        · exact False.elim\n            ((four_middle_lower_selection base (U j) baseChoices value).2.2 uFifteen)\n        · exact ⟨\n            (four_middle_upper_selection base (U j) baseChoices value).2.2 uFifteen,upper⟩","maximum_fifteen_phase_selection");
 replace("      have pjNotHead : P j≠10 := by omega",
 "      have pjNotHead : P j≠10 := by\n        intro head\n        exact (by decide : (9:Nat)≠10) (pjNine.symm.trans head)","maximum_fifteen_nonhead");
 replace("      have tDiv15 : (T j+1)/10=1 := by omega\n      have rDiv15 : R j/10=0 := by omega",
 "      obtain ⟨tDiv15,rDiv15⟩ :=\n        four_middle_fifteen_quotients (T j) (R j) na nb\n          naBit nbBit tBalance15 rBalance15","maximum_fifteen_quotients");
 const helpers=String.raw`/- Proof-local arithmetic isolation for the measured support declaration.
   All existing statements remain unchanged; native verification is pending. -/
private theorem four_middle_entry_arithmetic
    (base u p d : Nat)
    (choices : base=4 ∨ base=5) (value : u=base+1)
    (_bit : d≤1) (matchedValue : p=base+9*d) :
    (u=5 ∨ u=6) ∧ base≤9 ∧ p≠10 := by
  omega

private theorem four_middle_balance_arithmetic
    (base u q a b c : Nat)
    (value : u=base+1) (balance : q+37=8*u+4*a+2*b+c) :
    q+29=8*base+4*a+2*b+c := by
  omega

private theorem four_middle_phase_bounds
    (base u : Nat) (choices : base=4 ∨ base=5)
    (phase : (∃ nextBase,nextBase≤9 ∧ u=base+nextBase) ∨
      u+1=base ∨ u=base+10) :
    3≤u ∧ u≤15 := by
  rcases phase with ⟨nextBase,nextBound,value⟩ | value | value <;> omega

private theorem four_middle_current_q_arithmetic
    (base q a b c : Nat)
    (aBit : a≤1) (bBit : b≤1) (cBit : c≤1)
    (balance : q+29=8*base+4*a+2*b+c)
    (notAllOne : ¬(a=1 ∧ b=1 ∧ c=1)) :
    (base=4 → 3≤q ∧ q≤9) ∧
    (base=5 → 11≤q ∧ q≤17) ∧
    (q+29=8*base → a=0 ∧ b=0 ∧ c=0) ∧
    (q+23=8*base → a=1 ∧ b=1 ∧ c=0) := by
  omega

private theorem four_middle_terminal_cut
    (W L j : Nat) (width : L=W+1)
    (inside : j<W) (noRoom : ¬j+1<W) :
    L-(j+1)=1 := by
  omega

private theorem four_middle_matched_selection
    (base u nextBase : Nat)
    (choices : base=4 ∨ base=5) (bound : nextBase≤9)
    (value : u=base+nextBase) :
    (u=4 → base=4 ∧ nextBase=0) ∧
    (u=9 → base+nextBase=9) ∧
    (u=14 → base=5 ∧ nextBase=9) ∧ u≠15 := by
  omega

private theorem four_middle_lower_selection
    (base u : Nat)
    (choices : base=4 ∨ base=5) (value : u+1=base) :
    (u=4 → base=5) ∧ ¬(u=9 ∨ u=14) ∧ u≠15 := by
  omega

private theorem four_middle_upper_selection
    (base u : Nat)
    (_choices : base=4 ∨ base=5) (value : u=base+10) :
    u≠4 ∧ ((u=9 ∨ u=14) → base=4 ∧ u=14) ∧
      (u=15 → base=5) := by
  omega

private theorem four_middle_bit_choices (bit : Nat) (bound : bit≤1) :
    bit=0 ∨ bit=1 := by
  omega

private theorem four_middle_fifteen_quotients
    (t r a b : Nat) (aBit : a≤1) (bBit : b≤1)
    (tValue : t=10+a) (rValue : r=1+2*a+b) :
    (t+1)/10=1 ∧ r/10=0 := by
  omega

`;
 replace("theorem same_four_middle_low011_support",helpers+"theorem same_four_middle_low011_support","insert_ten_scalar_helpers");
 return {source:original,operations:ops,new_helpers:helpers};
}

import P196.Agent107FoldedTransducer.Agent107TransducerDefs

set_option maxHeartbeats 2000000

/-!
The first count-four alias has an unrestricted two-step predecessor, but its
unique original parent has coefficient-word value10934300, congruent to3
modulo11. The established original numeric orbit theorem excludes that
history from stage6 onward. The closed196 seed and the finite earlier
stages are instantiated explicitly.
-/

namespace Agent107.FoldedTransducer.FirstCountFourModEleven

open DecimalDigits FoldedDecimal OverflowCarryNormalization

def firstAlias : Word := ⟨[1, 0, 12, 7], none⟩
def firstParent : Word := ⟨[10, 9, 2], some 14⟩

private theorem four_pair_output (W : Nat) (r : Nat → Nat) (w : Word)
    (hLength : w.pairs.length = 4) (hNone : w.center = none)
    (h : foldPrefix W r = w) :
    W = 8 ∧ ∀ i, i < 4 → r i = w.pairs.getD i 0 := by
  have hp := congrArg (fun z : Word => z.pairs.length) h
  change (List.ofFn (fun i : Fin (W / 2) => r i.val)).length = w.pairs.length at hp
  rw [List.length_ofFn, hLength] at hp
  have hc := congrArg Word.center h
  change inputCenter W r = w.center at hc
  rw [hNone] at hc
  have he : W % 2 = 0 := by
    by_cases he : W % 2 = 0
    · exact he
    · have hh : (some (r (W / 2)) : Option Nat) = none := by
        simpa only [inputCenter, if_neg he] using hc
      cases hh
  have hm := Nat.mod_add_div W 2
  have hW : W = 8 := by omega
  refine ⟨hW, ?_⟩
  intro i hi
  have hi' : i < W / 2 := by omega
  have hv := congrArg (fun z : Word => z.pairs.getD i 0) h
  change (List.ofFn (fun j : Fin (W / 2) => r j.val)).getD i 0 =
    w.pairs.getD i 0 at hv
  simpa only [List.getD_eq_getElem?_getD, List.getElem?_ofFn,
    dif_pos hi', Option.getD_some] using hv

private theorem nonoverflow_head_one :
    ∀ (x : Fin 19) (b : Fin 2), 0 < x.val →
      (x.val + b.val) / 10 = 0 →
      x.val % 10 + (x.val + b.val) % 10 = 1 → False := by
  decide

private theorem ten_bit_mod :
    ∀ b : Fin 2, (10 + b.val) % 10 = b.val := by
  decide

private theorem overflow_window (q : Nat → Nat)
    (hs : ∀ j, j < 7 → q j = q (7 - 1 - j)) (hc : carry q 7 = 1) :
    nextColumns q 7 1 =
        (q 1 + carry q 1) % 10 + (q 0 + carry q 6) % 10 ∧
    nextColumns q 7 2 =
        (q 2 + carry q 2) % 10 + (q 1 + carry q 5) % 10 ∧
    nextColumns q 7 3 =
        (q 3 + carry q 3) % 10 + (q 2 + carry q 4) % 10 := by
  have d0 : extended q 7 6 = (q 0 + carry q 6) % 10 :=
    folded_delay_update q 7 0 (by decide) hs
  have d1 : extended q 7 5 = (q 1 + carry q 5) % 10 :=
    folded_delay_update q 7 1 (by decide) hs
  have d2 : extended q 7 4 = (q 2 + carry q 4) % 10 :=
    folded_delay_update q 7 2 (by decide) hs
  refine ⟨?_, ?_, ?_⟩
  · calc
      nextColumns q 7 1 = (q 1 + carry q 1) % 10 + extended q 7 6 :=
        folded_emission_overflow q 7 1 (by decide) hc
      _ = _ := by rw [d0]
  · calc
      nextColumns q 7 2 = (q 2 + carry q 2) % 10 + extended q 7 5 :=
        folded_emission_overflow q 7 2 (by decide) hc
      _ = _ := by rw [d1]
  · calc
      nextColumns q 7 3 = (q 3 + carry q 3) % 10 + extended q 7 4 :=
        folded_emission_overflow q 7 3 (by decide) hc
      _ = _ := by rw [d2]

private theorem zero_second_row :
    ∀ (x : Fin 19) (b c : Fin 2),
      (x.val + c.val) / 10 = b.val →
      (x.val + 1) % 10 + b.val = 0 →
      x.val = 9 ∧ b.val = 0 ∧ c.val = 0 := by
  decide

private theorem twelve_third_row :
    ∀ (x : Fin 19) (b : Fin 2),
      (x.val + b.val) / 10 = 0 →
      (x.val + 1) % 10 + 9 = 12 →
      x.val = 2 := by
  decide

private theorem seven_center_row :
    ∀ (x : Fin 19) (b : Fin 2),
      x.val / 10 = b.val →
      x.val % 2 = 0 →
      x.val % 10 + (2 + b.val) % 10 = 7 →
      x.val = 14 ∧ b.val = 1 := by
  decide

/-- The exact original parent of bamhA has width seven, folded word kjcI,
and full coefficient-word value 10934300. -/
theorem first_alias_original_predecessor
    (L : Nat) (q : Nat → Nat) (ha : Admissible L q)
    (heq : foldPrefix (nextWidth q L) (nextColumns q L) = firstAlias) :
    L = 7 ∧ foldPrefix L q = firstParent ∧ value q L = 10934300 := by
  obtain ⟨hW, hOut⟩ := four_pair_output
    (nextWidth q L) (nextColumns q L) firstAlias (by rfl) (by rfl) heq
  have hBound := ha.2.2.1
  have hSym := ha.2.2.2.1
  have hHead : nextColumns q L 0 = 1 := hOut 0 (by decide)
  have hCarryBound : carry q L ≤ 1 := carry_bounded q L hBound L (by omega)
  by_cases hNo : carry q L = 0
  · have hb : carry q (L - 1) ≤ 1 :=
      carry_bounded q L hBound (L - 1) (by omega)
    have hRight : (q 0 + carry q (L - 1)) / 10 = 0 := by
      have ht := folded_carry_transition q L 0 ha.1 hSym
      simpa only [Nat.sub_zero, hNo] using ht.2.symm
    have hZero : carry q 0 = 0 := rfl
    have hEmit : q 0 % 10 + (q 0 + carry q (L - 1)) % 10 = 1 := by
      have he := folded_emission_no_overflow q L 0 ha.1 hSym hNo
      simpa only [hZero, Nat.add_zero, Nat.sub_zero] using he.symm.trans hHead
    exact False.elim (nonoverflow_head_one
      ⟨q 0, by have := hBound 0 ha.1; omega⟩
      ⟨carry q (L - 1), by omega⟩ ha.2.1 hRight hEmit)
  · have hOne : carry q L = 1 := by omega
    have hPlus : L + 1 = 8 := by
      simpa only [nextWidth, if_neg hNo] using hW
    have hL : L = 7 := by omega
    subst L
    have hCarry1 : carry q 1 ≤ 1 := carry_bounded q 7 hBound 1 (by decide)
    have ho := next_column_overflow_outer q 7 (by decide) hOne
    rw [hHead] at ho
    have hPos := ha.2.1
    have hQ0 : q 0 = 10 := by omega
    have hC1 : carry q 1 = 1 := by omega
    have hb : carry q 6 ≤ 1 := carry_bounded q 7 hBound 6 (by decide)
    have hc : carry q 5 ≤ 1 := carry_bounded q 7 hBound 5 (by decide)
    have hd : carry q 4 ≤ 1 := carry_bounded q 7 hBound 4 (by decide)
    have hWindow := overflow_window q hSym hOne
    have hSecond : nextColumns q 7 1 = 0 := hOut 1 (by decide)
    have hThird : nextColumns q 7 2 = 12 := hOut 2 (by decide)
    have hFourth : nextColumns q 7 3 = 7 := hOut 3 (by decide)
    have hTen : (10 + carry q 6) % 10 = carry q 6 :=
      ten_bit_mod ⟨carry q 6, by omega⟩
    have hFirstOutput : (q 1 + 1) % 10 + carry q 6 = 0 := by
      simpa only [hQ0, hC1, hTen] using hWindow.1.symm.trans hSecond
    have hFirstCarry : (q 1 + carry q 5) / 10 = carry q 6 :=
      (folded_carry_transition q 7 1 (by decide) hSym).2.symm
    obtain ⟨hQ1, hC6, hC5⟩ := zero_second_row
      ⟨q 1, by have := hBound 1 (by decide); omega⟩
      ⟨carry q 6, by omega⟩ ⟨carry q 5, by omega⟩ hFirstCarry hFirstOutput
    change q 1 = 9 at hQ1
    change carry q 6 = 0 at hC6
    change carry q 5 = 0 at hC5
    have hC2 : carry q 2 = 1 := by
      change (q 1 + carry q 1) / 10 = 1
      rw [hQ1, hC1]
    have hSecondCarry : (q 2 + carry q 4) / 10 = 0 :=
      (folded_carry_transition q 7 2 (by decide) hSym).2.symm.trans hC5
    have hSecondOutput : (q 2 + 1) % 10 + 9 = 12 := by
      simpa only [hC2, hQ1, hC5] using hWindow.2.1.symm.trans hThird
    have hQ2 : q 2 = 2 := twelve_third_row
      ⟨q 2, by have := hBound 2 (by decide); omega⟩
      ⟨carry q 4, by omega⟩ hSecondCarry hSecondOutput
    have hC3 : carry q 3 = 0 := by
      change (q 2 + carry q 2) / 10 = 0
      rw [hQ2, hC2]
    have hCenterCarry : q 3 / 10 = carry q 4 := by
      change q 3 / 10 = (q 3 + carry q 3) / 10
      rw [hC3, Nat.add_zero]
    have hCenterEven : q 3 % 2 = 0 := ha.2.2.2.2 3 (by decide) (by decide)
    have hCenterOutput : q 3 % 10 + (2 + carry q 4) % 10 = 7 := by
      simpa only [hC3, hQ2, Nat.add_zero] using hWindow.2.2.symm.trans hFourth
    obtain ⟨hQ3, hC4⟩ := seven_center_row
      ⟨q 3, by have := hBound 3 (by decide); omega⟩
      ⟨carry q 4, by omega⟩ hCenterCarry hCenterEven hCenterOutput
    change q 3 = 14 at hQ3
    change carry q 4 = 1 at hC4
    have hQ4 : q 4 = 2 := (hSym 4 (by decide)).trans hQ2
    have hQ5 : q 5 = 9 := (hSym 5 (by decide)).trans hQ1
    have hQ6 : q 6 = 10 := (hSym 6 (by decide)).trans hQ0
    refine ⟨rfl, ?_, ?_⟩
    · change (⟨[q 0, q 1, q 2], some (q 3)⟩ : Word) =
        ⟨[10, 9, 2], some 14⟩
      rw [hQ0, hQ1, hQ2, hQ3]
    · simp only [value, hQ0, hQ1, hQ2, hQ3, hQ4, hQ5, hQ6] <;> decide

/-- A mod11-valid coefficient source cannot have bamhA as its physical image. -/
theorem first_alias_not_from_mod11_valid_source
    (L : Nat) (q : Nat → Nat) (ha : Admissible L q)
    (hZero : value q L % 11 = 0) :
    foldPrefix (nextWidth q L) (nextColumns q L) ≠ firstAlias := by
  intro h
  have hValue := (first_alias_original_predecessor L q ha h).2.2
  have hFalse : 10934300 % 11 = 0 :=
    (congrArg (fun n : Nat => n % 11) hValue).symm.trans hZero
  exact (by decide : 10934300 % 11 ≠ 0) hFalse

/-- Source stage k represents the numeric iterate k+1. The established
six-step original modular theorem therefore applies to source stages ≥5. -/
theorem original196_source_mod11_after_five
    (d q : Nat → Nat) (L k : Nat) (hCan : Canonical 196 d L)
    (hRep : ∀ i, i < L → columnSum d L i = q i) (hk : 5 ≤ k) :
    value (iterPairs q L k).2 (iterPairs q L k).1 % 11 = 0 := by
  obtain ⟨e, hE, hR⟩ := iterPairs_representation 196 d q L k hCan hRep
  have hValue := step_eq_word_value (Lychrel196.orbit 196 k) e
    (iterPairs q L k).2 (iterPairs q L k).1 hE hR
  have hZero := AstraModular.orbit_mod11_eq_zero_of_six_le
    196 (k + 1) (by decide) (by omega)
  change Lychrel196.step (Lychrel196.orbit 196 k) % 11 = 0 at hZero
  exact (congrArg (fun n : Nat => n % 11) hValue).symm.trans hZero

/-- Every canonical representation of the literal196 orbit avoids the first
alias at target stages ≥6; the previous source has mod11 value zero. -/
theorem original196_first_alias_ne_after_six
    (d q : Nat → Nat) (L k : Nat) (hCan : Canonical 196 d L)
    (hRep : ∀ i, i < L → columnSum d L i = q i) (hk : 6 ≤ k) :
    foldPrefix (iterPairs q L k).1 (iterPairs q L k).2 ≠ firstAlias := by
  have ha : Admissible L q := NormalizationBridge.admissible_congr
    L (columnSum d L) q (NormalizationBridge.canonical_admissible 196 d L hCan) hRep
  have hZero := original196_source_mod11_after_five d q L (k - 1) hCan hRep (by omega)
  have hNe := first_alias_not_from_mod11_valid_source
    (iterPairs q L (k - 1)).1 (iterPairs q L (k - 1)).2
    (CarryHistory.iterPairs_admissible q L (k - 1) ha) hZero
  change foldPrefix (iterPairs q L ((k - 1) + 1)).1
    (iterPairs q L ((k - 1) + 1)).2 ≠ firstAlias at hNe
  have hIndex : (k - 1) + 1 = k := by omega
  simpa only [hIndex] using hNe

/-- The exact column-sum source of the literal decimal number196. -/
def seed196Columns : Nat → Nat := columnSum DecimalWidthGrowth.digits196 3

theorem seed196_canonical : Canonical 196 DecimalWidthGrowth.digits196 3 := by
  have hDigits : ∀ i : Fin 3, DecimalWidthGrowth.digits196 i.val ≤ 9 := by decide
  refine ⟨by decide, ?_, by decide, by decide⟩
  intro i hi
  exact hDigits ⟨i, hi⟩

/-- No free realizability hypothesis is needed for the actual literal seed. -/
theorem literal196_first_alias_ne_after_six (k : Nat) (hk : 6 ≤ k) :
    foldPrefix (iterPairs seed196Columns 3 k).1
      (iterPairs seed196Columns 3 k).2 ≠ firstAlias :=
  original196_first_alias_ne_after_six DecimalWidthGrowth.digits196
    seed196Columns 3 k seed196_canonical (fun _ _ => rfl) hk

/-- The first six literal stages are checked directly; all later stages
follow from original arithmetic. This excludes one fixed alias, not BadWord. -/
theorem literal196_first_alias_ne_all_times (k : Nat) :
    foldPrefix (iterPairs seed196Columns 3 k).1
      (iterPairs seed196Columns 3 k).2 ≠ firstAlias := by
  by_cases hk : 6 ≤ k
  · exact literal196_first_alias_ne_after_six k hk
  · have hEarly : ∀ i : Fin 6,
        foldPrefix (iterPairs seed196Columns 3 i.val).1
          (iterPairs seed196Columns 3 i.val).2 ≠ firstAlias := by decide
    exact hEarly ⟨k, by omega⟩

#print axioms first_alias_original_predecessor
#print axioms first_alias_not_from_mod11_valid_source
#print axioms original196_source_mod11_after_five
#print axioms original196_first_alias_ne_after_six
#print axioms literal196_first_alias_ne_after_six
#print axioms literal196_first_alias_ne_all_times

end Agent107.FoldedTransducer.FirstCountFourModEleven

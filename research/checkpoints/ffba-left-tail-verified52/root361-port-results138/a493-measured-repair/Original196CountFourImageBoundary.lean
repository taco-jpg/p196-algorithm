import P196.Agent107FoldedTransducer.Agent107TransducerDefs

/-!
Concrete original-image boundaries for the saved count-four conflict.
The first switch has an explicit two-step original realization.
The second switch cannot have two consecutive original predecessors.
No finite observer table or orbit-membership assertion is assumed.
-/

namespace Agent107.FoldedTransducer.CountFourImageBoundary

open DecimalDigits FoldedDecimal OverflowCarryNormalization

def firstAlias : Word := ⟨[1, 0, 12, 7], none⟩
def secondAlias : Word := ⟨[2, 3, 11, 10], none⟩
def middleAlias : Word := ⟨[1, 1, 15, 14], none⟩

private def inverseLow (i : Nat) : Nat := [0, 0, 0, 1, 1].getD i 0
private def inverseHigh (i : Nat) : Nat := [0, 0, 1, 1, 1].getD i 0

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

private theorem middle_second_delay :
    ∀ (x : Fin 19) (b c : Fin 2),
      (x.val + c.val) / 10 = b.val →
      (x.val + 1) % 10 + b.val = 1 →
      (x.val + c.val) % 10 ≤ 1 := by
  decide

private theorem overflow_two_head :
    ∀ (x : Fin 19) (b l : Fin 2),
      (x.val + b.val) / 10 = 1 →
      2 + 10 * l.val = x.val + 1 →
      x.val = 11 ∧ l.val = 1 := by
  decide

private theorem overflow_second_row :
    ∀ (x : Fin 19) (b c : Fin 2),
      (x.val + c.val) / 10 = b.val →
      (x.val + 1) % 10 + (11 + b.val) % 10 = 3 →
      x.val = 1 ∨ x.val = 10 := by
  decide

private theorem overflow_third_after_one :
    ∀ (x : Fin 19) (b c : Fin 2),
      (x.val + c.val) / 10 = b.val →
      x.val % 10 + (1 + b.val) % 10 = 11 →
      (x.val + c.val) % 10 = 0 := by
  decide

private theorem overflow_third_delay_zero (x y b c d : Nat)
    (hx : x ≤ 18) (hy : y ≤ 18) (hb : b ≤ 1) (hc : c ≤ 1) (hd : d ≤ 1)
    (hFirstCarry : (x + c) / 10 = b)
    (hFirstOutput : (x + 1) % 10 + (11 + b) % 10 = 3)
    (hSecondCarry : (y + d) / 10 = c)
    (hSecondOutput : (y + (x + 1) / 10) % 10 + (x + c) % 10 = 11) :
    (y + d) % 10 = 0 := by
  have hr : x = 1 ∨ x = 10 :=
    overflow_second_row ⟨x, by omega⟩ ⟨b, by omega⟩ ⟨c, by omega⟩
      hFirstCarry hFirstOutput
  rcases hr with hx1 | hx10
  · subst x
    change y % 10 + (1 + c) % 10 = 11 at hSecondOutput
    exact overflow_third_after_one ⟨y, by omega⟩ ⟨c, by omega⟩
      ⟨d, by omega⟩ hSecondCarry hSecondOutput
  · subst x
    change (y + 1) % 10 + (10 + c) % 10 = 11 at hSecondOutput
    have hm : (10 + c) % 10 = c := ten_bit_mod ⟨c, by omega⟩
    have hl := Nat.mod_lt (y + 1) (by decide : 0 < 10)
    omega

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

/-- The unique possible middle word for the second switch has no original
admissible predecessor of any width. -/
theorem middle_alias_no_original_predecessor
    (L : Nat) (q : Nat → Nat) (ha : Admissible L q) :
    foldPrefix (nextWidth q L) (nextColumns q L) ≠ middleAlias := by
  intro heq
  obtain ⟨hW, hOut⟩ := four_pair_output
    (nextWidth q L) (nextColumns q L) middleAlias (by rfl) (by rfl) heq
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
    exact nonoverflow_head_one ⟨q 0, by have := hBound 0 ha.1; omega⟩
      ⟨carry q (L - 1), by omega⟩ ha.2.1 hRight hEmit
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
    have hWindow := overflow_window q hSym hOne
    have hSecond : nextColumns q 7 1 = 1 := hOut 1 (by decide)
    have hThird : nextColumns q 7 2 = 15 := hOut 2 (by decide)
    have hTen : (10 + carry q 6) % 10 = carry q 6 :=
      ten_bit_mod ⟨carry q 6, by omega⟩
    have hFirstOutput : (q 1 + 1) % 10 + carry q 6 = 1 := by
      simpa only [hQ0, hC1, hTen] using hWindow.1.symm.trans hSecond
    have hFirstCarry : (q 1 + carry q 5) / 10 = carry q 6 :=
      (folded_carry_transition q 7 1 (by decide) hSym).2.symm
    have hDelay : (q 1 + carry q 5) % 10 ≤ 1 :=
      middle_second_delay ⟨q 1, by have := hBound 1 (by decide); omega⟩
        ⟨carry q 6, by omega⟩ ⟨carry q 5, by omega⟩ hFirstCarry hFirstOutput
    have hMod := Nat.mod_lt (q 2 + carry q 2) (by decide : 0 < 10)
    have hSum : (q 2 + carry q 2) % 10 + (q 1 + carry q 5) % 10 = 15 :=
      hWindow.2.1.symm.trans hThird
    omega

private theorem second_inverse_table :
    ∀ (i : Fin 4) (x : Fin 19) (b : Fin 2),
      (x.val + b.val) / 10 = inverseHigh i.val →
      (x.val + inverseLow i.val) % 10 + (x.val + b.val) % 10 =
        secondAlias.pairs.getD i.val 0 →
      x.val = middleAlias.pairs.getD i.val 0 ∧
        (x.val + inverseLow i.val) / 10 = inverseLow (i.val + 1) ∧
        b.val = inverseHigh (i.val + 1) := by
  decide

private theorem second_nonoverflow_step (q : Nat → Nat)
    (hBound : ∀ j, j < 8 → q j ≤ 18)
    (hSym : ∀ j, j < 8 → q j = q (8 - 1 - j))
    (hNo : carry q 8 = 0)
    (hOut : ∀ j, j < 4 → nextColumns q 8 j = secondAlias.pairs.getD j 0)
    (i : Nat) (hi : i < 4)
    (hLow : carry q i = inverseLow i)
    (hHigh : carry q (8 - i) = inverseHigh i) :
    q i = middleAlias.pairs.getD i 0 ∧
      carry q (i + 1) = inverseLow (i + 1) ∧
      carry q (8 - (i + 1)) = inverseHigh (i + 1) := by
  have hi8 : i < 8 := by omega
  have hb : carry q (8 - 1 - i) ≤ 1 :=
    carry_bounded q 8 hBound (8 - 1 - i) (by omega)
  have ht := folded_carry_transition q 8 i hi8 hSym
  have he := folded_emission_no_overflow q 8 i hi8 hSym hNo
  have hRight : (q i + carry q (8 - 1 - i)) / 10 = inverseHigh i :=
    ht.2.symm.trans hHigh
  have hEmit : (q i + inverseLow i) % 10 + (q i + carry q (8 - 1 - i)) % 10 =
      secondAlias.pairs.getD i 0 := by
    rw [← hLow]
    exact he.symm.trans (hOut i hi)
  have hr := second_inverse_table ⟨i, hi⟩
    ⟨q i, by have := hBound i hi8; omega⟩
    ⟨carry q (8 - 1 - i), by omega⟩ hRight hEmit
  refine ⟨hr.1, ?_, ?_⟩
  · calc
      carry q (i + 1) = (q i + carry q i) / 10 := ht.1
      _ = (q i + inverseLow i) / 10 := by rw [hLow]
      _ = inverseLow (i + 1) := hr.2.1
  · have hind : 8 - (i + 1) = 8 - 1 - i := by omega
    exact (congrArg (carry q) hind).trans hr.2.2

/-- Every admissible original predecessor of the second alias is exactly
the same four-pair middle word; overflow alternatives are excluded. -/
theorem second_alias_original_predecessor
    (L : Nat) (q : Nat → Nat) (ha : Admissible L q)
    (heq : foldPrefix (nextWidth q L) (nextColumns q L) = secondAlias) :
    foldPrefix L q = middleAlias := by
  obtain ⟨hW, hOut⟩ := four_pair_output
    (nextWidth q L) (nextColumns q L) secondAlias (by rfl) (by rfl) heq
  have hBound := ha.2.2.1
  have hSym := ha.2.2.2.1
  have hCarryBound : carry q L ≤ 1 := carry_bounded q L hBound L (by omega)
  by_cases hNo : carry q L = 0
  · have hL : L = 8 := by
      simpa only [nextWidth, if_pos hNo] using hW
    subst L
    have h0 := second_nonoverflow_step q hBound hSym hNo hOut 0
      (by decide) (by rfl) hNo
    have h1 := second_nonoverflow_step q hBound hSym hNo hOut 1
      (by decide) h0.2.1 h0.2.2
    have h2 := second_nonoverflow_step q hBound hSym hNo hOut 2
      (by decide) h1.2.1 h1.2.2
    have h3 := second_nonoverflow_step q hBound hSym hNo hOut 3
      (by decide) h2.2.1 h2.2.2
    have hQ0 : q 0 = 1 := h0.1
    have hQ1 : q 1 = 1 := h1.1
    have hQ2 : q 2 = 15 := h2.1
    have hQ3 : q 3 = 14 := h3.1
    change (⟨[q 0, q 1, q 2, q 3], none⟩ : Word) =
      ⟨[1, 1, 15, 14], none⟩
    rw [hQ0, hQ1, hQ2, hQ3]
  · have hOne : carry q L = 1 := by omega
    have hPlus : L + 1 = 8 := by
      simpa only [nextWidth, if_neg hNo] using hW
    have hL : L = 7 := by omega
    subst L
    have hHead : nextColumns q 7 0 = 2 := hOut 0 (by decide)
    have hSecond : nextColumns q 7 1 = 3 := hOut 1 (by decide)
    have hThird : nextColumns q 7 2 = 11 := hOut 2 (by decide)
    have hFourth : nextColumns q 7 3 = 10 := hOut 3 (by decide)
    have hb : carry q 6 ≤ 1 := carry_bounded q 7 hBound 6 (by decide)
    have hc : carry q 5 ≤ 1 := carry_bounded q 7 hBound 5 (by decide)
    have hd : carry q 4 ≤ 1 := carry_bounded q 7 hBound 4 (by decide)
    have hl : carry q 1 ≤ 1 := carry_bounded q 7 hBound 1 (by decide)
    have hRight0 : (q 0 + carry q 6) / 10 = 1 :=
      (folded_carry_transition q 7 0 (by decide) hSym).2.symm.trans hOne
    have ho := next_column_overflow_outer q 7 (by decide) hOne
    rw [hHead] at ho
    obtain ⟨hQ0, hC1⟩ := overflow_two_head
      ⟨q 0, by have := hBound 0 (by decide); omega⟩
      ⟨carry q 6, by omega⟩ ⟨carry q 1, by omega⟩ hRight0 ho
    change q 0 = 11 at hQ0
    change carry q 1 = 1 at hC1
    have hWindow := overflow_window q hSym hOne
    have hFirstCarry : (q 1 + carry q 5) / 10 = carry q 6 :=
      (folded_carry_transition q 7 1 (by decide) hSym).2.symm
    have hSecondCarry : (q 2 + carry q 4) / 10 = carry q 5 :=
      (folded_carry_transition q 7 2 (by decide) hSym).2.symm
    have hC2 : carry q 2 = (q 1 + 1) / 10 :=
      (folded_carry_transition q 7 1 (by decide) hSym).1.trans
        (congrArg (fun c : Nat => (q 1 + c) / 10) hC1)
    have hFirstOutput :
        (q 1 + 1) % 10 + (11 + carry q 6) % 10 = 3 := by
      simpa only [hQ0, hC1] using hWindow.1.symm.trans hSecond
    have hSecondOutput :
        (q 2 + (q 1 + 1) / 10) % 10 + (q 1 + carry q 5) % 10 = 11 := by
      simpa only [hC2] using hWindow.2.1.symm.trans hThird
    have hDelay : (q 2 + carry q 4) % 10 = 0 :=
      overflow_third_delay_zero (q 1) (q 2) (carry q 6) (carry q 5) (carry q 4)
        (hBound 1 (by decide)) (hBound 2 (by decide)) hb hc hd
        hFirstCarry hFirstOutput hSecondCarry hSecondOutput
    have hMod := Nat.mod_lt (q 3 + carry q 3) (by decide : 0 < 10)
    have hSum : (q 3 + carry q 3) % 10 + (q 2 + carry q 4) % 10 = 10 :=
      hWindow.2.2.symm.trans hFourth
    omega

/-- The second false switch is outside the exact two-step original image. -/
theorem second_alias_no_two_original_steps
    (L : Nat) (q : Nat → Nat) (ha : Admissible L q) :
    foldPrefix
      (nextWidth (nextColumns q L) (nextWidth q L))
      (nextColumns (nextColumns q L) (nextWidth q L)) ≠ secondAlias := by
  intro h
  have hv := NormalizationBridge.admissible_next q L ha
  have hp := second_alias_original_predecessor
    (nextWidth q L) (nextColumns q L) hv h
  exact middle_alias_no_original_predecessor L q ha hp

/-- The exact two-step obstruction also holds at every later original time. -/
theorem second_alias_ne_iterate_after_two
    (q : Nat → Nat) (L k : Nat) (ha : Admissible L q) :
    foldPrefix (iterPairs q L (k + 2)).1 (iterPairs q L (k + 2)).2 ≠ secondAlias := by
  change foldPrefix
    (nextWidth
      (nextColumns (iterPairs q L k).2 (iterPairs q L k).1)
      (nextWidth (iterPairs q L k).2 (iterPairs q L k).1))
    (nextColumns
      (nextColumns (iterPairs q L k).2 (iterPairs q L k).1)
      (nextWidth (iterPairs q L k).2 (iterPairs q L k).1)) ≠ secondAlias
  exact second_alias_no_two_original_steps
    (iterPairs q L k).1 (iterPairs q L k).2
    (CarryHistory.iterPairs_admissible q L k ha)

/-- A concrete admissible source for the first switch's two-step realization.
Its word is felE; no membership in the196 orbit is asserted. -/
def firstSource (i : Nat) : Nat :=
  [5, 4, 11, 6, 11, 4, 5].getD i 0

private theorem first_source_admissible : Admissible 7 firstSource := by
  have hf : ∀ i : Fin 7,
      firstSource i.val ≤ 18 ∧
      firstSource i.val = firstSource (7 - 1 - i.val) ∧
      (i.val = 7 - 1 - i.val → firstSource i.val % 2 = 0) := by
    decide
  refine ⟨by decide, by decide, ?_, ?_, ?_⟩
  · intro i hi
    exact (hf ⟨i, hi⟩).1
  · intro i hi
    exact (hf ⟨i, hi⟩).2.1
  · intro i hi hc
    exact (hf ⟨i, hi⟩).2.2 hc

/-- The earlier first switch survives a two-step physical-image restriction:
the exact original trajectory is felE → kjcI → bamhA. -/
theorem first_alias_has_two_original_steps :
    Admissible 7 firstSource ∧
    foldPrefix (iterPairs firstSource 7 1).1 (iterPairs firstSource 7 1).2 =
      (⟨[10, 9, 2], some 14⟩ : Word) ∧
    foldPrefix (iterPairs firstSource 7 2).1 (iterPairs firstSource 7 2).2 =
      firstAlias := by
  refine ⟨first_source_admissible, ?_, ?_⟩
  · decide
  · decide

#print axioms middle_alias_no_original_predecessor
#print axioms second_alias_original_predecessor
#print axioms second_alias_no_two_original_steps
#print axioms second_alias_ne_iterate_after_two
#print axioms first_alias_has_two_original_steps

end Agent107.FoldedTransducer.CountFourImageBoundary

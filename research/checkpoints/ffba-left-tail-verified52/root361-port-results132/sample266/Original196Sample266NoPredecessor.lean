import P196.Agent107FoldedTransducer.Agent107TransducerDefs

/-!
A concrete saved current-mask alias has no predecessor under the original
folded decimal map.  This is the eleven-pair, no-center word from sample 266.
It is not an assertion that a selected numeric realization belongs to the
196 orbit.  The obstruction is the exact mismatch of the two center carries.
-/

namespace Agent107.FoldedTransducer.Sample266NoPredecessor

open DecimalDigits FoldedDecimal OverflowCarryNormalization

def sample266 : Word :=
  ⟨[13, 6, 12, 11, 15, 11, 15, 16, 3, 12, 5], none⟩

private def forcedLow (i : Nat) : Nat :=
  [0, 0, 1, 0, 1, 1, 0, 0, 1, 0, 0, 0].getD i 0

private def forcedHigh (i : Nat) : Nat :=
  [0, 1, 0, 1, 1, 0, 0, 1, 0, 0, 0, 1].getD i 0

/-- All finite scalar assignments for the fixed eleven output symbols. -/
private theorem fixed_inverse_table :
    ∀ (i : Fin 11) (x : Fin 19) (b : Fin 2),
      (x.val + b.val) / 10 = forcedHigh i.val →
      (x.val + forcedLow i.val) % 10 + (x.val + b.val) % 10 =
        sample266.pairs.getD i.val 0 →
      (x.val + forcedLow i.val) / 10 = forcedLow (i.val + 1) ∧
        b.val = forcedHigh (i.val + 1) := by
  decide

private theorem fixed_inverse_step (i x b : Nat)
    (hi : i < 11) (hx : x ≤ 18) (hb : b ≤ 1)
    (hHigh : (x + b) / 10 = forcedHigh i)
    (hEmit : (x + forcedLow i) % 10 + (x + b) % 10 =
      sample266.pairs.getD i 0) :
    (x + forcedLow i) / 10 = forcedLow (i + 1) ∧
      b = forcedHigh (i + 1) := by
  exact fixed_inverse_table ⟨i, hi⟩ ⟨x, by omega⟩ ⟨b, by omega⟩ hHigh hEmit

private theorem fixed_output_width (W : Nat) (r : Nat → Nat)
    (h : foldPrefix W r = sample266) : W = 22 := by
  have hp := congrArg (fun w : Word => w.pairs.length) h
  change (List.ofFn (fun i : Fin (W / 2) => r i.val)).length = 11 at hp
  simp only [List.length_ofFn] at hp
  have hc := congrArg Word.center h
  change inputCenter W r = none at hc
  have he : W % 2 = 0 := by
    by_cases he : W % 2 = 0
    · exact he
    · have hh : (some (r (W / 2)) : Option Nat) = none := by
        simpa only [inputCenter, if_neg he] using hc
      cases hh
  have hm := Nat.mod_add_div W 2
  omega

private theorem fixed_output_symbol (W : Nat) (r : Nat → Nat)
    (h : foldPrefix W r = sample266) (i : Nat) (hi : i < 11) :
    r i = sample266.pairs.getD i 0 := by
  have hw := fixed_output_width W r h
  have hi' : i < W / 2 := by omega
  have hv := congrArg (fun w : Word => w.pairs.getD i 0) h
  change (List.ofFn (fun j : Fin (W / 2) => r j.val)).getD i 0 =
    sample266.pairs.getD i 0 at hv
  simpa only [List.getD_eq_getElem?_getD, List.getElem?_ofFn,
    dif_pos hi', Option.getD_some] using hv

/-- The literal saved alias is outside the image of every admissible original
step, including every possible overflow and every possible source width. -/
theorem sample266_no_original_predecessor
    (L : Nat) (q : Nat → Nat) (ha : Admissible L q) :
    foldPrefix (nextWidth q L) (nextColumns q L) ≠ sample266 := by
  intro heq
  have hBound : ∀ i, i < L → q i ≤ 18 := ha.2.2.1
  have hSym : ∀ i, i < L → q i = q (L - 1 - i) := ha.2.2.2.1
  have hWidth := fixed_output_width (nextWidth q L) (nextColumns q L) heq
  have hHead := fixed_output_symbol (nextWidth q L) (nextColumns q L)
    heq 0 (by decide)
  change nextColumns q L 0 = 13 at hHead
  have hCarryBound : carry q L ≤ 1 := carry_bounded q L hBound L (by omega)
  have hNoOverflow : carry q L = 0 := by
    by_cases hZero : carry q L = 0
    · exact hZero
    · have hOne : carry q L = 1 := by omega
      have ho := next_column_overflow_outer q L ha.1 hOne
      have hcOne : carry q 1 = q 0 / 10 := by
        simp only [carry, Nat.add_zero]
      rw [hHead, hcOne] at ho
      have hm := Nat.mod_lt (q 0) (by decide : 0 < 10)
      have hd := Nat.mod_add_div (q 0) 10
      omega
  have hL : L = 22 := by
    simpa only [nextWidth, if_pos hNoOverflow] using hWidth
  subst L
  have hCarries : ∀ i, i ≤ 11 →
      carry q i = forcedLow i ∧ carry q (22 - i) = forcedHigh i := by
    intro i
    induction i with
    | zero =>
        intro _
        constructor
        · rfl
        · change carry q 22 = 0
          exact hNoOverflow
    | succ i ih =>
        intro hi
        have hi11 : i < 11 := by omega
        have hi22 : i < 22 := by omega
        obtain ⟨hLow, hHigh⟩ := ih (by omega)
        have hb : carry q (22 - 1 - i) ≤ 1 :=
          carry_bounded q 22 hBound (22 - 1 - i) (by omega)
        have ht := folded_carry_transition q 22 i hi22 hSym
        have he := folded_emission_no_overflow q 22 i hi22 hSym hNoOverflow
        have hy := fixed_output_symbol (nextWidth q 22) (nextColumns q 22)
          heq i hi11
        have hRight : (q i + carry q (22 - 1 - i)) / 10 = forcedHigh i :=
          ht.2.symm.trans hHigh
        have hOutput :
            (q i + forcedLow i) % 10 + (q i + carry q (22 - 1 - i)) % 10 =
              sample266.pairs.getD i 0 := by
          rw [← hLow]
          exact he.symm.trans hy
        have hs := fixed_inverse_step i (q i) (carry q (22 - 1 - i))
          hi11 (hBound i hi22) hb hRight hOutput
        constructor
        · calc
            carry q (i + 1) = (q i + carry q i) / 10 := ht.1
            _ = (q i + forcedLow i) / 10 := by rw [hLow]
            _ = forcedLow (i + 1) := hs.1
        · have hind : 22 - (i + 1) = 22 - 1 - i := by omega
          exact (congrArg (carry q) hind).trans hs.2
  have hm := hCarries 11 (by decide)
  have hZero : carry q 11 = 0 := hm.1
  have hOne : carry q 11 = 1 := hm.2
  omega

/-- No positive exact folded iterate of any admissible source is sample 266.
The existing original numeric representation theorem identifies this same
iterPairs trajectory with each canonical decimal orbit. -/
theorem sample266_ne_positive_iterate
    (q : Nat → Nat) (L k : Nat) (ha : Admissible L q) :
    foldPrefix (iterPairs q L (k + 1)).1 (iterPairs q L (k + 1)).2 ≠ sample266 := by
  change foldPrefix
    (nextWidth (iterPairs q L k).2 (iterPairs q L k).1)
    (nextColumns (iterPairs q L k).2 (iterPairs q L k).1) ≠ sample266
  exact sample266_no_original_predecessor
    (iterPairs q L k).1 (iterPairs q L k).2
    (CarryHistory.iterPairs_admissible q L k ha)

#print axioms sample266_no_original_predecessor
#print axioms sample266_ne_positive_iterate

end Agent107.FoldedTransducer.Sample266NoPredecessor

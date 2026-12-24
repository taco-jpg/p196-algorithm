import P196.Direct196Overflow.ZeroGapBThirdActual
import P196.Direct196Overflow.ZeroGapASecondActual
import P196.Agent124ForwardInvariant.A124W3Tree

/-!
The next actual predecessor of the accepted B prefix [1,8,17].
Every port is a carry of the same admissible source. The canonical wrapper
retains one ordinary196 predecessor and its entire next-column identity.
The local fourth-column alternatives remain feasible; no full-B exclusion
or actual196 occurrence is inferred from the three-column guard.
-/
namespace Direct196Overflow.BFourthActual

set_option autoImplicit false
set_option Elab.async false

open Lychrel196 DecimalDigits FoldedDecimal DecimalWidthGrowth CarryHistory
open SevenColumnProjection

/-- Isolate the bounded scalar column from unrelated carry aliases. -/
private theorem seventeen_column (a b : Nat) (ha : a ≤ 18) (hb : b ≤ 1)
    (he : 17 + 10 * (a / 10) = a + 7 + b) : a = 9 ∧ b = 1 := by
  have hd : a / 10 = 0 ∨ a / 10 = 1 := by omega
  rcases hd with hzero | hone
  · rw [hzero] at he
    omega
  · rw [hone] at he
    omega

/-- An actual image [1,8,17] has an overflowing source [10,7,9].
The complete after-three carry/delay data is retained on that same source. -/
theorem actual_one_eight_seventeen_ports
    (q : Nat → Nat) (L : Nat) (ha : Admissible L q) (hL : 3 ≤ L)
    (h0 : nextColumns q L 0 = 1)
    (h1 : nextColumns q L 1 = 8)
    (h2 : nextColumns q L 2 = 17) :
    DecimalDigits.carry q L = 1 ∧ wordPrefix q 3 = [10,7,9] ∧
    DecimalDigits.carry q 1 = 1 ∧ DecimalDigits.carry q 2 = 0 ∧ DecimalDigits.carry q 3 = 0 ∧
    DecimalDigits.carry q (L - 1) = 0 ∧ DecimalDigits.carry q (L - 2) = 1 ∧
    DecimalDigits.carry q (L - 3) = 1 ∧ extended q L (L - 3) = 0 := by
  have hp := ha.2.1
  have hq0 := ha.2.2.1 0 (by omega)
  have hq1 := ha.2.2.1 1 (by omega)
  have hq2 := ha.2.2.1 2 (by omega)
  have hc0 : DecimalDigits.carry q 0 = 0 := rfl
  have hl1 : DecimalDigits.carry q 1 = q 0 / 10 := by simp only [DecimalDigits.carry,Nat.add_zero]
  have hl2 : DecimalDigits.carry q 2 = (q 1 + DecimalDigits.carry q 1) / 10 := rfl
  have hl3 : DecimalDigits.carry q 3 = (q 2 + DecimalDigits.carry q 2) / 10 := rfl
  have hbL := carry_bounded q L ha.2.2.1 L (Nat.le_refl L)
  have hb1 := carry_bounded q L ha.2.2.1 1 (by omega)
  have hb2 := carry_bounded q L ha.2.2.1 2 (by omega)
  have hb3 := carry_bounded q L ha.2.2.1 3 hL
  have hh1 := carry_bounded q L ha.2.2.1 (L - 1) (by omega)
  have hh2 := carry_bounded q L ha.2.2.1 (L - 2) (by omega)
  have hh3 := carry_bounded q L ha.2.2.1 (L - 3) (by omega)
  have hf0 : DecimalDigits.carry q L = (q 0 + DecimalDigits.carry q (L - 1)) / 10 := by
    simpa only [Nat.sub_zero] using
      (folded_carry_transition q L 0 (by omega) ha.2.2.2.1).2
  have hg : DecimalDigits.carry q L = 1 := by
    by_cases hz : DecimalDigits.carry q L = 0
    · have he := next_column_no_overflow q L 0 (by omega) ha.2.2.2.1 hz
      simp only [h0,Nat.zero_add,Nat.add_zero,Nat.sub_zero,Nat.reduceAdd,
        hc0,hz] at he
      omega
    · omega
  have he0 := next_column_overflow_outer q L (by omega) hg
  rw [h0] at he0
  have he1 := next_column_overflow_interior q L 1 (by decide) (by omega)
    ha.2.2.2.1 hg
  rw [h1] at he1
  change 8 + 10 * (DecimalDigits.carry q 2 + DecimalDigits.carry q (L - 1 + 1)) =
    q 1 + q 0 + DecimalDigits.carry q 1 + DecimalDigits.carry q (L - 1) at he1
  rw [show L - 1 + 1 = L by omega,hg] at he1
  have he2 := next_column_overflow_interior q L 2 (by decide) (by omega)
    ha.2.2.2.1 hg
  rw [h2] at he2
  change 17 + 10 * (DecimalDigits.carry q 3 + DecimalDigits.carry q (L - 2 + 1)) =
    q 2 + q 1 + DecimalDigits.carry q 2 + DecimalDigits.carry q (L - 2) at he2
  rw [show L - 2 + 1 = L - 1 by omega] at he2
  have he2actual := he2
  have hf1 := (folded_carry_transition q L 1 (by omega) ha.2.2.2.1).2
  rw [show L - 1 - 1 = L - 2 by omega] at hf1
  have hf2 := (folded_carry_transition q L 2 (by omega) ha.2.2.2.1).2
  rw [show L - 1 - 2 = L - 3 by omega] at hf2
  have hv0 : q 0 = 10 := by omega
  have hlv1 : DecimalDigits.carry q 1 = 1 := by
    rw [hl1,hv0]
  have hl2n : DecimalDigits.carry q 2 = (q 1 + 1) / 10 := by
    simpa only [hlv1] using hl2
  have hl3n : DecimalDigits.carry q 3 =
      (q 2 + (q 1 + 1) / 10) / 10 := by
    simpa only [hl2n] using hl3
  simp only [hv0,hlv1,hl2n,hl3n] at he1 he2 hb2 hb3
  have hv1 : q 1 = 7 := by omega
  have hlv2 : DecimalDigits.carry q 2 = 0 := by
    rw [hl2n,hv1]
  have hl3raw : DecimalDigits.carry q 3 = q 2 / 10 := by
    simpa only [hlv2,Nat.add_zero] using hl3
  have hhigh1 : 18 = 18 + DecimalDigits.carry q (L - 1) := by
    simpa only [hv1,Nat.reduceAdd,Nat.reduceDiv,Nat.add_zero,Nat.zero_add] using he1
  have hhv1 : DecimalDigits.carry q (L - 1) = 0 := by
    have hh : 18 + DecimalDigits.carry q (L - 1) = 18 + 0 := hhigh1.symm
    exact Nat.add_left_cancel hh
  have hcolumn : 17 + 10 * (q 2 / 10) =
      q 2 + 7 + DecimalDigits.carry q (L - 2) := by
    have he := he2actual
    rw [hl3raw,hhv1,hv1,hlv2] at he
    simpa only [Nat.add_zero] using he
  obtain ⟨hv2,hhv2⟩ := seventeen_column (q 2)
    (DecimalDigits.carry q (L - 2)) hq2 hh2 hcolumn
  have hlv3 : DecimalDigits.carry q 3 = 0 := by
    rw [hl3raw,hv2]
  have hhv3 : DecimalDigits.carry q (L - 3) = 1 := by
    have he := hf2
    rw [hhv2,hv2] at he
    have hc : DecimalDigits.carry q (L - 3) = 0 ∨
        DecimalDigits.carry q (L - 3) = 1 := by omega
    rcases hc with hzero | hone
    · rw [hzero] at he
      omega
    · exact hone
  have hprefix : wordPrefix q 3 = [10,7,9] := by
    change [q 0,q 1,q 2] = [10,7,9]
    rw [hv0,hv1,hv2]
  refine ⟨hg,hprefix,hlv1,hlv2,hlv3,hhv1,hhv2,hhv3,?_⟩
  have hd := folded_delay_update q L 2 (by omega) ha.2.2.2.1
  simpa [show L - 1 - 2 = L - 3 by omega,hv2,hhv3] using hd

/-- Select the canonical predecessor once, then retain its full successor
identity and its forced after-three ports on the same ordinary196 clock. -/
theorem previous_one_eight_seventeen
    (t L : Nat) (d : Nat → Nat)
    (ht : 0 < t) (hL : 4 ≤ L)
    (hcan : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 3 = [1,8,17]) :
    ∃ e : Nat → Nat,
      Canonical (orbit 196 (t - 1)) e (L - 1) ∧
      nextWidth (columnSum e (L - 1)) (L - 1) = L ∧
      DecimalDigits.carry (columnSum e (L - 1)) (L - 1) = 1 ∧
      wordPrefix (columnSum e (L - 1)) 3 = [10,7,9] ∧
      DecimalDigits.carry (columnSum e (L - 1)) 3 = 0 ∧
      DecimalDigits.carry (columnSum e (L - 1)) (L - 1 - 3) = 1 ∧
      extended (columnSum e (L - 1)) (L - 1) (L - 1 - 3) = 0 ∧
      ∀ i, i < L →
        nextColumns (columnSum e (L - 1)) (L - 1) i = columnSum d L i := by
  obtain ⟨e,K,hprev,hW,hcols⟩ :=
    ZeroGapASecondActual.previous_columns t L d ht hcan
  let q := columnSum e K
  change nextWidth q K = L at hW
  have ha : Admissible K q := NormalizationBridge.canonical_admissible _ _ _ hprev
  have hbound := Agent124.PrefixK.nextWidth_le_succ q K
  have hK3 : 3 ≤ K := by omega
  have ht0 : columnSum d L 0 = 1 := by
    simpa using ZeroGapBWhole.prefix_value (columnSum d L) 3 [1,8,17]
      hp 0 (by decide)
  have ht1 : columnSum d L 1 = 8 := by
    simpa using ZeroGapBWhole.prefix_value (columnSum d L) 3 [1,8,17]
      hp 1 (by decide)
  have ht2 : columnSum d L 2 = 17 := by
    simpa using ZeroGapBWhole.prefix_value (columnSum d L) 3 [1,8,17]
      hp 2 (by decide)
  have hn0 : nextColumns q K 0 = 1 := (hcols 0 (by omega)).trans ht0
  have hn1 : nextColumns q K 1 = 8 := (hcols 1 (by omega)).trans ht1
  have hn2 : nextColumns q K 2 = 17 := (hcols 2 (by omega)).trans ht2
  obtain ⟨hg,hprefix,hl1,hl2,hl3,hh1,hh2,hh3,hd⟩ :=
    actual_one_eight_seventeen_ports q K ha hK3 hn0 hn1 hn2
  have hK : K = L - 1 := by
    have he := hW
    unfold nextWidth at he
    rw [hg] at he
    simp only [Nat.one_ne_zero,if_false] at he
    omega
  subst K
  exact ⟨e,hprev,hW,hg,hprefix,hl3,hh3,hd,hcols⟩

/-- The accepted B third source [1,8,17], when mapped without overflow
to a word whose third coefficient is14, has after-three ports(low1,high0).
This uses only the existing actual carry and emission equations. -/
theorem nongrowth_after_three_ports
    (q : Nat → Nat) (L : Nat) (ha : Admissible L q) (hL : 3 ≤ L)
    (hg : DecimalDigits.carry q L = 0)
    (h0 : q 0 = 1) (h1 : q 1 = 8) (h2 : q 2 = 17)
    (hout : nextColumns q L 2 = 14) :
    DecimalDigits.carry q 3 = 1 ∧ DecimalDigits.carry q (L - 3) = 0 := by
  have hl1 : DecimalDigits.carry q 1 = 0 := by
    change (q 0 + 0) / 10 = 0
    rw [h0]
  have hl2 : DecimalDigits.carry q 2 = 0 := by
    change (q 1 + DecimalDigits.carry q 1) / 10 = 0
    rw [h1,hl1]
  have hl3 : DecimalDigits.carry q 3 = 1 := by
    change (q 2 + DecimalDigits.carry q 2) / 10 = 1
    rw [h2,hl2]
  have hb := carry_bounded q L ha.2.2.1 (L - 3) (by omega)
  have he := folded_emission_no_overflow q L 2 (by omega) ha.2.2.2.1 hg
  rw [hout,h2,hl2,show L - 1 - 2 = L - 3 by omega] at he
  have hh3 : DecimalDigits.carry q (L - 3) = 0 := by omega
  exact ⟨hl3,hh3⟩

/-- Necessary scalar alternatives for these two local stages when the
original state11-middle grammar next emits4 or9. This is a local condition;
no full-word realization or exclusion follows. -/
theorem fourth_column_choices
    (a x y b c : Nat) (ha : a ≤ 18) (hb : b ≤ 1) (hc : c ≤ 1)
    (hhigh : (a + b) / 10 = 1)
    (hemitted : x = a % 10)
    (hnextHigh : (x + c) / 10 = 0)
    (hnextEmit : y = (x + 1) % 10 + (x + c) % 10)
    (htarget : y = 4 ∨ y = 9) :
    (a = 11 ∧ x = 1 ∧ y = 4 ∧ c = 1) ∨
    (a = 14 ∧ x = 4 ∧ y = 9 ∧ c = 0) ∨
    (a = 9 ∧ x = 9 ∧ y = 9 ∧ b = 1 ∧ c = 0) := by
  rcases htarget with hfour | hnine
  · left
    omega
  · have hx : x = 4 ∨ x = 9 := by omega
    rcases hx with hx4 | hx9
    · right
      left
      omega
    · right
      right
      omega

/-- One lookup in the existing FwdW3 tree. It supplies no orbit occurrence. -/
theorem source_prefix_lookup :
    Agent124.CodeCert.lookupC Agent124.FwdW3.fset
      (SevenColumn.Certificate.wordCode [10,7,9]) = some 0 := by
  decide +kernel

#print axioms actual_one_eight_seventeen_ports
#print axioms previous_one_eight_seventeen
#print axioms nongrowth_after_three_ports
#print axioms fourth_column_choices
#print axioms source_prefix_lookup

end Direct196Overflow.BFourthActual

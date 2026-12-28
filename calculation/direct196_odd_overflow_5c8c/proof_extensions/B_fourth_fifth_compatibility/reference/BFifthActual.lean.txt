import P196.Direct196Overflow.BFourthActual
import P196.Direct196Overflow.ForwardPrefix

/-!
Earlier actual history of the B fourth source[10,7,9].
The late three-column guard removes only the two nongrowth predecessors.
All remaining ports and full successor identities belong to the same
canonical ordinary196 predecessor. No full-word product search is used.
-/
namespace Direct196Overflow.BFifthActual

set_option autoImplicit false
set_option Elab.async false

open Lychrel196 DecimalDigits FoldedDecimal DecimalWidthGrowth CarryHistory
open SevenColumnProjection

/-- Separate the second overflow column from unrelated nested carry aliases. -/
private theorem overflow_second_column (a b : Nat)
    (ha : a ≤ 18) (hb : b ≤ 1)
    (hh : (a + b) / 10 = 1)
    (he : 7 + 10 * (a / 10 + 1) = a + 10) : a = 17 := by
  have hd : a / 10 = 0 ∨ a / 10 = 1 := by omega
  rcases hd with hzero | hone
  · rw [hzero] at he
    omega
  · rw [hone] at he
    omega

/-- The next scalar column keeps its actual inward carry equation. -/
private theorem overflow_third_column (a b c : Nat)
    (ha : a ≤ 18) (hb : b ≤ 1) (hc : c ≤ 1)
    (hh : b = (a + c) / 10)
    (he : 9 + 10 * ((a + 1) / 10 + 1) = a + 18 + b) :
    a = 1 ∨ a = 10 := by
  have hd : (a + 1) / 10 = 0 ∨ (a + 1) / 10 = 1 := by omega
  have hbit : b = 0 ∨ b = 1 := by omega
  rcases hbit with rfl | rfl
  · rcases hd with hzero | hone
    · left
      rw [hzero] at he
      omega
    · rw [hone] at he
      omega
  · rcases hd with hzero | hone
    · rw [hzero] at he
      omega
    · right
      rw [hone] at he
      omega

/-- Exact three-column alternatives, before applying any forward guard. -/
theorem actual_predecessor_choices
    (q : Nat → Nat) (L : Nat) (ha : Admissible L q) (hL : 3 ≤ L)
    (h0 : nextColumns q L 0 = 10)
    (h1 : nextColumns q L 1 = 7)
    (h2 : nextColumns q L 2 = 9) :
    (DecimalDigits.carry q L = 0 ∧ wordPrefix q 3 = [5,3,9]) ∨
    (DecimalDigits.carry q L = 0 ∧ wordPrefix q 3 = [5,3,14]) ∨
    (DecimalDigits.carry q L = 1 ∧ wordPrefix q 3 = [9,17,1]) ∨
    (DecimalDigits.carry q L = 1 ∧ wordPrefix q 3 = [9,17,10]) := by
  have hp := ha.2.1
  have hq0 := ha.2.2.1 0 (by omega)
  have hq1 := ha.2.2.1 1 (by omega)
  have hq2 := ha.2.2.1 2 (by omega)
  have hc0 : DecimalDigits.carry q 0 = 0 := rfl
  have hl1 : DecimalDigits.carry q 1 = q 0 / 10 := by
    simp only [DecimalDigits.carry,Nat.add_zero]
  have hl2 : DecimalDigits.carry q 2 = (q 1 + DecimalDigits.carry q 1) / 10 := rfl
  have hl3 : DecimalDigits.carry q 3 = (q 2 + DecimalDigits.carry q 2) / 10 := rfl
  have hbL := carry_bounded q L ha.2.2.1 L (Nat.le_refl L)
  have hb1 := carry_bounded q L ha.2.2.1 1 (by omega)
  have hb2 := carry_bounded q L ha.2.2.1 2 (by omega)
  have hb3 := carry_bounded q L ha.2.2.1 3 hL
  have hh1 := carry_bounded q L ha.2.2.1 (L - 1) (by omega)
  have hh2 := carry_bounded q L ha.2.2.1 (L - 2) (by omega)
  have hh3 := carry_bounded q L ha.2.2.1 (L - 3) (by omega)
  have hf0 : DecimalDigits.carry q L =
      (q 0 + DecimalDigits.carry q (L - 1)) / 10 := by
    simpa only [Nat.sub_zero] using
      (folded_carry_transition q L 0 (by omega) ha.2.2.2.1).2
  have hf1 := (folded_carry_transition q L 1 (by omega) ha.2.2.2.1).2
  rw [show L - 1 - 1 = L - 2 by omega] at hf1
  have hf2 := (folded_carry_transition q L 2 (by omega) ha.2.2.2.1).2
  rw [show L - 1 - 2 = L - 3 by omega] at hf2
  by_cases hg : DecimalDigits.carry q L = 0
  · have he0 := next_column_no_overflow q L 0 (by omega) ha.2.2.2.1 hg
    simp only [h0,Nat.zero_add,Nat.add_zero,Nat.sub_zero,Nat.reduceAdd,
      hc0,hg] at he0
    have he1 := next_column_no_overflow q L 1 (by omega) ha.2.2.2.1 hg
    rw [h1,show L - 1 - 1 = L - 2 by omega] at he1
    change 7 + 10 * (DecimalDigits.carry q 2 + DecimalDigits.carry q (L - 1)) =
      2 * q 1 + DecimalDigits.carry q 1 + DecimalDigits.carry q (L - 2) at he1
    have he2 := next_column_no_overflow q L 2 (by omega) ha.2.2.2.1 hg
    rw [h2,show L - 1 - 2 = L - 3 by omega] at he2
    change 9 + 10 * (DecimalDigits.carry q 3 + DecimalDigits.carry q (L - 2)) =
      2 * q 2 + DecimalDigits.carry q 2 + DecimalDigits.carry q (L - 3) at he2
    have hv0 : q 0 = 5 := by omega
    have hlv1 : DecimalDigits.carry q 1 = 0 := by
      rw [hl1,hv0]
    have hl2n : DecimalDigits.carry q 2 = q 1 / 10 := by
      simpa only [hlv1,Nat.add_zero] using hl2
    have hl3n : DecimalDigits.carry q 3 = (q 2 + q 1 / 10) / 10 := by
      simpa only [hl2n] using hl3
    simp only [hv0,hlv1,hl2n,hl3n,Nat.reduceAdd,Nat.reduceDiv,
      Nat.add_zero,Nat.zero_add] at he0 he1 he2 hb2 hb3 hf0
    have hv1 : q 1 = 3 := by omega
    simp only [hv1,Nat.reduceAdd,Nat.reduceDiv,Nat.add_zero,Nat.zero_add] at he1 he2 hb3 hf1
    have hv2 : q 2 = 9 ∨ q 2 = 14 := by omega
    rcases hv2 with hv9 | hv14
    · left
      refine ⟨hg,?_⟩
      change [q 0,q 1,q 2] = [5,3,9]
      rw [hv0,hv1,hv9]
    · right
      left
      refine ⟨hg,?_⟩
      change [q 0,q 1,q 2] = [5,3,14]
      rw [hv0,hv1,hv14]
  · have hg1 : DecimalDigits.carry q L = 1 := by omega
    have he0 := next_column_overflow_outer q L (by omega) hg1
    rw [h0] at he0
    have he1 := next_column_overflow_interior q L 1 (by decide) (by omega)
      ha.2.2.2.1 hg1
    rw [h1] at he1
    change 7 + 10 * (DecimalDigits.carry q 2 +
      DecimalDigits.carry q (L - 1 + 1)) =
      q 1 + q 0 + DecimalDigits.carry q 1 +
      DecimalDigits.carry q (L - 1) at he1
    rw [show L - 1 + 1 = L by omega,hg1] at he1
    have he2 := next_column_overflow_interior q L 2 (by decide) (by omega)
      ha.2.2.2.1 hg1
    rw [h2] at he2
    change 9 + 10 * (DecimalDigits.carry q 3 +
      DecimalDigits.carry q (L - 2 + 1)) =
      q 2 + q 1 + DecimalDigits.carry q 2 +
      DecimalDigits.carry q (L - 2) at he2
    rw [show L - 2 + 1 = L - 1 by omega] at he2
    have hv0 : q 0 = 9 := by omega
    have hlv1 : DecimalDigits.carry q 1 = 0 := by
      rw [hl1,hv0]
    have hl2n : DecimalDigits.carry q 2 = q 1 / 10 := by
      simpa only [hlv1,Nat.add_zero] using hl2
    have hhv1 : DecimalDigits.carry q (L - 1) = 1 := by
      have he := hf0
      rw [hg1,hv0] at he
      omega
    have hcolumn1 : 7 + 10 * (q 1 / 10 + 1) = q 1 + 10 := by
      have he := he1
      rw [hl2n,hv0,hlv1,hhv1] at he
      simpa only [Nat.add_zero,Nat.add_assoc,Nat.reduceAdd] using he
    have hhigh1 : (q 1 + DecimalDigits.carry q (L - 2)) / 10 = 1 := by
      have he := hf1
      rw [hhv1] at he
      exact he.symm
    have hv1 : q 1 = 17 := overflow_second_column (q 1)
      (DecimalDigits.carry q (L - 2)) hq1 hh2 hhigh1 hcolumn1
    have hlv2 : DecimalDigits.carry q 2 = 1 := by
      rw [hl2n,hv1]
    have hl3actual : DecimalDigits.carry q 3 = (q 2 + 1) / 10 := by
      simpa only [hlv2] using hl3
    have hcolumn2 : 9 + 10 * ((q 2 + 1) / 10 + 1) =
        q 2 + 18 + DecimalDigits.carry q (L - 2) := by
      have he := he2
      rw [hl3actual,hhv1,hv1,hlv2] at he
      simpa only [Nat.add_assoc,Nat.reduceAdd] using he
    have hv2 : q 2 = 1 ∨ q 2 = 10 :=
      overflow_third_column (q 2) (DecimalDigits.carry q (L - 2))
        (DecimalDigits.carry q (L - 3)) hq2 hh2 hh3 hf2 hcolumn2
    rcases hv2 with hvone | hvten
    · right
      right
      left
      refine ⟨hg1,?_⟩
      change [q 0,q 1,q 2] = [9,17,1]
      rw [hv0,hv1,hvone]
    · right
      right
      right
      refine ⟨hg1,?_⟩
      change [q 0,q 1,q 2] = [9,17,10]
      rw [hv0,hv1,hvten]

/-- The two overflowing prefixes retain the actual same-row inward bit. -/
theorem overflowing_prefix_ports
    (q : Nat → Nat) (L : Nat) (ha : Admissible L q) (hL : 3 ≤ L)
    (hp : wordPrefix q 3 = [9,17,1] ∨ wordPrefix q 3 = [9,17,10]) :
    DecimalDigits.carry q L = 1 ∧
    DecimalDigits.carry q 1 = 0 ∧ DecimalDigits.carry q 2 = 1 ∧
    ((q 2 = 1 ∧ DecimalDigits.carry q 3 = 0 ∧
        DecimalDigits.carry q (L - 2) = 0 ∧
        extended q L (L - 3) = 1 + DecimalDigits.carry q (L - 3)) ∨
      (q 2 = 10 ∧ DecimalDigits.carry q 3 = 1 ∧
        DecimalDigits.carry q (L - 2) = 1 ∧
        extended q L (L - 3) = DecimalDigits.carry q (L - 3))) := by
  have hvals : q 0 = 9 ∧ q 1 = 17 ∧ (q 2 = 1 ∨ q 2 = 10) := by
    rcases hp with hp | hp
    · change [q 0,q 1,q 2] = [9,17,1] at hp
      have hhead := List.cons.inj hp
      have hnext := List.cons.inj hhead.2
      have hlast := List.cons.inj hnext.2
      exact ⟨hhead.1,hnext.1,Or.inl hlast.1⟩
    · change [q 0,q 1,q 2] = [9,17,10] at hp
      have hhead := List.cons.inj hp
      have hnext := List.cons.inj hhead.2
      have hlast := List.cons.inj hnext.2
      exact ⟨hhead.1,hnext.1,Or.inr hlast.1⟩
  obtain ⟨hv0,hv1,hv2⟩ := hvals
  have hl1 : DecimalDigits.carry q 1 = 0 := by
    change (q 0 + 0) / 10 = 0
    rw [hv0]
  have hl2 : DecimalDigits.carry q 2 = 1 := by
    change (q 1 + DecimalDigits.carry q 1) / 10 = 1
    rw [hv1,hl1]
  have hl3 : DecimalDigits.carry q 3 = (q 2 + 1) / 10 := by
    change (q 2 + DecimalDigits.carry q 2) / 10 = (q 2 + 1) / 10
    rw [hl2]
  have hb2 := carry_bounded q L ha.2.2.1 (L - 2) (by omega)
  have hb3 := carry_bounded q L ha.2.2.1 (L - 3) (by omega)
  have hf1 := (folded_carry_transition q L 1 (by omega) ha.2.2.2.1).2
  rw [show L - 1 - 1 = L - 2 by omega,hv1] at hf1
  have hh1 : DecimalDigits.carry q (L - 1) = 1 := by omega
  have hf0 := (folded_carry_transition q L 0 (by omega) ha.2.2.2.1).2
  simp only [Nat.sub_zero,hv0,hh1] at hf0
  have hg : DecimalDigits.carry q L = 1 := by omega
  have hf2 := (folded_carry_transition q L 2 (by omega) ha.2.2.2.1).2
  rw [show L - 1 - 2 = L - 3 by omega] at hf2
  have hd : extended q L (L - 3) =
      (q 2 + DecimalDigits.carry q (L - 3)) % 10 := by
    simpa only [Nat.reduceAdd,show L - 1 - 2 = L - 3 by omega] using
      folded_delay_update q L 2 (by omega) ha.2.2.2.1
  refine ⟨hg,hl1,hl2,?_⟩
  rcases hv2 with hvone | hvten
  · left
    refine ⟨hvone,?_,?_,?_⟩ <;> omega
  · right
    refine ⟨hvten,?_,?_,?_⟩ <;> omega

/-- Both admissible prefixes bound the next fourth coefficient by11. -/
theorem next_fourth_le_eleven
    (q : Nat → Nat) (L : Nat) (ha : Admissible L q) (hL : 4 ≤ L)
    (hp : wordPrefix q 3 = [9,17,1] ∨ wordPrefix q 3 = [9,17,10]) :
    nextColumns q L 3 ≤ 11 := by
  obtain ⟨hg,hl1,hl2,hr⟩ := overflowing_prefix_ports q L ha (by omega) hp
  have hb := carry_bounded q L ha.2.2.1 (L - 3) (by omega)
  have he := folded_emission_overflow q L 3 (by omega) hg
  have hm : (q 3 + DecimalDigits.carry q 3) % 10 < 10 :=
    Nat.mod_lt _ (by decide)
  rcases hr with hr | hr <;> omega

/-- Fixed lookups in the already accepted4194-key tree, not a new closure. -/
theorem prefix_guard_lookups :
    Agent124.CodeCert.lookupC Agent124.FwdW3.fset
      (SevenColumn.Certificate.wordCode [5,3,9]) = none ∧
    Agent124.CodeCert.lookupC Agent124.FwdW3.fset
      (SevenColumn.Certificate.wordCode [5,3,14]) = none ∧
    Agent124.CodeCert.lookupC Agent124.FwdW3.fset
      (SevenColumn.Certificate.wordCode [9,17,1]) = some 0 ∧
    Agent124.CodeCert.lookupC Agent124.FwdW3.fset
      (SevenColumn.Certificate.wordCode [9,17,10]) = some 0 := by
  decide +kernel

/-- The old guard is used only at the SAME actual predecessor time≥100.
It removes both nongrowth alternatives and retains the exact shorter
canonical source, actual overflow, and every successor coefficient. -/
theorem late_previous_ten_seven_nine
    (t L : Nat) (d : Nat → Nat) (ht : 101 ≤ t) (hL : 5 ≤ L)
    (hcan : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 3 = [10,7,9]) :
    ∃ e : Nat → Nat,
      Canonical (orbit 196 (t - 1)) e (L - 1) ∧
      nextWidth (columnSum e (L - 1)) (L - 1) = L ∧
      DecimalDigits.carry (columnSum e (L - 1)) (L - 1) = 1 ∧
      (wordPrefix (columnSum e (L - 1)) 3 = [9,17,1] ∨
        wordPrefix (columnSum e (L - 1)) 3 = [9,17,10]) ∧
      columnSum d L 3 ≤ 11 ∧
      ∀ i, i < L →
        nextColumns (columnSum e (L - 1)) (L - 1) i = columnSum d L i := by
  obtain ⟨e,K,hprev,hW,hcols⟩ :=
    ZeroGapASecondActual.previous_columns t L d (by omega) hcan
  let q := columnSum e K
  change nextWidth q K = L at hW
  have ha : Admissible K q := NormalizationBridge.canonical_admissible _ _ _ hprev
  have hbound := Agent124.PrefixK.nextWidth_le_succ q K
  have hK4 : 4 ≤ K := by omega
  have ht0 : columnSum d L 0 = 10 := by
    simpa using ZeroGapBWhole.prefix_value (columnSum d L) 3 [10,7,9]
      hp 0 (by decide)
  have ht1 : columnSum d L 1 = 7 := by
    simpa using ZeroGapBWhole.prefix_value (columnSum d L) 3 [10,7,9]
      hp 1 (by decide)
  have ht2 : columnSum d L 2 = 9 := by
    simpa using ZeroGapBWhole.prefix_value (columnSum d L) 3 [10,7,9]
      hp 2 (by decide)
  have hn0 : nextColumns q K 0 = 10 := (hcols 0 (by omega)).trans ht0
  have hn1 : nextColumns q K 1 = 7 := (hcols 1 (by omega)).trans ht1
  have hn2 : nextColumns q K 2 = 9 := (hcols 2 (by omega)).trans ht2
  have hguard : Agent124.Forward.Mem Agent124.FwdW3.fset (wordPrefix q 3) :=
    (ForwardPrefix.late_prefix_mem (t - 1) K e hprev (by omega)).2
  have hgood : DecimalDigits.carry q K = 1 ∧
      (wordPrefix q 3 = [9,17,1] ∨ wordPrefix q 3 = [9,17,10]) := by
    rcases actual_predecessor_choices q K ha (by omega) hn0 hn1 hn2 with
      hbad | hbad | hgood | hgood
    · have hh := hguard
      unfold Agent124.Forward.Mem at hh
      rw [hbad.2,prefix_guard_lookups.1] at hh
      exact False.elim (Bool.false_ne_true hh)
    · have hh := hguard
      unfold Agent124.Forward.Mem at hh
      rw [hbad.2,prefix_guard_lookups.2.1] at hh
      exact False.elim (Bool.false_ne_true hh)
    · exact ⟨hgood.1,Or.inl hgood.2⟩
    · exact ⟨hgood.1,Or.inr hgood.2⟩
  obtain ⟨hg,hprefix⟩ := hgood
  have hfour := next_fourth_le_eleven q K ha hK4 hprefix
  have hout : columnSum d L 3 ≤ 11 := by
    rw [← hcols 3 (by omega)]
    exact hfour
  have hK : K = L - 1 := by
    have he := hW
    unfold nextWidth at he
    rw [hg] at he
    simp only [Nat.one_ne_zero,if_false] at he
    omega
  subst K
  exact ⟨e,hprev,hW,hg,hprefix,hout,hcols⟩

/-- A direct same-row consequence for the late actual source[10,7,9]. -/
theorem late_ten_seven_nine_fourth_bound
    (t L : Nat) (d : Nat → Nat) (ht : 101 ≤ t) (hL : 5 ≤ L)
    (hcan : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 3 = [10,7,9]) :
    columnSum d L 3 ≤ 11 := by
  obtain ⟨e,he,hW,hg,hprefix,hout,hcols⟩ :=
    late_previous_ten_seven_nine t L d ht hL hcan hp
  exact hout

#print axioms actual_predecessor_choices
#print axioms overflowing_prefix_ports
#print axioms next_fourth_le_eleven
#print axioms prefix_guard_lookups
#print axioms late_previous_ten_seven_nine
#print axioms late_ten_seven_nine_fourth_bound

end Direct196Overflow.BFifthActual

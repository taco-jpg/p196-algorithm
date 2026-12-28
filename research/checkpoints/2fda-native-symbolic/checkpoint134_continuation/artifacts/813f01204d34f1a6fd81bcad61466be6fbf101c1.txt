import P196.Direct196Overflow.ZeroGapASecondActual

/-! Actual prefix [3,11] has an overflowing genuine predecessor.
The nongrowing [1,15] alternative cannot itself be an ordinary image.
Three local port/emission helpers are exact attributed copies from
Actual196AZeroEarlierInverse; only accepted modules are imported. -/

namespace Actual196ThreeElevenPredecessor

open Lychrel196 DecimalDigits FoldedDecimal DecimalWidthGrowth
open OverflowCarryNormalization NormalizationBridge CarryHistory
open SevenColumnProjection Direct196Overflow

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 4000000
set_option maxRecDepth 20000

def TargetPrefix (q : Nat → Nat) : Prop :=
  q 0 = 3 ∧ q 1 = 11

def NoGrowthPorts (q : Nat → Nat) (L : Nat) : Prop :=
  q 0 = 1 ∧ q 1 = 15 ∧ DecimalDigits.carry q 1 = 0 ∧
    DecimalDigits.carry q 2 = 1 ∧
    DecimalDigits.carry q (L - 1) = 1 ∧
    DecimalDigits.carry q (L - 2) = 1

def GrowthPorts (q : Nat → Nat) (L : Nat) : Prop :=
  q 0 = 12 ∧ DecimalDigits.carry q 1 = 1 ∧
    ((q 1 = 8 ∧ DecimalDigits.carry q 2 = 0 ∧
        DecimalDigits.carry q (L - 1) = 0) ∨
      (q 1 = 17 ∧ DecimalDigits.carry q 2 = 1 ∧
        DecimalDigits.carry q (L - 1) = 1))

private theorem actual_ports (q : Nat → Nat) (L : Nat)
    (ha : Admissible L q) (hL : 3 ≤ L) :
    DecimalDigits.carry q 1 = q 0 / 10 ∧
      DecimalDigits.carry q 2 = (q 1 + DecimalDigits.carry q 1) / 10 ∧
      DecimalDigits.carry q 3 = (q 2 + DecimalDigits.carry q 2) / 10 ∧
      DecimalDigits.carry q L =
        (q 0 + DecimalDigits.carry q (L - 1)) / 10 ∧
      DecimalDigits.carry q (L - 1) =
        (q 1 + DecimalDigits.carry q (L - 2)) / 10 ∧
      DecimalDigits.carry q (L - 2) =
        (q 2 + DecimalDigits.carry q (L - 3)) / 10 := by
  have hp0 := (folded_carry_transition q L 0 ha.1 ha.2.2.2.1).2
  have hp1 := (folded_carry_transition q L 1 (by omega) ha.2.2.2.1).2
  have hp2 := (folded_carry_transition q L 2 (by omega) ha.2.2.2.1).2
  simp only [Nat.sub_zero] at hp0
  rw [show L - 1 - 1 = L - 2 by omega] at hp1
  rw [show L - 1 - 2 = L - 3 by omega] at hp2
  refine ⟨?_,rfl,rfl,hp0,hp1,hp2⟩
  change (q 0 + 0) / 10 = q 0 / 10
  rw [Nat.add_zero]

private theorem zero_emissions (q : Nat → Nat) (L : Nat)
    (ha : Admissible L q) (hL : 3 ≤ L)
    (hg : DecimalDigits.carry q L = 0) :
    nextColumns q L 0 + 10 * DecimalDigits.carry q 1 =
        2 * q 0 + DecimalDigits.carry q (L - 1) ∧
      nextColumns q L 1 + 10 *
          (DecimalDigits.carry q 2 + DecimalDigits.carry q (L - 1)) =
        2 * q 1 + DecimalDigits.carry q 1 + DecimalDigits.carry q (L - 2) ∧
      nextColumns q L 2 + 10 *
          (DecimalDigits.carry q 3 + DecimalDigits.carry q (L - 2)) =
        2 * q 2 + DecimalDigits.carry q 2 + DecimalDigits.carry q (L - 3) := by
  have h0 := next_column_no_overflow q L 0 ha.1 ha.2.2.2.1 hg
  have h1 := next_column_no_overflow q L 1 (by omega) ha.2.2.2.1 hg
  have h2 := next_column_no_overflow q L 2 (by omega) ha.2.2.2.1 hg
  have hc0 : DecimalDigits.carry q 0 = 0 := rfl
  simp only [Nat.zero_add,Nat.sub_zero,hg,hc0,Nat.add_zero] at h0
  simp only [Nat.reduceAdd,show L - 1 - 1 = L - 2 by omega] at h1
  simp only [Nat.reduceAdd,show L - 1 - 2 = L - 3 by omega] at h2
  exact ⟨h0,h1,h2⟩

private theorem one_emissions (q : Nat → Nat) (L : Nat)
    (ha : Admissible L q) (hL : 3 ≤ L)
    (hg : DecimalDigits.carry q L = 1) :
    nextColumns q L 0 + 10 * DecimalDigits.carry q 1 = q 0 + 1 ∧
      nextColumns q L 1 + 10 * (DecimalDigits.carry q 2 + 1) =
        q 1 + q 0 + DecimalDigits.carry q 1 + DecimalDigits.carry q (L - 1) ∧
      nextColumns q L 2 + 10 *
          (DecimalDigits.carry q 3 + DecimalDigits.carry q (L - 1)) =
        q 2 + q 1 + DecimalDigits.carry q 2 + DecimalDigits.carry q (L - 2) := by
  have h0 := next_column_overflow_outer q L ha.1 hg
  have h1 := next_column_overflow_interior q L 1 (by decide) (by omega)
    ha.2.2.2.1 hg
  have h2 := next_column_overflow_interior q L 2 (by decide) (by omega)
    ha.2.2.2.1 hg
  simp only [Nat.reduceAdd,Nat.reduceSub,
    show L - 1 + 1 = L by omega,hg] at h1
  simp only [Nat.reduceAdd,Nat.reduceSub,
    show L - 2 + 1 = L - 1 by omega] at h2
  exact ⟨h0,h1,h2⟩

private theorem one_zero_impossible (a c r : Nat)
    (ha : 0 < a) (hc : c = a / 10)
    (hg : (a + r) / 10 = 0) (he : 1 + 10 * c = 2 * a + r) :
    False := by
  have hsmall : a < 10 := by omega
  have hc0 : c = 0 := by rw [hc]; exact Nat.div_eq_of_lt hsmall
  omega

private theorem one_growth_outer (a c : Nat)
    (hpos : 0 < a) (ha : a ≤ 18) (he : 1 + 10 * c = a + 1) :
    a = 10 ∧ c = 1 := by
  omega

private theorem one_second_bound (a c r v : Nat)
    (hr : r ≤ 1) (hc : c = (a + 1) / 10)
    (he : v + 10 * (c + 1) = a + 10 + 1 + r) :
    v ≤ 10 := by
  have hid := Nat.mod_add_div (a + 1) 10
  have hmod := Nat.mod_lt (a + 1) (by decide : 0 < 10)
  rw [← hc] at hid
  omega

private theorem outer_three_zero (a c r : Nat)
    (hr : r ≤ 1) (hc : c = a / 10) (_hg : (a + r) / 10 = 0)
    (he : 3 + 10 * c = 2 * a + r) :
    a = 1 ∧ c = 0 ∧ r = 1 := by
  have hsmall : a < 10 := by omega
  have hc0 : c = 0 := by rw [hc]; exact Nat.div_eq_of_lt hsmall
  exact ⟨by omega,hc0,by omega⟩

private theorem outer_three_one (a c r : Nat)
    (hr : r ≤ 1) (hc : c = a / 10) (hg : (a + r) / 10 = 1)
    (he : 3 + 10 * c = a + 1) :
    a = 12 ∧ c = 1 := by
  have hcases : c = 0 ∨ c = 1 := by rw [hc]; omega
  rcases hcases with h0 | h1
  · exfalso
    omega
  · exact ⟨by omega,h1⟩

private theorem middle_eleven_zero (a c r : Nat)
    (hr : r ≤ 1) (hc : c = a / 10) (hback : 1 = (a + r) / 10)
    (he : 11 + 10 * (c + 1) = 2 * a + r) :
    a = 15 ∧ c = 1 ∧ r = 1 := by
  have hcases : c = 0 ∨ c = 1 := by omega
  rcases hcases with h0 | h1
  · exfalso
    omega
  · exact ⟨by omega,h1,by omega⟩

private theorem middle_eleven_one (a c r s : Nat)
    (hr : r ≤ 1) (hs : s ≤ 1)
    (hc : c = (a + 1) / 10) (hback : r = (a + s) / 10)
    (he : 11 + 10 * (c + 1) = a + 12 + 1 + r) :
    (a = 8 ∧ c = 0 ∧ r = 0) ∨ (a = 17 ∧ c = 1 ∧ r = 1) := by
  have hcases : c = 0 ∨ c = 1 := by rw [hc]; omega
  rcases hcases with h0 | h1
  · exact Or.inl ⟨by omega,h0,by omega⟩
  · exact Or.inr ⟨by omega,h1,by omega⟩

/-- A complete ordinary image with outer coefficient1 has second coefficient
at most10. This statement is independent of actual196 and of W3. -/
theorem one_source_second_le_ten (q : Nat → Nat) (L : Nat)
    (ha : Admissible L q) (hL : 2 ≤ L)
    (hp : nextColumns q L 0 = 1) :
    nextColumns q L 1 ≤ 10 := by
  have hqpos := ha.2.1
  have hq0 := ha.2.2.1 0 ha.1
  have hglobal := DecimalDigits.carry_bounded q L ha.2.2.1 L (Nat.le_refl L)
  have hrb1 := DecimalDigits.carry_bounded q L ha.2.2.1 (L - 1) (by omega)
  have hc0 : DecimalDigits.carry q 0 = 0 := rfl
  have hc1 : DecimalDigits.carry q 1 = q 0 / 10 := by
    change (q 0 + 0) / 10 = q 0 / 10
    rw [Nat.add_zero]
  have hr0 := (folded_carry_transition q L 0 ha.1 ha.2.2.2.1).2
  simp only [Nat.sub_zero] at hr0
  by_cases hg : DecimalDigits.carry q L = 0
  · have he := next_column_no_overflow q L 0 ha.1 ha.2.2.2.1 hg
    simp only [Nat.zero_add,Nat.sub_zero,hg,hc0,Nat.add_zero,hp] at he
    exact False.elim (one_zero_impossible (q 0) (DecimalDigits.carry q 1)
      (DecimalDigits.carry q (L - 1)) hqpos hc1 (hr0.symm.trans hg) he)
  · have hone : DecimalDigits.carry q L = 1 := by omega
    have he0 := next_column_overflow_outer q L ha.1 hone
    rw [hp] at he0
    obtain ⟨h010,hc11⟩ :=
      one_growth_outer (q 0) (DecimalDigits.carry q 1) hqpos hq0 he0
    have he1 := next_column_overflow_interior q L 1 (by decide) (by omega)
      ha.2.2.2.1 hone
    simp only [Nat.reduceAdd,Nat.reduceSub,
      show L - 1 + 1 = L by omega,hone] at he1
    rw [h010,hc11] at he1
    have hc2 : DecimalDigits.carry q 2 = (q 1 + 1) / 10 := by
      change (q 1 + DecimalDigits.carry q 1) / 10 = (q 1 + 1) / 10
      rw [hc11]
    exact one_second_bound (q 1) (DecimalDigits.carry q 2)
      (DecimalDigits.carry q (L - 1)) (nextColumns q L 1) hrb1 hc2 he1

/-- The same physical row supplies every port in either local inverse case. -/
theorem three_eleven_source_alternatives (q : Nat → Nat) (L : Nat)
    (ha : Admissible L q) (hL : 3 ≤ L)
    (hp : TargetPrefix (nextColumns q L)) :
    (DecimalDigits.carry q L = 0 ∧ NoGrowthPorts q L) ∨
      (DecimalDigits.carry q L = 1 ∧ GrowthPorts q L) := by
  change nextColumns q L 0 = 3 ∧ nextColumns q L 1 = 11 at hp
  obtain ⟨hl1,hl2,_hl3,hr0,hr1,_hr2⟩ := actual_ports q L ha hL
  have hglobal := DecimalDigits.carry_bounded q L ha.2.2.1 L (Nat.le_refl L)
  have hrb1 := DecimalDigits.carry_bounded q L ha.2.2.1 (L - 1) (by omega)
  have hrb2 := DecimalDigits.carry_bounded q L ha.2.2.1 (L - 2) (by omega)
  by_cases hg : DecimalDigits.carry q L = 0
  · obtain ⟨he0,he1,_he2⟩ := zero_emissions q L ha hL hg
    rw [hp.1] at he0
    obtain ⟨h01,hc10,hr11⟩ :=
      outer_three_zero (q 0) (DecimalDigits.carry q 1)
        (DecimalDigits.carry q (L - 1)) hrb1 hl1 (hr0.symm.trans hg) he0
    rw [hc10,Nat.add_zero] at hl2
    rw [hr11] at hr1
    rw [hp.2,hr11,hc10,Nat.add_zero] at he1
    obtain ⟨h115,hc21,hr21⟩ :=
      middle_eleven_zero (q 1) (DecimalDigits.carry q 2)
        (DecimalDigits.carry q (L - 2)) hrb2 hl2 hr1 he1
    exact Or.inl ⟨hg,h01,h115,hc10,hc21,hr11,hr21⟩
  · have hone : DecimalDigits.carry q L = 1 := by omega
    obtain ⟨he0,he1,_he2⟩ := one_emissions q L ha hL hone
    rw [hp.1] at he0
    obtain ⟨h012,hc11⟩ :=
      outer_three_one (q 0) (DecimalDigits.carry q 1)
        (DecimalDigits.carry q (L - 1)) hrb1 hl1 (hr0.symm.trans hone) he0
    rw [hc11] at hl2
    rw [hp.2,h012,hc11] at he1
    have hcases :=
      middle_eleven_one (q 1) (DecimalDigits.carry q 2)
        (DecimalDigits.carry q (L - 1)) (DecimalDigits.carry q (L - 2))
        hrb1 hrb2 hl2 hr1 he1
    exact Or.inr ⟨hone,h012,hc11,hcases⟩

/-- Two actual ordinary predecessor steps rule out the [1,15] alternative.
The theorem needs t>=2, not a late W3 threshold; the selected predecessor
and its complete canonical width/column link are unchanged. -/
theorem actual_three_eleven_before (t L : Nat) (d : Nat → Nat)
    (ht : 2 ≤ t) (hL : 4 ≤ L)
    (hcan : Canonical (orbit 196 t) d L)
    (hp : TargetPrefix (columnSum d L)) :
    ∃ e : Nat → Nat,
      Canonical (orbit 196 (t - 1)) e (L - 1) ∧
      DecimalDigits.carry (columnSum e (L - 1)) (L - 1) = 1 ∧
      GrowthPorts (columnSum e (L - 1)) (L - 1) ∧
      (∀ i, i < L →
        nextColumns (columnSum e (L - 1)) (L - 1) i = columnSum d L i) := by
  obtain ⟨e,K,he,hW,hcols⟩ :=
    ZeroGapASecondActual.previous_columns t L d (by omega) hcan
  let q := columnSum e K
  change nextWidth q K = L at hW
  change (∀ i, i < L → nextColumns q K i = columnSum d L i) at hcols
  have ha : Admissible K q := canonical_admissible _ _ _ he
  have hmax : nextWidth q K ≤ K + 1 := by
    unfold nextWidth
    split <;> omega
  have hK : 3 ≤ K := by omega
  have hnext : TargetPrefix (nextColumns q K) := by
    change nextColumns q K 0 = 3 ∧ nextColumns q K 1 = 11
    rw [hcols 0 (by omega),hcols 1 (by omega)]
    exact hp
  have hcases := three_eleven_source_alternatives q K ha hK hnext
  rcases hcases with ⟨hg,hnogrow⟩ | ⟨hg,hgrow⟩
  · have hKL : K = L := by
      simpa only [nextWidth,hg,if_true] using hW
    subst K
    obtain ⟨f,J,hf,hWf,hfcols⟩ :=
      ZeroGapASecondActual.previous_columns (t - 1) L e (by omega) he
    let p := columnSum f J
    change nextWidth p J = L at hWf
    change (∀ i, i < L → nextColumns p J i = columnSum e L i) at hfcols
    have hfa : Admissible J p := canonical_admissible _ _ _ hf
    have hmaxf : nextWidth p J ≤ J + 1 := by
      unfold nextWidth
      split <;> omega
    have hJ : 2 ≤ J := by omega
    have hhead : nextColumns p J 0 = 1 := by
      rw [hfcols 0 (by omega)]
      exact hnogrow.1
    have hbound := one_source_second_le_ten p J hfa hJ hhead
    rw [hfcols 1 (by omega)] at hbound
    have h15 := hnogrow.2.1
    change columnSum e L 1 = 15 at h15
    omega
  · have hwidth : K + 1 = L := by
      simpa only [nextWidth,hg,show (1:Nat) ≠ 0 by decide,if_false] using hW
    have hKL : K = L - 1 := by omega
    subst K
    exact ⟨e,he,hg,hgrow,hcols⟩

#print axioms one_source_second_le_ten
#print axioms three_eleven_source_alternatives
#print axioms actual_three_eleven_before

end Actual196ThreeElevenPredecessor

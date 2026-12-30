import P196.Direct196Nongrowth.KFourUnitFourPreviousImageCore
import P196.Direct196Overflow.ZeroGapASecondActual
import P196.Agent124ForwardInvariant.Agent124Forward

/-!
SOURCE_ONLY_UNCOMPILED. Two independent actual-history obstructions to the
old width48 allocation are retained separately. The sharp width bound is
transported from the accepted time100 state; the digit obstruction follows
from a genuine incoming map. Neither excludes head13 or paired prefix[3,4,9].

A different canonical allocation of the entire old paired profile has a
genuine predecessor and the same next integer. Its existence is a local
certificate, not actual196 occurrence. The old fixture and criterion are
unchanged. All closed decide +kernel proofs below are authored, not executed.
-/
namespace Direct196Nongrowth.TwoEntryWholeGuardAncestryObstruction

open Lychrel196 DecimalDigits FoldedDecimal
open Direct196Nongrowth.KFourUnitFourPreviousImageCore

set_option autoImplicit false
set_option Elab.async false

/-- The accepted time100 outer potential is retained at the SAME actual width. -/
theorem actual_width_potential
    (tau H : Nat) (d : Nat → Nat)
    (ht : 100 ≤ tau) (hcan : Canonical (orbit 196 tau) d H) :
    (tau - 100) + 188 ≤ 4 * H + 1 := by
  have htime : 100 + (tau - 100) = tau := by omega
  have horbit := LychrelCertificates.orbit_add 196 100 (tau - 100)
  rw [htime, Agent124.Forward.orbit196_100] at horbit
  have hadm : Admissible 47 Agent124.Forward.q100 :=
    NormalizationBridge.canonical_admissible
      Agent124.Forward.N100 Agent124.Forward.d100 47 Agent124.Forward.canonical100
  obtain ⟨e, he, _hrep⟩ := OverflowCarryNormalization.iterPairs_representation
    Agent124.Forward.N100 Agent124.Forward.d100 Agent124.Forward.q100
    47 (tau - 100) Agent124.Forward.canonical100 (fun _ _ => rfl)
  have hd : Canonical (orbit Agent124.Forward.N100 (tau - 100)) d H := by
    rw [← horbit]
    exact hcan
  have heL := DecimalQuantitativeMass.decimalLength_of_canonical
    (orbit Agent124.Forward.N100 (tau - 100)) e
    (OverflowCarryNormalization.iterPairs Agent124.Forward.q100 47 (tau - 100)).1 he
  have hdL := DecimalQuantitativeMass.decimalLength_of_canonical
    (orbit Agent124.Forward.N100 (tau - 100)) d H hd
  have hW :
      (OverflowCarryNormalization.iterPairs Agent124.Forward.q100 47 (tau - 100)).1 = H := by
    omega
  have hp := DecimalWidthGrowth.width_lower_potential
    Agent124.Forward.q100 47 (tau - 100) hadm
  have hpot : DecimalWidthGrowth.lowerPotential (Agent124.Forward.q100 0) = 1 := by
    decide +kernel
  rw [hW, hpot] at hp
  exact hp

theorem actual_width_at_least_49
    (tau H : Nat) (d : Nat → Nat)
    (ht : 106 ≤ tau) (hcan : Canonical (orbit 196 tau) d H) :
    49 ≤ H := by
  have h := actual_width_potential tau H d (by omega) hcan
  omega

theorem actual_width_at_113
    (H : Nat) (d : Nat → Nat)
    (hcan : Canonical (orbit 196 113) d H) :
    50 ≤ H := by
  have h := actual_width_potential 113 H d (by decide) hcan
  omega

/-- The original seven-input clock supplies the bound without another premise. -/
theorem original_seven_oldest_width
    (t H : Nat) (h : Nat → Nat)
    (ht : 110 ≤ t) (hcan : Canonical (orbit 196 (t - 4)) h H) :
    49 ≤ H ∧ ((t - 4) - 100) + 188 ≤ 4 * H + 1 := by
  exact ⟨actual_width_at_least_49 (t - 4) H h (by omega) hcan,
    actual_width_potential (t - 4) H h (by omega) hcan⟩

/-- A reflected output4 can differ from its mate only by an incoming carry bit. -/
theorem incoming_top_two_second_four_bounds
    (a b K L : Nat) (w e : Nat → Nat)
    (hw : Canonical a w K) (he : Canonical b e L) (hstep : step a = b)
    (hL : 2 ≤ L) (htop : e (L - 1) = 2) (hmirror : e (L - 2) = 4) :
    3 ≤ e 1 ∧ e 1 ≤ 5 := by
  have hm := canonical_step_digits a b K L w e hw he hstep
  rcases hm.digits with ⟨_hc, hW, hds⟩ | ⟨hc, hW, hds⟩
  · subst L
    have c1 := hm.carry_bounds 1 (by omega)
    have cb := hm.carry_bounds (K - 2) (by omega)
    have hq := columnSum_bounded w K hw.2.1 1 (by omega)
    have hi : K - 1 - 1 = K - 2 := by omega
    have hs := columnSum_symmetric w K 1 (by omega)
    rw [hi] at hs
    have hlo := hds 1 (by omega)
    have hhi := hds (K - 2) (by omega)
    change (columnSum w K 1 + carry (columnSum w K) 1) % 10 = e 1 at hlo
    change (columnSum w K (K - 2) + carry (columnSum w K) (K - 2)) % 10 =
      e (K - 2) at hhi
    rw [← hs, hmirror] at hhi
    omega
  · have hout := hds K (by omega)
    have heK : e K = 2 := by
      have hh := htop
      rw [hW] at hh
      simpa only [Nat.add_sub_cancel] using hh
    have hcK : carry (columnSum w K) K = e K := by
      simpa only [extended, Nat.lt_irrefl, if_false] using hout
    omega

/-- Positive actual time supplies a genuine predecessor of this SAME row. -/
theorem actual_top_two_second_four_bounds
    (tau L : Nat) (e : Nat → Nat)
    (ht : 0 < tau) (hcan : Canonical (orbit 196 tau) e L)
    (hL : 2 ≤ L) (htop : e (L - 1) = 2) (hmirror : e (L - 2) = 4) :
    3 ≤ e 1 ∧ e 1 ≤ 5 := by
  obtain ⟨w, K, hw, _hwidth, _hcolumns⟩ :=
    Direct196Overflow.ZeroGapASecondActual.previous_columns tau L e ht hcan
  have htime : tau - 1 + 1 = tau := by omega
  have hstep : step (orbit 196 (tau - 1)) = orbit 196 tau := by
    change orbit 196 (tau - 1 + 1) = orbit 196 tau
    rw [htime]
  exact incoming_top_two_second_four_bounds
    (orbit 196 (tau - 1)) (orbit 196 tau) K L w e
    hw hcan hstep hL htop hmirror

private def hDigit (i : Nat) : Nat :=
  ([1,0,0,0,5,5,5,5,5,5,5,5,5,5,5,5,5,5,5,5,5,5,9,5,9,5,9,9,9,9,9,9,9,9,9,9,9,9,9,9,9,9,9,9,9,9,4,2] : List Nat).getD i 0

private theorem h_canonical : Canonical 249999999999999999999959595555555555555555550001 hDigit 48 := by
  refine ⟨by decide +kernel, ?_, by decide +kernel, by decide +kernel⟩
  have hb : ∀ i : Fin 48, hDigit i.val ≤ 9 := by decide +kernel
  intro i hi
  exact hb ⟨i, hi⟩

/-- This fixed digit allocation has no genuine predecessor at any positive clock. -/
theorem wide48_fixture_not_actual (tau : Nat) (ht : 0 < tau) :
    orbit 196 tau ≠ 249999999999999999999959595555555555555555550001 := by
  intro heq
  have hcan : Canonical (orbit 196 tau) hDigit 48 := by
    rw [heq]
    exact h_canonical
  have hb := actual_top_two_second_four_bounds tau 48 hDigit ht hcan
    (by decide) (by decide +kernel) (by decide +kernel)
  have hz : hDigit 1 = 0 := by decide +kernel
  omega

theorem original_seven_oldest_not_fixture (t : Nat) (ht : 110 ≤ t) :
    orbit 196 (t - 4) ≠ 249999999999999999999959595555555555555555550001 := by
  exact wide48_fixture_not_actual (t - 4) (by omega)

private def zDigit (i : Nat) : Nat :=
  ([0,6,4,2,4,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,3,2,5,6,1] : List Nat).getD i 0

private theorem z_canonical : Canonical 165234444444444444444444333333333333333333342460 zDigit 48 := by
  refine ⟨by decide +kernel, ?_, by decide +kernel, by decide +kernel⟩
  have hb : ∀ i : Fin 48, zDigit i.val ≤ 9 := by decide +kernel
  intro i hi
  exact hb ⟨i, hi⟩

private def altDigit (i : Nat) : Nat :=
  ([1,2,0,5,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,4,9,2,2] : List Nat).getD i 0

private theorem alt_canonical : Canonical 229477777777777777777777777777777777777777775021 altDigit 48 := by
  refine ⟨by decide +kernel, ?_, by decide +kernel, by decide +kernel⟩
  have hb : ∀ i : Fin 48, altDigit i.val ≤ 9 := by decide +kernel
  intro i hi
  exact hb ⟨i, hi⟩

/-- Allocation matters for incoming realizability: this different genuine image
has the entire old paired profile and consequently the same next integer. -/
theorem wide48_profile_image_allocation :
    ∃ z alt old : Nat → Nat,
      Canonical 165234444444444444444444333333333333333333342460 z 48 ∧
      Canonical 229477777777777777777777777777777777777777775021 alt 48 ∧
      Canonical 249999999999999999999959595555555555555555550001 old 48 ∧
      step 165234444444444444444444333333333333333333342460 = 229477777777777777777777777777777777777777775021 ∧
      SameIncomingDigits z alt 48 48 ∧
      (∀ i, i < 48 → columnSum alt 48 i = columnSum old 48 i) ∧
      step 229477777777777777777777777777777777777777775021 = 350055555555555555555555555555555555555555549943 ∧
      step 249999999999999999999959595555555555555555550001 = 350055555555555555555555555555555555555555549943 ∧
      165234444444444444444444333333333333333333342460 % 99 = 22 ∧ 229477777777777777777777777777777777777777775021 % 99 = 44 := by
  have hZA : step 165234444444444444444444333333333333333333342460 = 229477777777777777777777777777777777777777775021 := by decide +kernel
  have hm := canonical_step_digits 165234444444444444444444333333333333333333342460 229477777777777777777777777777777777777777775021
    48 48 zDigit altDigit z_canonical alt_canonical hZA
  have heq : ∀ i, i < 48 →
      columnSum altDigit 48 i = columnSum hDigit 48 i := by
    intro i hi
    have hfin : ∀ i : Fin 48,
        columnSum altDigit 48 i.val = columnSum hDigit 48 i.val := by decide +kernel
    exact hfin ⟨i, hi⟩
  exact ⟨zDigit, altDigit, hDigit, z_canonical, alt_canonical, h_canonical,
    hZA, hm, heq, by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel⟩

#print axioms actual_width_potential
#print axioms actual_width_at_least_49
#print axioms actual_width_at_113
#print axioms original_seven_oldest_width
#print axioms incoming_top_two_second_four_bounds
#print axioms actual_top_two_second_four_bounds
#print axioms wide48_fixture_not_actual
#print axioms original_seven_oldest_not_fixture
#print axioms wide48_profile_image_allocation

end Direct196Nongrowth.TwoEntryWholeGuardAncestryObstruction

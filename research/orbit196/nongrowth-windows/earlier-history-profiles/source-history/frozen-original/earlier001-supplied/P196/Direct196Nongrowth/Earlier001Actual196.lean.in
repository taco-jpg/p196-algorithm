import P196.Direct196Nongrowth.Earlier001SecondColumn
import P196.Drafts.ResearchMainExistenceAttempt.PrefixObstruction

/-!
SOURCE_ONLY_UNCOMPILED.
Literal196 earlier001 transport for the SAME supplied canonical p at
T-6 and g at T-3. Two nongrowing steps and one growing step have widths
L, L, L, L+1. The active coefficient map is derived from iterated
representation and canonical uniqueness. The complete physical001
conclusion is transported to the supplied G row without selecting a new
external witness or assuming an active-map hypothesis.

The raw001 source is source-only and its independent peer is pending
at this first freeze. The earlier100 transport template is reported
compiled by Root; its theorem is not imported or invoked here.
-/
namespace P196.Direct196Nongrowth.Earlier001Actual196

open Lychrel196 DecimalDigits FoldedDecimal OverflowCarryNormalization
open P196.Direct196Nongrowth.Earlier001SecondColumn

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 200000

private theorem iterPairs001 (u : Nat → Nat) (L : Nat)
    (hcU : carry u L = 0)
    (hcV : carry (nextColumns u L) L = 0)
    (hcR : carry (nextColumns (nextColumns u L) L) L = 1) :
    iterPairs u L 3 = (L + 1,
      nextColumns (nextColumns (nextColumns u L) L) L) := by
  simp only [iterPairs, nextWidth, hcU, hcV, hcR, if_true,
    Nat.one_ne_zero, if_false]

private theorem earlier001_clock (T : Nat) (hT : 6 ≤ T) :
    T - 6 + 3 = T - 3 := by omega

/-- Literal196 supplied-row bridge retaining the complete physical001
second-column result and every active coefficient of the same G row. -/
theorem actual196001_second_profiles
    (T L W : Nat) (p g : Nat → Nat)
    (hT : 6 ≤ T)
    (hp : Canonical (orbit 196 (T - 6)) p L)
    (hg : Canonical (orbit 196 (T - 3)) g W)
    (hL : 2 ≤ L) (hu0 : columnSum p L 0 = 2)
    (hcU : carry (columnSum p L) L = 0)
    (hcV : carry (nextColumns (columnSum p L) L) L = 0)
    (hcR : carry (nextColumns (nextColumns (columnSum p L) L) L) L = 1)
    (hG : columnSum g W 0 = 10) :
    let u := columnSum p L
    let v := nextColumns u L
    let r := nextColumns v L
    W = L + 1 ∧
    (∀ i, i < W → (iterPairs u L 3).2 i = columnSum g W i) ∧
    v 0 = 4 ∧ r 0 = 9 ∧
    carry u (L - 1) = 0 ∧ carry v (L - 1) = 1 ∧
    carry r (L - 1) = 1 ∧
    nextWidth u L = L ∧ nextWidth v L = L ∧ nextWidth r L = L + 1 ∧
    SecondProfiles (u 1) (v 1) (r 1) (columnSum g W 1)
      (carry u (L - 2)) (carry v (L - 2)) (carry r (L - 2)) := by
  let u := columnSum p L
  let v := nextColumns u L
  let r := nextColumns v L
  let gRaw := nextColumns r L
  have hu : Admissible L u := NormalizationBridge.canonical_admissible _ _ _ hp
  have hIter : iterPairs u L 3 = (L + 1, gRaw) :=
    iterPairs001 u L hcU hcV hcR
  obtain ⟨d, hd, hm⟩ := iterPairs_representation (orbit 196 (T - 6)) p u L 3 hp
    (fun _ _ => rfl)
  rw [hIter] at hd hm
  have hTime : orbit (orbit 196 (T - 6)) 3 = orbit 196 (T - 3) := by
    rw [← LychrelCertificates.orbit_add, earlier001_clock T hT]
  rw [hTime] at hd
  obtain ⟨hWidth, hSame⟩ := DecimalPrefixObstruction.canonical_columns_agree
    (orbit 196 (T - 3)) d g (L + 1) W hd hg
  have hMap : ∀ i, i < W → gRaw i = columnSum g W i := by
    intro i hi
    have hiL : i < L + 1 := by simpa only [hWidth] using hi
    exact (hm i hiL).symm.trans (hSame i hiL)
  have hWTwo : 2 ≤ W := by
    rw [← hWidth]
    exact Nat.le_trans hL (Nat.le_succ L)
  have hZeroW : 0 < W := Nat.lt_of_lt_of_le (by decide : 0 < 2) hWTwo
  have hOneW : 1 < W := Nat.lt_of_lt_of_le (by decide : 1 < 2) hWTwo
  have hRaw : gRaw 0 = 10 := (hMap 0 hZeroW).trans hG
  have hPhysical := physical001_second_profiles u L hu hL hu0 hcU hcV hcR hRaw
  change
    v 0 = 4 ∧ r 0 = 9 ∧
    carry u (L - 1) = 0 ∧ carry v (L - 1) = 1 ∧
    carry r (L - 1) = 1 ∧
    nextWidth u L = L ∧ nextWidth v L = L ∧ nextWidth r L = L + 1 ∧
    SecondProfiles (u 1) (v 1) (r 1) (gRaw 1)
      (carry u (L - 2)) (carry v (L - 2)) (carry r (L - 2)) at hPhysical
  rw [hMap 1 hOneW] at hPhysical
  refine ⟨hWidth.symm, ?_, hPhysical⟩
  intro i hi
  change (iterPairs u L 3).2 i = columnSum g W i
  rw [hIter]
  exact hMap i hi

#print axioms actual196001_second_profiles

end P196.Direct196Nongrowth.Earlier001Actual196

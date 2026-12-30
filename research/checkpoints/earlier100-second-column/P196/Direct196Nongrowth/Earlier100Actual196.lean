import P196.Direct196Nongrowth.Earlier100SecondColumn
import P196.Drafts.ResearchMainExistenceAttempt.PrefixObstruction

/-! The complete earlier100 cover attached to the SAME supplied canonical
rows of the literal196 orbit at T-6 andT-3. The full bounded normalized map
is derived from representation and canonical uniqueness, not assumed.
No selected seed or source-only first-hit cover is imported. -/
namespace P196.Direct196Nongrowth.Earlier100Actual196

open Lychrel196 DecimalDigits FoldedDecimal OverflowCarryNormalization
open P196.Direct196Nongrowth.Earlier100SecondColumn

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 200000

private theorem iterPairs100 (u : Nat → Nat) (L : Nat)
    (hcU : carry u L = 1)
    (hcV : carry (nextColumns u L) (L + 1) = 0)
    (hcR : carry (nextColumns (nextColumns u L) (L + 1)) (L + 1) = 0) :
    iterPairs u L 3 = (L + 1,
      nextColumns (nextColumns (nextColumns u L) (L + 1)) (L + 1)) := by
  simp only [iterPairs, nextWidth, hcU, Nat.one_ne_zero, if_false, hcV, hcR, if_true]

/-- A fourteen-input literal196 endpoint. Both canonical representatives
are supplied, every active output coefficient is matched, and the entire
sixteen-row physical cover is retained. -/
theorem actual196100_second_profiles
    (T L W : Nat) (p g : Nat → Nat)
    (hT : 6 ≤ T)
    (hp : Canonical (orbit 196 (T - 6)) p L)
    (hg : Canonical (orbit 196 (T - 3)) g W)
    (hL : 2 ≤ L) (hu0 : columnSum p L 0 = 11)
    (hcU : carry (columnSum p L) L = 1)
    (hcV : carry (nextColumns (columnSum p L) L) (L + 1) = 0)
    (hcR : carry (nextColumns (nextColumns (columnSum p L) L) (L + 1)) (L + 1) = 0)
    (hG : columnSum g W 0 = 10 ∨ columnSum g W 0 = 11) :
    let u := columnSum p L
    let v := nextColumns u L
    let r := nextColumns v (L + 1)
    W = L + 1 ∧
    (∀ i, i < W → (iterPairs u L 3).2 i = columnSum g W i) ∧
    v 0 = 2 ∧ r 0 = 5 ∧ carry v L = 1 ∧
    SecondProfiles (u 1) (v 1) (r 1) (columnSum g W 0) (columnSum g W 1)
      (carry u (L - 1)) (carry v (L - 1)) (carry r (L - 1)) := by
  let u := columnSum p L
  let v := nextColumns u L
  let r := nextColumns v (L + 1)
  let gRaw := nextColumns r (L + 1)
  have hu : Admissible L u := NormalizationBridge.canonical_admissible _ _ _ hp
  have hIter : iterPairs u L 3 = (L + 1, gRaw) := iterPairs100 u L hcU hcV hcR
  obtain ⟨d, hd, hm⟩ := iterPairs_representation (orbit 196 (T - 6)) p u L 3 hp
    (fun _ _ => rfl)
  rw [hIter] at hd hm
  have hTime : orbit (orbit 196 (T - 6)) 3 = orbit 196 (T - 3) := by
    rw [← LychrelCertificates.orbit_add, show T - 6 + 3 = T - 3 by omega]
  rw [hTime] at hd
  obtain ⟨hWidth, hSame⟩ := DecimalPrefixObstruction.canonical_columns_agree
    (orbit 196 (T - 3)) d g (L + 1) W hd hg
  have hMap : ∀ i, i < W → gRaw i = columnSum g W i := by
    intro i hi
    exact (hm i (by omega)).symm.trans (hSame i (by omega))
  have hRaw : gRaw 0 = 10 ∨ gRaw 0 = 11 := by
    rw [hMap 0 (by omega)]
    exact hG
  obtain ⟨hv0, hr0, hvBack, hProfile⟩ :=
    physical100_second_profiles u L hu hL hu0 hcU hcV hcR hRaw
  change SecondProfiles (u 1) (v 1) (r 1) (gRaw 0) (gRaw 1)
    (carry u (L - 1)) (carry v (L - 1)) (carry r (L - 1)) at hProfile
  rw [hMap 0 (by omega), hMap 1 (by omega)] at hProfile
  refine ⟨hWidth.symm, ?_, hv0, hr0, hvBack, hProfile⟩
  intro i hi
  change (iterPairs u L 3).2 i = columnSum g W i
  rw [hIter]
  exact hMap i hi

#print axioms actual196100_second_profiles

end P196.Direct196Nongrowth.Earlier100Actual196

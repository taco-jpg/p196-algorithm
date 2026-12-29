import P196.Direct196Nongrowth.Earlier100ThirdColumn
import P196.Direct196Nongrowth.Earlier100AgePruning

/-!
The physical third-column restriction attached to the SAME supplied
canonical rows at actual196 times T-6 and T-3. The source second-seven
condition is derived from the accepted two-predecessor bound and the
second-column profile. No extra tail map or selected seed is assumed.
-/
namespace P196.Direct196Nongrowth.Earlier100ThirdActual196

open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge OverflowCarryNormalization
open P196.Direct196Nongrowth.Earlier100SecondColumn
open P196.Direct196Nongrowth.Earlier100AgePruning
open P196.Direct196Nongrowth.Earlier100ThirdColumn

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 200000

/-- Literal196 third-column restrictions for the earlier100 arm ending in
outer eleven. The full canonical map and correlated second profile remain. -/
theorem actual196100_eleven_third_restrictions
    (T L W : Nat) (p g : Nat → Nat)
    (hT : 8 ≤ T)
    (hp : Canonical (orbit 196 (T - 6)) p L)
    (hg : Canonical (orbit 196 (T - 3)) g W)
    (hL : 3 ≤ L) (hu0 : columnSum p L 0 = 11)
    (hcU : carry (columnSum p L) L = 1)
    (hcV : carry (nextColumns (columnSum p L) L) (L + 1) = 0)
    (hcR : carry (nextColumns (nextColumns (columnSum p L) L) (L + 1)) (L + 1) = 0)
    (hG : columnSum g W 0 = 11) :
    let u := columnSum p L
    let v := nextColumns u L
    let r := nextColumns v (L + 1)
    W = L + 1 ∧
    (∀ i, i < W → (iterPairs u L 3).2 i = columnSum g W i) ∧
    u 1 = 7 ∧
    SecondProfiles (u 1) (v 1) (r 1) (columnSum g W 0) (columnSum g W 1)
      (carry u (L - 1)) (carry v (L - 1)) (carry r (L - 1)) ∧
    v 1 = 9 ∧ r 1 = 9 ∧ columnSum g W 1 = 9 ∧ carry u (L - 1) = 0 ∧
    ThirdRelations (u 2) (v 2) (r 2) (columnSum g W 2)
      (carry u (L - 2)) (carry v (L - 2))
      (carry r (L - 2)) (carry u (L - 3)) ∧
    v 2 ≤ 17 ∧ r 2 ≤ 15 ∧ columnSum g W 2 ≤ 11 ∧
    SourceThirdCases (u 2) := by
  let u := columnSum p L
  let v := nextColumns u L
  let r := nextColumns v (L + 1)
  change carry u L = 1 at hcU
  change carry v (L + 1) = 0 at hcV
  change carry r (L + 1) = 0 at hcR
  obtain ⟨hWidth, hMap, hSecond, _, _, _, hProfile⟩ :=
    actual196100_source_second_seven_or_eight
      T L W p g hT hp hg hL hu0 hcU hcV hcR (Or.inr hG)
  change ∀ i, i < W → (iterPairs u L 3).2 i = columnSum g W i at hMap
  have hEleven := eleven_profile
    (u 1) (v 1) (r 1) (columnSum g W 0) (columnSum g W 1)
    (carry u (L - 1)) (carry v (L - 1)) (carry r (L - 1)) hProfile hG
  have hu1 : u 1 = 7 := by
    have hChoice := hEleven.1
    change u 1 = 7 ∨ u 1 = 8 at hSecond
    omega
  have hThree : (iterPairs u L 3).2 = nextColumns r (L + 1) := by
    simp only [iterPairs, nextWidth, hcU, Nat.one_ne_zero, if_false,
      show nextColumns u L = v from rfl, hcV, if_true,
      show nextColumns v (L + 1) = r from rfl, hcR]
  have hMap' : ∀ i, i < W → nextColumns r (L + 1) i = columnSum g W i := by
    simpa only [hThree] using hMap
  have hRawHead : nextColumns r (L + 1) 0 = 11 :=
    (hMap' 0 (by omega)).trans hG
  have hThird := physical100_eleven_third_restrictions u L
    (canonical_admissible (orbit 196 (T - 6)) p L hp)
    hL hu0 hu1 hcU hcV hcR hRawHead
  change v 1 = 9 ∧ r 1 = 9 ∧ nextColumns r (L + 1) 1 = 9 ∧
    carry u (L - 1) = 0 ∧
    ThirdRelations (u 2) (v 2) (r 2) (nextColumns r (L + 1) 2)
      (carry u (L - 2)) (carry v (L - 2))
      (carry r (L - 2)) (carry u (L - 3)) ∧
    v 2 ≤ 17 ∧ r 2 ≤ 15 ∧ nextColumns r (L + 1) 2 ≤ 11 ∧
    SourceThirdCases (u 2) at hThird
  rw [hMap' 1 (by omega), hMap' 2 (by omega)] at hThird
  exact ⟨hWidth, hMap, hu1, hProfile, hThird⟩

#print axioms actual196100_eleven_third_restrictions

end P196.Direct196Nongrowth.Earlier100ThirdActual196

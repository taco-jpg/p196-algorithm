import P196.Direct196Nongrowth.Earlier100ThirdActual196
import P196.Direct196Nongrowth.TerminalElevenNineThird

/-!
Combine the earlier100 actual196 restriction with the following genuine
terminal100 chain. Only its final third coefficient is required to be low.
Both three-step histories meet at the same supplied canonical G row.
-/
namespace P196.Direct196Nongrowth.Earlier100TerminalThird

open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge OverflowCarryNormalization
open P196.Direct196Nongrowth.Earlier100SecondColumn
open P196.Direct196Nongrowth.Earlier100ThirdColumn
open P196.Direct196Nongrowth.Earlier100ThirdActual196
open P196.Direct196Nongrowth.TerminalElevenNineThird

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 200000

/-- The complete earlier100 result remains, and the actual terminal chain
removes exactly third coefficients3 and8 from its previous bound0 through11.
No occurrence of any surviving coefficient or first-hit exclusion is asserted. -/
theorem actual196100_terminal_third_restrictions
    (T L W : Nat) (p g : Nat → Nat)
    (hT : 8 ≤ T)
    (hp : Canonical (orbit 196 (T - 6)) p L)
    (hg : Canonical (orbit 196 (T - 3)) g W)
    (hL : 3 ≤ L) (hu0 : columnSum p L 0 = 11)
    (hcU : carry (columnSum p L) L = 1)
    (hcV : carry (nextColumns (columnSum p L) L) (L + 1) = 0)
    (hcR : carry (nextColumns (nextColumns (columnSum p L) L) (L + 1)) (L + 1) = 0)
    (hG : columnSum g W 0 = 11)
    (hcG : carry (columnSum g W) W = 1)
    (hcE : carry (nextColumns (columnSum g W) W) (W + 1) = 0)
    (hcQ : carry (nextColumns (nextColumns (columnSum g W) W) (W + 1)) (W + 1) = 0)
    (hD : nextColumns (nextColumns (nextColumns (columnSum g W) W) (W + 1)) (W + 1) 2 ≤ 9) :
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
    v 2 ≤ 17 ∧ r 2 ≤ 15 ∧ columnSum g W 2 ≤ 11 ∧ SourceThirdCases (u 2) ∧
    columnSum g W 2 ≠ 3 ∧ columnSum g W 2 ≠ 8 ∧
    (columnSum g W 2 = 0 ∨ columnSum g W 2 = 1 ∨ columnSum g W 2 = 2 ∨
      columnSum g W 2 = 4 ∨ columnSum g W 2 = 5 ∨ columnSum g W 2 = 6 ∨
      columnSum g W 2 = 7 ∨ columnSum g W 2 = 9 ∨ columnSum g W 2 = 10 ∨
      columnSum g W 2 = 11) := by
  obtain ⟨hWidth, hMap, hu1, hProfile, hv1, hr1, hg1, huBack, hRelations,
      hv2, hr2, hg2, hUChoices⟩ := actual196100_eleven_third_restrictions
    T L W p g hT hp hg hL hu0 hcU hcV hcR hG
  have hCuts := physical_terminal100_eleven_nine_third_exclusions
    (columnSum g W) W (canonical_admissible (orbit 196 (T - 3)) g W hg)
    (by omega) hG hg1 hcG hcE hcQ hD
  refine ⟨hWidth, hMap, hu1, hProfile, hv1, hr1, hg1, huBack, hRelations,
    hv2, hr2, hg2, hUChoices, hCuts.1, hCuts.2.1, ?_⟩
  omega

#print axioms actual196100_terminal_third_restrictions

end P196.Direct196Nongrowth.Earlier100TerminalThird

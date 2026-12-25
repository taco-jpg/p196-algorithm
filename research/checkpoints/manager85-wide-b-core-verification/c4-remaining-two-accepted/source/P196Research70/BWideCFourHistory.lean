import P196Research13.BMiddleActual
import P196Research57.BWideFourZero

/-! Original196 c=4 caller. The accepted middle-history producer supplies
the predecessor used by the zero/phase consumer. The complete history is
retained; no independent middle numeral or ordinary middle orbit is chosen. -/
namespace P196Research70.BWideCFourHistory

open Lychrel196 DecimalDigits FoldedDecimal SevenColumnProjection Direct196Overflow
open P196Research13.BMiddleActual

set_option autoImplicit false
set_option Elab.async false

/-- Original wide-B hypotheses produce a complete same-predecessor history
whose four middle columns and digits are zero, with actual residue8,
absolute time phase5, and the sharpened frontier bound113. -/
theorem actual196_cfour_zero_history
    (t L m : Nat) (d : Nat → Nat)
    (ht : 110 ≤ t) (hm : 4 ≤ m)
    (hcan : Canonical (orbit 196 t) d L)
    (hgrowth : carry (columnSum d L) L = 1)
    (hfirst : ∀ s, s ≤ t → ¬ Palindrome (orbit 196 s))
    (hpal : Palindrome (orbit 196 (t+1)))
    (hp : wordPrefix (columnSum d L) (m+4) = ZeroGapB.target m 11)
    (hL : L = 2*(m+4)+4) :
    ∃ h : MiddleHistory t m 4 d,
      wordPrefix (fun i => columnSum h.source L (m+4+i)) 4 = [0,0,0,0] ∧
      (∀ i, i < 4 → h.source (m+4+i) = 0) ∧
      orbit 196 t % 9 = 8 ∧ t % 6 = 5 ∧ 113 ≤ t := by
  subst L
  obtain ⟨h⟩ := actual_B_middle_contract
    t m 4 d (by omega) (by decide) hcan hp
  refine ⟨h, ?_⟩
  exact P196Research57.BWideFourZero.actual_four_middle_zero_phase
    t (2*(m+4)+4) m d h.source ht hm (by omega) (by omega)
    hcan hgrowth hfirst hpal hp
    h.canonical_source h.full_carry h.source_prefix rfl

#print axioms actual196_cfour_zero_history

end P196Research70.BWideCFourHistory


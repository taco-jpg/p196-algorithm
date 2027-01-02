import P196.FoldedCarryTransducer.Definitions
import Lean

/-! Uncompiled scalar arithmetic draft for the strict-endpoint inverse seam theorem.
The paper proof derives the carry-sum identities from the original folded transducer.
These lemmas do not yet formalize that derivation or an infinite physical orbit. -/
namespace Opp9SignedNineSeam

theorem flat_endpoint_repair (d l h S e : Int)
    (hl : 0 ≤ l ∧ l ≤ 1) (hh : 0 ≤ h ∧ h ≤ 1)
    (he : e = 0) (hs : S = 1 + e)
    (hout : 2 * (18 + d) + l + h + 1 - 10 * (1 + S) = 18) :
    d = 0 ∧ l + h = 1 := by
  omega

theorem growth_endpoint_repair_iff (d e S : Int) (hs : S = 1 + e) :
    9 + e + (18 + d) + 1 - 10 * S = 18 ↔ d = 9 * e := by
  omega

theorem growth_repair_allowed_defects (d e S : Int)
    (he : -1 ≤ e ∧ e ≤ 1) (hs : S = 1 + e)
    (hout : 9 + e + (18 + d) + 1 - 10 * S = 18) :
    d = -9 ∨ d = 0 ∨ d = 9 := by
  omega

end Opp9SignedNineSeam

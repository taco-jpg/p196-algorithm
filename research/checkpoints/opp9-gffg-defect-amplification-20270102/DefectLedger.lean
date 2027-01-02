import P196.FoldedCarryTransducer.Definitions
import Lean

/-! Uncompiled arithmetic draft, not a kernel certificate.
The physical interpretation and arbitrary-width carry derivation are in README.md.
No original definitions are changed. -/
namespace Opp9GFFGDefectAmplification

theorem flat_defect_ledger (a b l h S d e eps : Int)
    (hd : d = a + b - 18)
    (he : S = 1 + e)
    (hep : eps = l + h - 1) :
    2 * (a + b) + l + h + 1 - 10 * (1 + S) - 18 =
      2 * d + eps - 10 * e := by
  omega

theorem interior_preserving_flat_cannot_reduce_nonzero_abs
    (d eps dNext : Int)
    (hep : -1 ≤ eps ∧ eps ≤ 1)
    (hn : dNext = 2 * d + eps)
    (hd : d ≠ 0) :
    (d > 0 ∧ dNext ≥ d) ∨ (d < 0 ∧ dNext ≤ d) := by
  omega

theorem gffg_scalar_chain (d0 d1 d2 d3 d4 : Int)
    (h0 : d0 = 0)
    (h1 : d1 = d0 - 2)
    (h2 : d2 = 2 * d1 - 1)
    (h3 : d3 = 2 * d2 + 1)
    (h4 : d4 = d3 - 9 * (-1 : Int)) :
    d1 = -2 ∧ d2 = -5 ∧ d3 = -9 ∧ d4 = 0 := by
  omega

end Opp9GFFGDefectAmplification

import P196.Boundaries.Seam76.LiteralBridge.Adapter
import P196.Boundaries.Seam152.CarrySeparation.RepairedEntry
namespace N76LiteralBridge
open N152CarrySeparation.TerminalPrefixProduct
open MovingWall N76CycleLift
set_option Elab.async false
/-- First seven original edges on the same constructed words; no return claim. -/
theorem repaired_initial_original (n : Nat) :
    mwedgeOK 10 (localEdge 0 (RepairedEntry.Q0 n) (RepairedEntry.Q1 n)) = true ∧
    mwedgeOK 10 (localEdge 1 (RepairedEntry.Q1 n) (RepairedEntry.Q2 n)) = true ∧
    mwedgeOK 10 (localEdge 2 (RepairedEntry.Q2 n) (RepairedEntry.Q3 n)) = true ∧
    mwedgeOK 10 (localEdge 3 (RepairedEntry.Q3 n) (RepairedEntry.Q4 n)) = true ∧
    mwedgeOK 10 (localEdge 4 (RepairedEntry.Q4 n) (RepairedEntry.Q5 n)) = true ∧
    mwedgeOK 10 (localEdge 5 (RepairedEntry.Q5 n) (RepairedEntry.Q6 n)) = true ∧
    mwedgeOK 10 (localEdge 6 (RepairedEntry.Q6 n) (RepairedEntry.Q7 n)) = true := by
  apply (seven_original_iff_complete _ _ _ _ _ _ _ _).mpr
  exact ⟨0,0,0,0,by decide,by decide,by decide,by decide,RepairedEntry.complete n⟩
#print axioms repaired_initial_original
end N76LiteralBridge

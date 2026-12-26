import P196.Boundaries.Seam76.LiteralBridge.RepairedOriginal
import P196.Boundaries.Seam152.CarrySeparation.RepairedUniform

namespace N76LiteralBridge
open N152CarrySeparation.TerminalPrefixProduct
open MovingWall N76CycleLift
set_option Elab.async false

/-- Every loop count gives sixteen consecutive original edge checks on the
same words. This is an initial path, with no temporal return asserted. -/
theorem repaired_sixteen_original (n : Nat) :
    ∃ Q8 Q9 Q10 Q11 Q12 Q13 Q14 Q15 Q16 : List Nat,
    (mwedgeOK 10 (localEdge 0 (RepairedEntry.Q0 n) (RepairedEntry.Q1 n)) = true ∧
      mwedgeOK 10 (localEdge 1 (RepairedEntry.Q1 n) (RepairedEntry.Q2 n)) = true ∧
      mwedgeOK 10 (localEdge 2 (RepairedEntry.Q2 n) (RepairedEntry.Q3 n)) = true ∧
      mwedgeOK 10 (localEdge 3 (RepairedEntry.Q3 n) (RepairedEntry.Q4 n)) = true ∧
      mwedgeOK 10 (localEdge 4 (RepairedEntry.Q4 n) (RepairedEntry.Q5 n)) = true ∧
      mwedgeOK 10 (localEdge 5 (RepairedEntry.Q5 n) (RepairedEntry.Q6 n)) = true ∧
      mwedgeOK 10 (localEdge 6 (RepairedEntry.Q6 n) (RepairedEntry.Q7 n)) = true ∧
      mwedgeOK 10 (localEdge 7 (RepairedEntry.Q7 n) Q8) = true) ∧
    mwedgeOK 10 (localEdge 8 Q8 Q9) = true ∧
    mwedgeOK 10 (localEdge 9 Q9 Q10) = true ∧
    mwedgeOK 10 (localEdge 10 Q10 Q11) = true ∧
    mwedgeOK 10 (localEdge 11 Q11 Q12) = true ∧
    mwedgeOK 10 (localEdge 12 Q12 Q13) = true ∧
    mwedgeOK 10 (localEdge 13 Q13 Q14) = true ∧
    mwedgeOK 10 (localEdge 14 Q14 Q15) = true ∧
    mwedgeOK 10 (localEdge 15 Q15 Q16) = true := by
  obtain ⟨Q8,Q9,Q10,Q11,Q12,Q13,Q14,Q15,Q16,h7,h8,h9,h10,h11,h12,h13,h14,h15⟩ :=
    RepairedUniform.all_nine_edges n
  obtain ⟨h0,h1,h2,h3,h4,h5,h6⟩ := repaired_initial_original n
  exact ⟨Q8,Q9,Q10,Q11,Q12,Q13,Q14,Q15,Q16,
    ⟨h0,h1,h2,h3,h4,h5,h6,(accept7_iff_original _ _).mp h7⟩,
    (accept8_iff_original _ _).mp h8,
    (accept9_iff_original _ _).mp h9,
    (accept10_iff_original _ _).mp h10,
    (accept11_iff_original _ _).mp h11,
    (accept12_iff_original _ _).mp h12,
    (accept13_iff_original _ _).mp h13,
    (accept14_iff_original _ _).mp h14,
    (accept15_iff_original _ _).mp h15⟩

#print axioms repaired_sixteen_original
end N76LiteralBridge

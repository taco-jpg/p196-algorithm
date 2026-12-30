import P196.Boundaries.Seam76.LiteralBridge.Adapter
import P196.Boundaries.Seam152.CarrySeparation.S2RenewalGate
namespace N76LiteralBridge
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open MovingWall N76CycleLift
set_option Elab.async false
/-- Transfer of the existing prefix obstruction to the original checker. -/
theorem original_s2_prefix_obstruction (Q : Nat → List Nat)
    (x : Nat) (hx : 10 ≤ x ∧ x ≤ 13) (T : List Nat)
    (hQ : Q 7 = [8,12,x] ++ T)
    (hE : ∀ t, 7 ≤ t → t < 16 →
      mwedgeOK 10 (localEdge t (Q t) (Q (t+1))) = true) : False := by
  have h7 := (accept7_iff_original (Q 7) (Q 8)).mpr (hE 7 (by decide) (by decide))
  rw [hQ] at h7
  exact S2RenewalGate.s2_prefix_no_renewal x hx T (Q 8) (Q 9) (Q 10)
    (Q 11) (Q 12) (Q 13) (Q 14) (Q 15) (Q 16) h7
    ((accept8_iff_original _ _).mpr (hE 8 (by decide) (by decide)))
    ((accept9_iff_original _ _).mpr (hE 9 (by decide) (by decide)))
    ((accept10_iff_original _ _).mpr (hE 10 (by decide) (by decide)))
    ((accept11_iff_original _ _).mpr (hE 11 (by decide) (by decide)))
    ((accept12_iff_original _ _).mpr (hE 12 (by decide) (by decide)))
    ((accept13_iff_original _ _).mpr (hE 13 (by decide) (by decide)))
    ((accept14_iff_original _ _).mpr (hE 14 (by decide) (by decide)))
    ((accept15_iff_original _ _).mpr (hE 15 (by decide) (by decide)))

#print axioms original_s2_prefix_obstruction
end N76LiteralBridge

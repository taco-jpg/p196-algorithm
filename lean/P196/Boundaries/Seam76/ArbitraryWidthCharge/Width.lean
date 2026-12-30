import P196.Boundaries.Seam76.DeterministicSuccessor.WidthControl
import P196.Boundaries.Seam76.LiteralBridge.PeriodicAdapter

namespace N76LiteralBridge.AlternatingCharge
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open Agent2Exterior PaperMod11
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 100000

/-- The exact original checker preserves seam width at every accepted edge. -/
theorem first228_width (Q : Nat → List Nat) (h : N228Construction.First228 Q)
    (t : Nat) (ht : t<228) : (Q t).length=(Q 0).length := by
  induction t with
  | zero => rfl
  | succ t ih =>
    have hn : t<228 := by omega
    have he := h t hn
    simp only [N228Construction.edge228] at he
    have hw := N76Construction.accepted_width_eq t (by omega)
      (Q (t%228)) (Q ((t+1)%228)) he
    rw [Nat.mod_eq_of_lt hn, Nat.mod_eq_of_lt ht] at hw
    exact hw.trans (ih hn)


#print axioms first228_width

end N76LiteralBridge.AlternatingCharge

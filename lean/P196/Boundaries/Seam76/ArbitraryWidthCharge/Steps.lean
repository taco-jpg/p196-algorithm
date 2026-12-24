import P196.Boundaries.Seam76.ArbitraryWidthCharge.Local
import P196.Boundaries.Seam76.ArbitraryWidthCharge.Width

namespace N76LiteralBridge.AlternatingCharge
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open Agent2Exterior PaperMod11
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 100000

/-- All228 steps retain their independent source words and actual exits. -/
theorem first228_charge_step (Q : Nat → List Nat) (h : N228Construction.First228 Q)
    (t : Nat) (ht : t<228) :
    alternatingSum (Q ((t+1)%228))%11 =
      (coefficient t*alternatingSum (Q t)+frameOffset t (Q 0).length)%11 := by
  have ha := ((literal_first228_iff_original Q).mpr h) t ht
  have hc := table_charge ⟨t%76,Nat.mod_lt _ (by decide)⟩ _ _ ha
  rw [Nat.mod_eq_of_lt ht,first228_width Q h t ht] at hc
  simpa only [coefficient,frameOffset,Nat.mod_mod] using hc


#print axioms first228_charge_step

end N76LiteralBridge.AlternatingCharge

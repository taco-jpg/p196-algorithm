import P196.Boundaries.Seam76.ArbitraryWidthCharge.Root

namespace N76LiteralBridge.AlternatingCharge
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open Agent2Exterior PaperMod11
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 100000

/-- Complete228 charge rows, for every width and both width parities.
No root charge, width18 specialization, or temporal subperiod is assumed. -/
theorem first228_charge_rows (Q : Nat → List Nat) (h : N228Construction.First228 Q)
    (t : Nat) (ht : t<228) :
    alternatingSum (Q t)%11=residue t (Q 0).length := by
  induction t with
  | zero => exact root_charge Q h
  | succ t ih =>
    have hn : t<228 := by omega
    have hs := first228_charge_step Q h t hn
    rw [Nat.mod_eq_of_lt ht] at hs
    calc alternatingSum (Q (t+1))%11 =
        (coefficient t*alternatingSum (Q t)+frameOffset t (Q 0).length)%11 := hs
      _ = (coefficient t*residue t (Q 0).length+frameOffset t (Q 0).length)%11 := by
        calc
          _ = ((coefficient t)%11*(alternatingSum (Q t)%11)%11+
              frameOffset t (Q 0).length%11)%11 := by
            rw [Int.add_emod,Int.mul_emod]
          _ = ((coefficient t)%11*residue t (Q 0).length%11+
              frameOffset t (Q 0).length%11)%11 := by rw [ih hn]
          _ = _ := by
            rw [Int.add_emod (coefficient t*residue t (Q 0).length),
              Int.mul_emod (coefficient t) (residue t (Q 0).length),residue_mod]
      _ = residue (t+1) (Q 0).length := row_transition _ _

/-- Necessary affine rows with the canonical integer quotient. -/
theorem first228_charge_affine (Q : Nat → List Nat) (h : N228Construction.First228 Q)
    (t : Nat) (ht : t<228) :
    alternatingSum (Q t)-residue t (Q 0).length-
      11*(alternatingSum (Q t)/11)=0 := by
  have hh := first228_charge_rows Q h t ht
  omega


#print axioms first228_charge_rows
#print axioms first228_charge_affine

end N76LiteralBridge.AlternatingCharge

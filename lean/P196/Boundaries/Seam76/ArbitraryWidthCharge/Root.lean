import P196.Boundaries.Seam76.ArbitraryWidthCharge.Steps
import P196.Boundaries.Seam76.ArbitraryWidthCharge.Periodic

namespace N76LiteralBridge.AlternatingCharge
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open Agent2Exterior PaperMod11
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 100000

theorem root_charge (Q : Nat → List Nat) (h : N228Construction.First228 Q) :
    alternatingSum (Q 0)%11=residue 0 (Q 0).length := by
  have h226 := first228_charge_step Q h 226 (by decide)
  have h227 := first228_charge_step Q h 227 (by decide)
  rw [show coefficient 226=0 by decide,Int.zero_mul,Int.zero_add] at h226
  rw [show coefficient 227= -2 by decide] at h227
  change alternatingSum (Q 227)%11=frameOffset 226 (Q 0).length%11 at h226
  change alternatingSum (Q 0)%11=(-2*alternatingSum (Q 227)+frameOffset 227 (Q 0).length)%11 at h227
  have hm0 : frameOffset 226 (Q 0).length=frameOffset 226 ((Q 0).length%2) := by
    simp only [frameOffset,Nat.mod_mod]
  have hm1 : frameOffset 227 (Q 0).length=frameOffset 227 ((Q 0).length%2) := by
    simp only [frameOffset,Nat.mod_mod]
  have hmr : residue 0 (Q 0).length=residue 0 ((Q 0).length%2) := by
    simp only [residue,Nat.mod_mod]
  rw [hm0] at h226
  rw [hm1] at h227
  rw [hmr]
  have hp : (Q 0).length%2=0 ∨ (Q 0).length%2=1 := by omega
  rcases hp with hp|hp
  · rw [hp,show frameOffset 226 0=4 by decide] at h226
    rw [hp,show frameOffset 227 0=8 by decide] at h227
    rw [hp,show residue 0 0=0 by decide]
    omega
  · rw [hp,show frameOffset 226 1=6 by decide] at h226
    rw [hp,show frameOffset 227 1=16 by decide] at h227
    rw [hp,show residue 0 1=4 by decide]
    omega


#print axioms root_charge

end N76LiteralBridge.AlternatingCharge

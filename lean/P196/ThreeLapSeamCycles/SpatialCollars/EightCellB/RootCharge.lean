import P196.ThreeLapSeamCycles.SpatialCollars.EightCellB.Caps
import P196.ThreeLapSeamCycles.SpatialCollars.EightCellB.RootChargeLocal

/-! The actual original228 cap predicates supply the two exact closing
edges of the verified local charge calculation. No equal-half period,
prescribed carry, supplied width, or independently chosen middle row is
introduced. Both cap rows are the genuine rows at226,227,0. -/
namespace N228SpatialEightB
open Agent2Exterior PaperMod11
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

/-- At RIGHTcut1, every exact original228 return has root charge2 for an
even free-cap width and6 for an odd width. -/
theorem rightCaps228_root_charge (R : Nat → List Nat)
    (h : RightCaps228 R 1) :
    alternatingSum (R 0)%11=4-2*paritySign (R 0).length := by
  have h0 := h 226 (by decide)
  have h1 := h 227 (by decide)
  change Accept RootChargeLocal.right226Frame
    (RootChargeLocal.right226Word++R 226)
    (RootChargeLocal.right227Word++R 227) at h0
  change Accept RootChargeLocal.right227Frame
    (RootChargeLocal.right227Word++R 227)
    (RootChargeLocal.right228Word++R 0) at h1
  exact RootChargeLocal.right_two_edge_root _ _ _ h0 h1

/-- At LEFTcut5, every exact original228 return has root charge3 for an
even free-cap width and1 for an odd width. -/
theorem leftCaps228_root_charge (P : Nat → List Nat)
    (h : LeftCaps228 P 5) :
    alternatingSum (P 0)%11=2+paritySign (P 0).length := by
  have h0 := h 226 (by decide)
  have h1 := h 227 (by decide)
  change Accept RootChargeLocal.left226Frame
    (P 226++RootChargeLocal.left226Word)
    (P 227++RootChargeLocal.left227Word) at h0
  change Accept RootChargeLocal.left227Frame
    (P 227++RootChargeLocal.left227Word)
    (P 0++RootChargeLocal.left228Word) at h1
  exact RootChargeLocal.left_two_edge_root _ _ _ h0 h1

#print axioms rightCaps228_root_charge
#print axioms leftCaps228_root_charge
end N228SpatialEightB

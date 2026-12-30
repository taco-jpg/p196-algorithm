import P196.ThreeLapSeamCycles.ClosingRootPrefixes.Prefix8_5.Phase60Bounds
import P196.ThreeLapSeamCycles.ClosingRootPrefixes.Prefix8_5.Phase61Sources

namespace N228ClosingPrefix85
open N152CarrySeparation NeutralRunInverse TerminalPrefixProduct
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge.RenewalPrefixBarrier
set_option Elab.async false
set_option maxHeartbeats 4000000

/-- Consecutive actual phase60 and61 edges exclude the phase62 pairs6,4
and6,6. The intermediate source is the same physical word in both edges. -/
theorem phases60_61_no_prefix6_four_or_six
    (P R T : List Nat) (y : Nat) (hy : y=4 ∨ y=6)
    (h60 : Accept closing60 P R)
    (h61 : Accept closing61 R (6::y::T)) : False := by
  rcases hy with rfl|rfl
  · obtain ⟨F,bF,hR,hcarry⟩ := phase61_prefix64_preimage R T h61
    have ht : Accept closing60 P (13::1::F) := by simpa only [hR] using h60
    have hb := phase60_prefix13_second_lower P F 1 ht
    omega
  · obtain ⟨F,bF,hR,hcarry⟩ := phase61_prefix66_preimage R T h61
    have ht : Accept closing60 P (13::2::F) := by simpa only [hR] using h60
    have hb := phase60_prefix13_second_lower P F 2 ht
    omega

/-- Neither pair6,4 nor6,6 can occur at phase62 of any independent
original lap. No leading-pair or word-width assumption is needed. -/
theorem first228_no_phase62_prefix64_or66
    (Q : Nat → List Nat) (h : N228Construction.First228 Q)
    (k : Fin 3) (T : List Nat) (y : Nat) (hy : y=4 ∨ y=6)
    (h62 : Q ((76*k.val+214)%228)=6::y::T) : False := by
  obtain ⟨F,bF,hcases⟩ := first228_phase62_six_pair_preimages Q h k T y hy h62
  rcases hcases with ⟨hy4,hsource,hcarry⟩ | ⟨hy6,hsource,hcarry⟩
  · have hb := first228_phase61_head13_second_lower Q h k F 1 hsource
    omega
  · have hb := first228_phase61_head13_second_lower Q h k F 2 hsource
    omega

#print axioms phases60_61_no_prefix6_four_or_six
#print axioms first228_no_phase62_prefix64_or66
end N228ClosingPrefix85

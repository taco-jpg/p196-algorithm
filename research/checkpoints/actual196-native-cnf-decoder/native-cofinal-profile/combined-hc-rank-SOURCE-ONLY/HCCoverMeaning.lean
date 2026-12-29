import HCCoverData
import HCGraphHExact
import HCGraphCExact
namespace Agent104.DFASafety.NativeCNF.Reverse.Renewal.Preimage.Head12Data
open Agent107.FoldedDFA Agent107.FoldedDFA.Encoding Agent107.FoldedTransducer
open NativeVendor Fusion196.Forward FinitePrefixCertificate ProductTest TerminalGraph
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 40000
theorem hc_cover_gate_sound (a : Fin 223) (h : Fin 29) (c : Fin 145) (z : Fin 11)
    (hg : HCCoverGate a h c) (he : HCEligible a h c z) (ha : allowed compact (a,z)=true) :
    (∃ b, CofinalBetween hcProfile fullProfile (hcPack a h c,z) b ∧ hcRankH b<hcMinRank (hcPack a h c,z)) ∨
    (∃ b, CofinalBetween hcProfile center2Profile (hcPack a h c,z) b ∧ hcRankC b<hcMinRank (hcPack a h c,z)) := by
  have hb := hc_required_bit a h c z he ha
  rcases hg with h0|⟨hh,hc,hm⟩
  · rw [h0] at hb; simp at hb
  · have ht := congrArg (fun n : Nat => n.testBit z.val) hm
    change (hcRequiredMask a h c &&& hcCoveredMask a h c).testBit z.val=(hcRequiredMask a h c).testBit z.val at ht
    rw [Nat.testBit_and,hb] at ht
    have hcov : (hcCoveredMask a h c).testBit z.val=true := by simpa using ht
    rw [hcCoveredMask,Nat.testBit_or,Bool.or_eq_true] at hcov
    rcases hcov with hx|hx
    · obtain ⟨i,hi,hm⟩ := (hcMaskUnion_mem hcGraphHMask (hcChoiceH a h c) z.val).1 hx
      have hs : (hcGraphHNode i).2.1=hcPack a h c := of_decide_eq_true ((List.all_eq_true.mp hh) i hi)
      have H := hcGraphH_mask_sound i z hm
      rw [hs] at H
      exact Or.inl H
    · obtain ⟨i,hi,hm⟩ := (hcMaskUnion_mem hcGraphCMask (hcChoiceC a h c) z.val).1 hx
      have hs : (hcGraphCNode i).2.1=hcPack a h c := of_decide_eq_true ((List.all_eq_true.mp hc) i hi)
      have H := hcGraphC_mask_sound i z hm
      rw [hs] at H
      exact Or.inr H

#print axioms hc_cover_gate_sound
end Agent104.DFASafety.NativeCNF.Reverse.Renewal.Preimage.Head12Data

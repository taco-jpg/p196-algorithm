import HCParityPhaseDenseFinal
import HCParitySupportHAll
import HCParitySupportCAll
import HCParityReplacementAll
import HCParityQuietAll
import HCParityRiskAll
import HCParityResidueFinal
namespace Agent104.DFASafety.NativeCNF.Reverse.Renewal.Preimage.Head12Data
open Agent107.FoldedDFA Agent107.FoldedDFA.Encoding Agent107.FoldedTransducer
open NativeVendor Fusion196.Forward FinitePrefixCertificate ProductTest TerminalGraph
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 40000
set_option maxHeartbeats 5000000

/-- All concrete sparse parity-density certificate obligations. This
    result depends on every disjoint original arc, raw phase metadata,
    rank override, old-mask support and exact replacement-row gate. -/
theorem hc_parity_cover_checked : HCParityCover := by
  apply parity_support_cover hc_phaseH_full_dense hc_phaseC_full_dense hcParityreplacementAll
    (fun i r => (hcParitysupporthAll i r).1) hcParitysupportcAll
  intro i z r hb
  exact hc_compat_gate_sound i z r hcParityQuietAll
    (hc_H_select_sound i r hcParityRiskAll (hcParitysupporthAll i r).2) hb

/-- Any finite length modulus may augment the fixed exact semantic HC
    observer, but still cannot certify the original 196 seed. This is a
    restricted observer-family obstruction, not unrestricted no DFA. -/
theorem no_original_eventual_hc_modulus_profile {J : Nat} (M : DFA J) (B p : Nat) (hp : 0<p)
    (hobs : ∀ u v : Word, B≤u.pairs.length → B≤v.pairs.length →
      compact.run compact.start u.pairs=compact.run compact.start v.pairs →
      HeadResidual obs1 u.pairs v.pairs → HeadResidual centerObs2 u.pairs v.pairs →
      OutputTerminalResidual u.pairs v.pairs → u.center=v.center →
      u.pairs.length%p=v.pairs.length%p → (M.accepts u ↔ M.accepts v)) :
    Closed M → Safe M → ¬ M.accepts ⟨[7],some 18⟩ :=
  no_original_hc_parity_dense_residue_profile M B p hp hc_parity_cover_checked hobs

#print axioms hc_parity_cover_checked
#print axioms no_original_eventual_hc_modulus_profile
end Agent104.DFASafety.NativeCNF.Reverse.Renewal.Preimage.Head12Data

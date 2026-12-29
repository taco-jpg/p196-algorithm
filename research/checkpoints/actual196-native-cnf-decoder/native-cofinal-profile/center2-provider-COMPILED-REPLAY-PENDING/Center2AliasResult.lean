import Center2Exact
import Center2RawAlias
namespace Agent104.DFASafety.NativeCNF.Reverse.Renewal.Preimage.Head12Data
open Agent107.FoldedDFA Agent107.FoldedDFA.Encoding Agent107.FoldedTransducer
open NativeVendor Fusion196.Forward FinitePrefixCertificate ProductTest TerminalGraph
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 4000000

theorem center2_alias_profile : c2Min.run c2Min.start [5,13]=c2Min.run c2Min.start [6,13] := by decide +kernel

theorem center2_residual_equiv (xs ys : List Nat) :
    HeadResidual centerObs2 xs ys ↔ HeadResidual center2RawObs xs ys := by
  constructor
  · intro H tail c z
    rw [center2_raw_exact,center2_raw_exact,←c2_exact ⟨xs++tail,c⟩ z,←c2_exact ⟨ys++tail,c⟩ z]
    exact H tail c z
  · intro H tail c z
    rw [c2_exact,c2_exact,←center2_raw_exact ⟨xs++tail,c⟩ z,←center2_raw_exact ⟨ys++tail,c⟩ z]
    exact H tail c z

theorem no_center2_profile_repair {J : Nat} (M : DFA J)
    (hobs : ∀ u v : Word, compact.run compact.start u.pairs=compact.run compact.start v.pairs →
      HeadResidual centerObs2 u.pairs v.pairs → u.center=v.center → (M.accepts u ↔ M.accepts v)) : checkSparseRepair M=false := by
  apply no_center2_raw_profile_repair M
  intro u v he hr hc
  exact hobs u v he ((center2_residual_equiv u.pairs v.pairs).2 hr) hc

theorem no_original_center2_profile {J : Nat} (M : DFA J)
    (hobs : ∀ u v : Word, compact.run compact.start u.pairs=compact.run compact.start v.pairs →
      HeadResidual centerObs2 u.pairs v.pairs → u.center=v.center → (M.accepts u ↔ M.accepts v)) :
    Closed M → Safe M → ¬M.accepts ⟨[7],some 18⟩ := by
  apply no_original_center2_raw_profile M
  intro u v he hr hc
  exact hobs u v he ((center2_residual_equiv u.pairs v.pairs).2 hr) hc

#print axioms center2_alias_profile
#print axioms center2_residual_equiv
#print axioms no_center2_profile_repair
#print axioms no_original_center2_profile
end Agent104.DFASafety.NativeCNF.Reverse.Renewal.Preimage.Head12Data

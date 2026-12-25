import P196.UniformCapLeftTailDynamics.RootEightPhaseTenFourteenPhysical
import P196.UniformCapLeftTailDynamics.DomainCertificate

/-! The accepted phase12 domain fixes the true outlet of the shared
phase11 prefix. The earlier full physical maps are reused unchanged. -/
namespace UniformCapLeftTailDynamics
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N76UniformCapGluing N76UniformCapAccounting N76LiteralBridge
open N76UniformLeftTemporal N76UniformLeftTailTemporal
open PhaseTenFourteenPrefix
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

theorem returning_phase10_five_or_fourteen_twelve_ports
    (Q : Nat → List Nat) (h : ReturningLeftCap 0 Q)
    (R : List Nat) (z : Nat) (hz : z=5 ∨ z=14)
    (hrow10 : Q 10=R++[z,14]) :
    let S := phase10Prefix R z
    bounded R ∧ Q 11=S++[10] ∧ bounded S ∧
      exitCarry S 1=1 ∧ exitCarry S.reverse 1=1 ∧
      Q 12=N152CarrySeparation.NeutralRunInverse.aligned S 1 1++[2] := by
  let S := phase10Prefix R z
  have hnext := returning_phase10_five_or_fourteen_prefix Q h R z hz hrow10
  rcases hnext with ⟨hRb,hrow11,hSb,hSr,hrow12⟩
  change Q 11=S++[10] at hrow11
  change bounded S at hSb
  change exitCarry S.reverse 1=1 at hSr
  change Q 12=N152CarrySeparation.NeutralRunInverse.aligned S 1 1++
    [1+exitCarry S 1] at hrow12
  have hc : exitCarry S 1≤1 := exit_bound S 1 (by decide) hSb
  have hx12 : tail0 (Q 12)=1+exitCarry S 1 := by
    rw [hrow12]
    simp only [tail0,List.getLastD_concat]
  have hd12 := UniformCapLeftTailDomains.returning_left_domain
    (⟨0,by decide⟩ : Fin 2) Q h (⟨12,by decide⟩ : Fin 228)
  change tail0 (Q 12)∈UniformCapLeftTailDomains.admissibleLast 0 12 at hd12
  have hD12 : UniformCapLeftTailDomains.admissibleLast 0 12=[2,11] := by
    decide +kernel
  rw [hD12] at hd12
  simp only [List.mem_cons,List.mem_nil_iff,or_false] at hd12
  have hc1 : exitCarry S 1=1 := by omega
  rw [hc1] at hrow12
  change Q 12=N152CarrySeparation.NeutralRunInverse.aligned S 1 1++[2]
    at hrow12
  exact ⟨hRb,hrow11,hSb,hc1,hSr,hrow12⟩

#print axioms returning_phase10_five_or_fourteen_twelve_ports
end UniformCapLeftTailDynamics

import P196.UniformCapLeftTailDynamics.RootEightPhaseTenTwoSevenSource
import P196.UniformCapLeftTailDynamics.RootEightPhaseTenEarlyTwoBranches

/-! The remaining head10 branch recovers one complete original source,
while preserving the existing common witness and every later trace. -/
namespace UniformCapLeftTailDynamics
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N76UniformCapGluing N76UniformCapAccounting N76LiteralBridge
open PhaseTenFourteenPrefix PhaseTwelvePrefix PhaseTenTwoSevenSource
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 5000000

abbrev PhaseTenTwoSevenCompleteSourceTrace
    (Q : Nat → List Nat) (R : List Nat) (z : Nat) (A T : List Nat) : Prop :=
  bounded A ∧ A≠[] ∧ R=3::9::A ∧
    exitCarry A.reverse ((z+1)/10)=1 ∧
    bounded T ∧ T≠[] ∧ T.headD 0≤9 ∧
    exitCarry T 1=1 ∧ exitCarry T.reverse 1=0 ∧ T=zeroShift A z ∧
    Q 11=(9::13::T)++[10] ∧
    Q 12=(0::7::N152CarrySeparation.NeutralRunInverse.aligned T 1 1)++[2]

/-- Select B once. In its remaining head10 arm the same R begins3,9,
the residual source is nonempty, and the same complete shifted T has
forward inlet1 outlet1 and reverse inlet1 outlet0. -/
theorem returning_phase10_two_early_branch_complete_sources
    (Q : Nat → List Nat) (h : ReturningLeftCap 0 Q)
    (R : List Nat) (z : Nat) (hz : z=5 ∨ z=14)
    (hrow10 : Q 10=R++[z,14]) :
    let V := phase12Prefix
      (N152CarrySeparation.NeutralRunInverse.aligned (phase10Prefix R z) 1 1)
    ∃ B, PhaseTenEarlyTwoBranchTrace Q V B ∧
      (B.headD 0=10 → ∃ A T, PhaseTenTwoSevenCompleteSourceTrace Q R z A T) := by
  let S := phase10Prefix R z
  let U := N152CarrySeparation.NeutralRunInverse.aligned S 1 1
  let V := phase12Prefix U
  obtain ⟨B,htrace⟩ := returning_phase10_two_early_branch_states Q h R z hz hrow10
  refine ⟨B,htrace,?_⟩
  intro hB10
  have ht := htrace
  rcases ht with ⟨hbase,_,_,hearly,_⟩
  obtain ⟨hR,h11,hS,hSf,hSr,h12,hU,h13,_⟩ :=
    returning_phase10_two_sided_prefix Q h R z hz hrow10
  have hrow12 : Q 12=U++[2] := h12
  obtain ⟨h2,h7⟩ := returning_phase10_head_ten_two_seven
    Q h R z hz hrow10 U B hrow12 hbase hB10 hearly
  have hv2 : V.headD 0=2 := by simpa only [h13] using h2
  have hv7 : V.tail.headD 0=7 := by simpa only [h13] using h7
  obtain ⟨A,T,hA,hRword,hAr,hT,hTne,hThead,hTr,hTimage,hSfull,hUfull⟩ :=
    phase10_two_seven_complete_source R S U V z hz hR hS hU
      rfl rfl rfl hSr hv2 hv7
  change phase10Prefix R z=9::13::T at hSfull
  change N152CarrySeparation.NeutralRunInverse.aligned (phase10Prefix R z) 1 1=
    0::7::N152CarrySeparation.NeutralRunInverse.aligned T 1 1 at hUfull
  have hTf : exitCarry T 1=1 := by
    simpa only [hSfull,exitCarry,Nat.reduceAdd,Nat.reduceDiv] using hSf
  have hAne : A≠[] := by
    intro hnil
    have hf := hTf
    rw [hTimage,hnil] at hf
    rcases hz with rfl|rfl <;> simp [zeroShift,digits,exitCarry] at hf
  have hrow11 : Q 11=(9::13::T)++[10] := by
    simpa only [hSfull] using h11
  have hrow12full : Q 12=
      (0::7::N152CarrySeparation.NeutralRunInverse.aligned T 1 1)++[2] := by
    simpa only [hUfull] using h12
  exact ⟨A,T,hA,hAne,hRword,hAr,hT,hTne,hThead,hTf,hTr,hTimage,hrow11,hrow12full⟩

#print axioms returning_phase10_two_early_branch_complete_sources
end UniformCapLeftTailDynamics

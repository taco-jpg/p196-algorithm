import P196.UniformCapLeftTailDynamics.RootEightPhaseTenTwoEightExclusion
import P196.UniformCapLeftTailDynamics.RootEightPhaseFifteenHeadTwelveSecondPhysical

/-! Apply the full earlier-word obstruction to the same original
returning cap and the same phase15 witness B. No witness is replaced. -/
namespace UniformCapLeftTailDynamics
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N76UniformCapGluing N76UniformCapAccounting N76LiteralBridge
open PhaseTenFourteenPrefix PhaseTwelvePrefix PhaseFifteenNineteenHead
open PhaseFourteenHeadTwelveSecond PhaseTenTwoEightExclusion
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

theorem returning_phase10_two_eight_guard_rejected
    (Q : Nat → List Nat) (h : ReturningLeftCap 0 Q)
    (R : List Nat) (z : Nat) (hz : z=5 ∨ z=14)
    (hrow10 : Q 10=R++[z,14])
    (hhead13 : (Q 13).headD 0=2)
    (hsecond13 : (Q 13).tail.headD 0=8)
    (hguard13 : exitCarry (Q 13).tail.tail.reverse 0=1) : False := by
  obtain ⟨hR,h11,hS,hSf,hSr,h12,hU,h13,hV,hVf,hVr,h14,hends,hSne,hSEnds⟩ :=
    returning_phase10_two_sided_prefix Q h R z hz hrow10
  let S := phase10Prefix R z
  let U := N152CarrySeparation.NeutralRunInverse.aligned S 1 1
  let V := phase12Prefix U
  have hhead : V.headD 0=2 := by
    simpa only [h13,S,U,V] using hhead13
  have hsecond : V.tail.headD 0=8 := by
    simpa only [h13,S,U,V] using hsecond13
  have hguard : exitCarry V.tail.tail.reverse 0=1 := by
    simpa only [h13,S,U,V] using hguard13
  exact phase10_twelve_two_eight_rejected R S U V z hz
    hR hS hU hV rfl rfl rfl hSr hhead hsecond hguard

/-- In the B.head12 and phase13 head2 branch, the second cell is4.
The original full trace and its paired second-cell restriction remain. -/
theorem returning_phase10_head_twelve_two_second_four
    (Q : Nat → List Nat) (h : ReturningLeftCap 0 Q)
    (R : List Nat) (z : Nat) (hz : z=5 ∨ z=14)
    (hrow10 : Q 10=R++[z,14])
    (V B : List Nat) (hrow13 : Q 13=V)
    (hrow14 : Q 14=N152CarrySeparation.NeutralRunInverse.aligned V 0 0)
    (htrace : PhaseFifteenNineteenHeadTrace Q V B)
    (hB12 : B.headD 0=12) (hhead13 : (Q 13).headD 0=2) :
    PhaseFifteenNineteenHeadTrace Q V B ∧
      PhaseFifteenHeadTwelveSecond Q V ∧ (Q 13).tail.headD 0=4 := by
  obtain ⟨_,hearly⟩ := returning_phase15_head_twelve_second
    Q h V B hrow13 hrow14 htrace hB12
  refine ⟨htrace,hearly,?_⟩
  have hvhead : V.headD 0=2 := by
    simpa only [hrow13] using hhead13
  rcases hearly.2 with ⟨_,hv4,_,_,_,_⟩|⟨_,hv8,hc1,_,_,_⟩|
    ⟨hv6,_,_,_,_,_⟩|⟨hv6,_,_,_,_,_⟩
  · simpa only [hrow13] using hv4
  · have hsecond13 : (Q 13).tail.headD 0=8 := by
      simpa only [hrow13] using hv8
    have hguard13 : exitCarry (Q 13).tail.tail.reverse 0=1 := by
      simpa only [hrow13] using hc1
    exact False.elim (returning_phase10_two_eight_guard_rejected
      Q h R z hz hrow10 hhead13 hsecond13 hguard13)
  · exact False.elim ((by decide : (2:Nat)≠6) (hvhead.symm.trans hv6))
  · exact False.elim ((by decide : (2:Nat)≠6) (hvhead.symm.trans hv6))

#print axioms returning_phase10_two_eight_guard_rejected
#print axioms returning_phase10_head_twelve_two_second_four
end UniformCapLeftTailDynamics

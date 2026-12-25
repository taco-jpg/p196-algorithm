import P196.UniformCapLeftTailDynamics.RootEightPhaseTenTwoThreeExclusion
import P196.UniformCapLeftTailDynamics.RootEightPhaseFifteenHeadTenSecondPhysical
import Lean.PrivateName

/-! The full phase10 image excludes phase13 prefix 2,3 for the same
phase15-head10 witness, retaining all complete words and terminal16. -/
namespace UniformCapLeftTailDynamics.PhaseTenTwoThreeExclusion
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N76UniformCapGluing N76UniformCapAccounting N76LiteralBridge
open PhaseTenFourteenPrefix PhaseTwelvePrefix PhaseFourteenPrefix
open PhaseFifteenNineteenHead PhaseFourteenHeadTenSecond
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 5000000

-- Reuse the exact existing head10 reverse-tail implication.
macro "ffba_two3physical_head_ten_reverse_zero" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore
    `P196.UniformCapLeftTailDynamics.RootEightPhaseFifteenHeadTenSecondPhysical
    `UniformCapLeftTailDynamics.head_ten_reverse_zero))

private theorem head_ten_reverse_zero (a e c x b : Nat)
    (hs : PhaseFifteenNineteenHeadState a e c x b) (hx : x=10) : b=0 := by
  exact ffba_two3physical_head_ten_reverse_zero a e c x b hs hx

/-- The actual head10 witness cannot have the earlier head2/second3
prefix when the complete phase10 terminal is five or fourteen. -/
theorem returning_phase10_head_ten_two_three_rejected
    (Q : Nat → List Nat) (h : ReturningLeftCap 0 Q)
    (R : List Nat) (z : Nat) (hz : z=5 ∨ z=14)
    (hrow10 : Q 10=R++[z,14])
    (V B : List Nat) (hrow13 : Q 13=V)
    (hrow14 : Q 14=N152CarrySeparation.NeutralRunInverse.aligned V 0 0)
    (htrace : PhaseFifteenNineteenHeadTrace Q V B)
    (hB10 : B.headD 0=10)
    (hhead13 : (Q 13).headD 0=2)
    (hsecond13 : (Q 13).tail.headD 0=3) : False := by
  let S := phase10Prefix R z
  let U := N152CarrySeparation.NeutralRunInverse.aligned S 1 1
  obtain ⟨hR,h11,hS,hSf,hSr,h12,hU,h13,hVp,hVf,hVr,_,hends,_,_⟩ :=
    returning_phase10_two_sided_prefix Q h R z hz hrow10
  have hVform : V=phase12Prefix U := hrow13.symm.trans h13
  have hV : bounded V := by
    rw [hVform]
    exact hVp
  have hv2 : V.headD 0=2 := by
    simpa only [hrow13] using hhead13
  have hv3 : V.tail.headD 0=3 := by
    simpa only [hrow13] using hsecond13
  obtain ⟨_,hearly⟩ := returning_phase15_head_ten_second
    Q h V B hrow13 hrow14 htrace hB10
  have htail0 : exitCarry V.tail.tail.reverse 0=0 := by
    rcases hearly.2 with ⟨_,_,hc,_,_,_⟩|⟨_,hs,_,_,_,_⟩|
      ⟨hh,_,_,_,_,_⟩|⟨hh,_,_,_,_,_⟩
    · exact hc
    · exact False.elim ((by decide : (3:Nat)≠7) (hv3.symm.trans hs))
    · exact False.elim ((by decide : (2:Nat)≠6) (hv2.symm.trans hh))
    · exact False.elim ((by decide : (2:Nat)≠6) (hv2.symm.trans hh))
  have ht := htrace
  rcases ht with ⟨he14,h16,_,hstate,_⟩
  rcases he14 with ⟨_,_,_,hmap14,_,_⟩
  rcases h16 with ⟨_,_,hrow15,_⟩
  have hBtail : exitCarry B.tail.reverse 1=0 :=
    head_ten_reverse_zero _ _ _ _ _ hstate hB10
  have h14 := h 14 (by decide)
  change Accept (leftFrame (tableFrame 14) 0 8 16)
    (Q 14++[8,8]) (Q 15++[16,16]) at h14
  have hW : bounded (Q 14) := by
    intro x hx
    exact h14.1 x (List.mem_append_left _ hx)
  have hmap : phase14Prefix (Q 14)=(11::B)++[16] := by
    simpa only [hrow14,hrow15] using hmap14
  exact phase10_twelve_two_three_rejected R S U V (Q 14) B z hz
    hR hS hU hV hW rfl rfl hVform hSr hv2 hv3 htail0 hrow14 hBtail hmap

#print axioms returning_phase10_head_ten_two_three_rejected
end UniformCapLeftTailDynamics.PhaseTenTwoThreeExclusion

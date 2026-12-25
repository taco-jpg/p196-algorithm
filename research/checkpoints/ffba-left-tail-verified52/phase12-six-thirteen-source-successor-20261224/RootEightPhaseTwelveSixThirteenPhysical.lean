import P196.UniformCapLeftTailDynamics.RootEightPhaseTwelveSixThirteenExclusion
import P196.UniformCapLeftTailDynamics.RootEightPhaseFifteenHeadTenSecondPhysical
import Lean.PrivateName

/-! Eliminate the same phase15-head10 witness's phase13 prefix 6,13.
The original phase12 row, phase14 terminal, and B-tail guard are retained. -/
namespace UniformCapLeftTailDynamics.PhaseTwelveSixThirteenExclusion
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N76UniformCapGluing N76UniformCapAccounting N76LiteralBridge
open PhaseTwelvePrefix PhaseFourteenPrefix PhaseFifteenNineteenHead
open PhaseFourteenHeadTenSecond
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

-- Reuse the exact existing head10 reverse-tail implication.
macro "ffba_six13_head_ten_reverse_zero" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore
    `P196.UniformCapLeftTailDynamics.RootEightPhaseFifteenHeadTenSecondPhysical
    `UniformCapLeftTailDynamics.head_ten_reverse_zero))

private theorem head_ten_reverse_zero (a e c x b : Nat)
    (hs : PhaseFifteenNineteenHeadState a e c x b) (hx : x=10) : b=0 := by
  exact ffba_six13_head_ten_reverse_zero a e c x b hs hx

/-- The same phase12 row and same B cannot have phase13 head6/second13
in the phase15 head10 branch. No phase10 or width assumption is added. -/
theorem returning_phase12_head_ten_six_thirteen_rejected
    (Q : Nat → List Nat) (h : ReturningLeftCap 0 Q)
    (P B : List Nat) (hrow12 : Q 12=P++[2])
    (htrace : PhaseFifteenNineteenHeadTrace Q (phase12Prefix P) B)
    (hB10 : B.headD 0=10)
    (hhead13 : (Q 13).headD 0=6)
    (hsecond13 : (Q 13).tail.headD 0=13) : False := by
  let V := phase12Prefix P
  obtain ⟨hP,hrow13,hV,hVf,hVr,hrow14⟩ :=
    returning_phase12_two_fourteen_prefix Q h P hrow12
  have hv6 : V.headD 0=6 := by
    simpa only [hrow13,V] using hhead13
  have hv13 : V.tail.headD 0=13 := by
    simpa only [hrow13,V] using hsecond13
  obtain ⟨_,hearly⟩ := returning_phase15_head_ten_second
    Q h V B hrow13 hrow14 htrace hB10
  have htail0 : exitCarry V.tail.tail.reverse 0=0 := by
    rcases hearly.2 with ⟨hh,_,_,_,_,_⟩|⟨hh,_,_,_,_,_⟩|
      ⟨_,_,hc,_,_,_⟩|⟨_,hs,_,_,_,_⟩
    · exact False.elim ((by decide : (6:Nat)≠2) (hv6.symm.trans hh))
    · exact False.elim ((by decide : (6:Nat)≠2) (hv6.symm.trans hh))
    · exact hc
    · exact False.elim ((by decide : (13:Nat)≠17) (hv13.symm.trans hs))
  have ht := htrace
  rcases ht with ⟨hends,h16,_,hstate,_⟩
  rcases hends with ⟨_,_,_,hmap14,_,_⟩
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
  have hlower := (phase12_six_thirteen_third_lower P V hP rfl hv6 hv13).2
  have hupper := phase14_six_thirteen_third_upper V (Q 14) B
    hV hW hv6 hv13 htail0 hrow14 hBtail hmap
  omega

#print axioms returning_phase12_head_ten_six_thirteen_rejected
end UniformCapLeftTailDynamics.PhaseTwelveSixThirteenExclusion

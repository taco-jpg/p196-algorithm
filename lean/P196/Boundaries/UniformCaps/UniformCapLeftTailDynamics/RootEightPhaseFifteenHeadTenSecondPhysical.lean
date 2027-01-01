import P196.Boundaries.UniformCaps.UniformCapLeftTailDynamics.RootEightPhaseFourteenHeadTenSecond
import P196.Boundaries.UniformCaps.UniformCapLeftTailDynamics.RootEightPhaseFifteenHeadFourteenExclusion

/-! Physical head10 second-cell restriction on the original returning
left cap. The existential B and every earlier trace remain unchanged. -/
namespace UniformCapLeftTailDynamics
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N76UniformCapGluing N76UniformCapAccounting N76LiteralBridge
open PhaseTwelvePrefix PhaseFourteenPrefix PhaseFifteenNineteenHead
open PhaseFourteenHeadTenSecond
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

private theorem head_ten_reverse_zero (a e c x b : Nat)
    (hs : PhaseFifteenNineteenHeadState a e c x b) (hx : x=10) : b=0 := by
  simp only [PhaseFifteenNineteenHeadState,List.mem_cons,List.not_mem_nil,
    or_false,Prod.mk.injEq] at hs
  rcases hs with ⟨_,_,_,h9,_⟩|⟨_,_,_,h12,_⟩|⟨_,_,_,_,hb⟩|
    ⟨_,_,_,h14,_⟩|⟨_,_,_,h12,_⟩ <;> omega

abbrev PhaseFifteenHeadTenSecond (Q : Nat → List Nat) (V : List Nat) : Prop :=
  V.tail.tail≠[] ∧
    HeadTenSecondState (V.headD 0) (V.tail.headD 0)
      (exitCarry V.tail.tail.reverse 0) ((Q 14).headD 0)
      ((Q 14).tail.headD 0) (exitCarry (Q 14).tail.reverse 0)

theorem returning_phase15_head_ten_second
    (Q : Nat → List Nat) (h : ReturningLeftCap 0 Q)
    (V B : List Nat) (hrow13 : Q 13=V)
    (hrow14 : Q 14=N152CarrySeparation.NeutralRunInverse.aligned V 0 0)
    (htrace : PhaseFifteenNineteenHeadTrace Q V B)
    (hB10 : B.headD 0=10) :
    PhaseFifteenNineteenHeadTrace Q V B ∧ PhaseFifteenHeadTenSecond Q V := by
  have ht := htrace
  rcases ht with ⟨hends,h16,_,hstate,_⟩
  rcases hends with ⟨_,hhead,_,hmap14,_,_⟩
  rcases h16 with ⟨_,_,hrow15,_⟩
  have hBtail : exitCarry B.tail.reverse 1=0 :=
    head_ten_reverse_zero _ _ _ _ _ hstate hB10
  have h13 := h 13 (by decide)
  change Accept (leftFrame (tableFrame 13) 0 4 8)
    (Q 13++[4,4]) (Q 14++[8,8]) at h13
  have hV : bounded V := by
    intro x hx
    apply h13.1 x
    rw [hrow13]
    exact List.mem_append_left _ hx
  have h14 := h 14 (by decide)
  change Accept (leftFrame (tableFrame 14) 0 8 16)
    (Q 14++[8,8]) (Q 15++[16,16]) at h14
  have hU : bounded (Q 14) := by
    intro x hx
    exact h14.1 x (List.mem_append_left _ hx)
  have hmap : phase14Prefix (Q 14)=(11::B)++[16] := by
    simpa only [hrow14,hrow15] using hmap14
  exact ⟨htrace,phase14_head_ten_second_states V (Q 14) B hV hU hhead
    hrow14 hB10 hBtail hmap⟩

/-- Preserve the same B, full trace, and head14 exclusion, adding only
the necessary second-cell constraint in its remaining head10 case. -/
theorem returning_phase12_two_head_ten_second
    (Q : Nat → List Nat) (h : ReturningLeftCap 0 Q)
    (P : List Nat) (hrow12 : Q 12=P++[2]) :
    let V := phase12Prefix P
    ∃ B, PhaseFifteenNineteenHeadTrace Q V B ∧ B.headD 0≠14 ∧
      (B.headD 0=10 → PhaseFifteenHeadTenSecond Q V) := by
  obtain ⟨B,htrace,hnot14⟩ := returning_phase12_two_head_fourteen_excluded
    Q h P hrow12
  obtain ⟨_,hrow13,_,_,_,hrow14⟩ :=
    returning_phase12_two_fourteen_prefix Q h P hrow12
  refine ⟨B,htrace,hnot14,?_⟩
  intro hB10
  exact (returning_phase15_head_ten_second Q h (phase12Prefix P) B
    hrow13 hrow14 htrace hB10).2

#print axioms returning_phase15_head_ten_second
#print axioms returning_phase12_two_head_ten_second
end UniformCapLeftTailDynamics

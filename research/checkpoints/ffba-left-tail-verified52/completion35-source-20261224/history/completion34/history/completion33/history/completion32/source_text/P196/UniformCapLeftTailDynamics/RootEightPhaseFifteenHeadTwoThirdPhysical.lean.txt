import P196.UniformCapLeftTailDynamics.RootEightPhaseFourteenHeadTwoThird
import P196.UniformCapLeftTailDynamics.RootEightPhaseFifteenTwelveOneSecondPhysical

/-! Transport the head2 third-cell restriction through the same original
phase15 witness. Both other early branches and all later traces remain
available; the new implication applies only to B.head12 and Q13.head2. -/
namespace UniformCapLeftTailDynamics
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N76UniformCapGluing N76UniformCapAccounting N76LiteralBridge
open PhaseTwelvePrefix PhaseFourteenPrefix PhaseFifteenNineteenHead
open PhaseFourteenHeadTwelveSecond PhaseFourteenHeadTwoThird
open PhaseFifteenTwelveOneSecond
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

abbrev PhaseFifteenHeadTwoThirdTrace (Q : Nat → List Nat) (B : List Nat) : Prop :=
  HeadTwoThirdState ((Q 13).tail.headD 0) ((Q 13).tail.tail.headD 0)
    (exitCarry (Q 13).tail.tail.tail.reverse 0) ((Q 14).tail.tail.headD 0)
    (exitCarry (Q 14).tail.tail.reverse 0) (B.tail.headD 0)

private theorem source_second_domain (x c r e g a : Nat)
    (h : TwelveOneSourceSecondState x c r e g a) :
    x∈[9,10,14,15] := by
  simp only [TwelveOneSourceSecondState,List.mem_cons,List.not_mem_nil,
    or_false,Prod.mk.injEq] at h
  rcases h with ⟨rfl,_,_,_,_,_⟩|⟨rfl,_,_,_,_,_⟩|
    ⟨rfl,_,_,_,_,_⟩|⟨rfl,_,_,_,_,_⟩|⟨rfl,_,_,_,_,_⟩|
    ⟨rfl,_,_,_,_,_⟩|⟨rfl,_,_,_,_,_⟩ <;> decide

theorem returning_phase15_twelve_one_head_two_third
    (Q : Nat → List Nat) (h : ReturningLeftCap 0 Q)
    (V B : List Nat) (hrow13 : Q 13=V)
    (hrow14 : Q 14=N152CarrySeparation.NeutralRunInverse.aligned V 0 0)
    (htrace : PhaseFifteenNineteenHeadTrace Q V B)
    (hB12 : B.headD 0=12)
    (hearly : PhaseFifteenHeadTwelveSecond Q V)
    (hlater : PhaseFifteenTwelveOneSecondTrace Q B)
    (hhead : (Q 13).headD 0=2) :
    PhaseFifteenNineteenHeadTrace Q V B ∧
      PhaseFifteenTwelveOneSecondTrace Q B ∧
      PhaseFifteenHeadTwoThirdTrace Q B := by
  refine ⟨htrace,hlater,?_⟩
  have hvhead : V.headD 0=2 := by simpa only [hrow13] using hhead
  have hstart :
      (V.tail.headD 0=4 ∧ exitCarry V.tail.tail.reverse 0=0) ∨
      (V.tail.headD 0=8 ∧ exitCarry V.tail.tail.reverse 0=1) := by
    rcases hearly.2 with ⟨_,hv,hc,_,_,_⟩|⟨_,hv,hc,_,_,_⟩|
      ⟨h6,_,_,_,_,_⟩|⟨h6,_,_,_,_,_⟩
    · exact Or.inl ⟨hv,hc⟩
    · exact Or.inr ⟨hv,hc⟩
    · exact False.elim ((by decide : (2:Nat)≠6) (hvhead.symm.trans h6))
    · exact False.elim ((by decide : (2:Nat)≠6) (hvhead.symm.trans h6))
  have hBsecond : B.tail.headD 0∈[9,10,14,15] :=
    source_second_domain _ _ _ _ _ _ hlater.2.2.2.1
  have ht := htrace
  rcases ht with ⟨hends,h16,_⟩
  rcases hends with ⟨_,_,_,hmap14,_,_⟩
  rcases h16 with ⟨_,_,hrow15,_⟩
  have hmap : phase14Prefix (Q 14)=(11::B)++[16] := by
    simpa only [hrow14,hrow15] using hmap14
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
  have hs := phase14_head_two_twelve_third_states V (Q 14) B
    hV hU hrow14 hvhead hstart hearly.1 hmap hBsecond
  simpa only [PhaseFifteenHeadTwoThirdTrace,hrow13] using hs

/-- Reuse the same B once and retain every previous correlated row and
complete phase23--38 trace. The additional implication is conditional
on the exact head12/head2 branch. -/
theorem returning_phase12_two_head_two_third_states
    (Q : Nat → List Nat) (h : ReturningLeftCap 0 Q)
    (P : List Nat) (hrow12 : Q 12=P++[2]) :
    let V := phase12Prefix P
    ∃ B, PhaseFifteenNineteenHeadTrace Q V B ∧
      (((Q 19).headD 0,(Q 17).headD 0,exitCarry (Q 17).tail.reverse 1,
          B.headD 0,exitCarry B.tail.reverse 1)=(13,4,0,10,0) ∨
       ((Q 19).headD 0,(Q 17).headD 0,exitCarry (Q 17).tail.reverse 1,
          B.headD 0,exitCarry B.tail.reverse 1)=(13,9,0,12,1)) ∧
      ((B.headD 0=10 ∧ PhaseFifteenHeadTenSecond Q V) ∨
       (B.headD 0=12 ∧ PhaseFifteenHeadTwelveSecond Q V)) ∧
      PhaseThirteenHeadSecondState ((Q 13).headD 0)
        ((Q 13).tail.headD 0) (B.headD 0) ∧
      PhaseTwentyThreeTwentySevenTrace Q (Q 23) ∧
      PhaseTwentySevenThirtyOneTrace Q (Q 27) ∧
      PhaseThirtyOneThirtyEightTrace Q ∧
      PhaseTwentyThreeHeadState ((Q 23).headD 0)
        (exitCarry (Q 23).tail.reverse 1)
        ((Q 25).headD 0) (exitCarry (Q 25).tail.reverse 0)
        ((Q 27).headD 0) (exitCarry (Q 27).tail.reverse 1)
        ((Q 29).headD 0) ∧
      (B.headD 0=12 → PhaseFifteenTwelveOneSecondTrace Q B) ∧
      (B.headD 0=12 → (Q 13).headD 0=2 → PhaseFifteenHeadTwoThirdTrace Q B) := by
  obtain ⟨B,htrace,hrows,hpaired,hearly,h23,h27,h31,hstates,hlater⟩ :=
    returning_phase12_two_twelve_one_second_states Q h P hrow12
  obtain ⟨_,hrow13,_,_,_,hrow14⟩ :=
    returning_phase12_two_fourteen_prefix Q h P hrow12
  refine ⟨B,htrace,hrows,hpaired,hearly,h23,h27,h31,hstates,hlater,?_⟩
  intro hB12 hhead2
  have hpaired12 : PhaseFifteenHeadTwelveSecond Q (phase12Prefix P) := by
    rcases hpaired with ⟨h10,_⟩|⟨_,hs⟩
    · exact False.elim ((by decide : (12:Nat)≠10) (hB12.symm.trans h10))
    · exact hs
  exact (returning_phase15_twelve_one_head_two_third Q h (phase12Prefix P)
    B hrow13 hrow14 htrace hB12 hpaired12 (hlater hB12) hhead2).2.2

#print axioms returning_phase15_twelve_one_head_two_third
#print axioms returning_phase12_two_head_two_third_states
end UniformCapLeftTailDynamics

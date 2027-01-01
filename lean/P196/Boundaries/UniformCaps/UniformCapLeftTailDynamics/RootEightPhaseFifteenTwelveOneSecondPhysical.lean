import P196.Boundaries.UniformCaps.UniformCapLeftTailDynamics.RootEightPhaseFifteenTwelveOneSecond
import P196.Boundaries.UniformCaps.UniformCapLeftTailDynamics.RootEightPhaseFifteenHeadTwelveSecondPhysical
import P196.Boundaries.UniformCaps.UniformCapLeftTailDynamics.RootEightPhaseTwentyThreeHeads
import P196.Boundaries.UniformCaps.UniformCapLeftTailDynamics.RootEightPhaseTwentyNineNineExclusion

/-! Necessary second-cell states on the original phase15 witness B.
The earlier three prefix alternatives and all complete later traces are
kept on one Q. The head12 branch is narrowed, not excluded. -/
namespace UniformCapLeftTailDynamics
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N76UniformCapGluing N76UniformCapAccounting N76LiteralBridge
open PhaseTwelvePrefix PhaseSixteenPrefix PhaseEighteenPrefix PhaseTwentyPrefix
open PhaseFifteenNineteenHead PhaseFifteenTwelveOneSecond
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 5000000

abbrev PhaseFifteenTwelveOneSecondTrace (Q : Nat → List Nat) (B : List Nat) : Prop :=
  B.tail≠[] ∧ (Q 19).tail≠[] ∧ (Q 21).tail≠[] ∧
    TwelveOneSourceSecondState (B.tail.headD 0)
      (exitCarry B.tail.tail.reverse 1) ((Q 16).tail.headD 0)
      ((Q 17).tail.headD 0) (exitCarry (Q 17).tail.tail.reverse 1)
      ((Q 19).tail.headD 0) ∧
    TwelveOneLaterSecondState ((Q 19).tail.headD 0)
      (exitCarry (Q 19).tail.tail.reverse 0) ((Q 20).tail.headD 0)
      ((Q 21).tail.headD 0) (exitCarry (Q 21).tail.tail.reverse 1)
      ((Q 22).tail.headD 0) ((Q 23).headD 0) ∧
    (Q 18).tail.headD 0=(Q 19).tail.headD 0+10

private theorem twelve_one_row_ports (a e c x b : Nat)
    (hs : PhaseFifteenNineteenHeadState a e c x b)
    (hx : x=12) (hb : b=1) : a=13 ∧ c=0 := by
  simp only [PhaseFifteenNineteenHeadState,List.mem_cons,List.not_mem_nil,
    or_false,Prod.mk.injEq] at hs
  rcases hs with ⟨_,_,_,h9,_⟩|⟨_,_,_,_,hb0⟩|
    ⟨_,_,_,h10,_⟩|⟨_,_,_,h14,_⟩|⟨ha,_,hc,_,_⟩
  · exact False.elim ((by decide : (12:Nat)≠9) (hx.symm.trans h9))
  · exact False.elim ((by decide : (1:Nat)≠0) (hb.symm.trans hb0))
  · exact False.elim ((by decide : (12:Nat)≠10) (hx.symm.trans h10))
  · exact False.elim ((by decide : (12:Nat)≠14) (hx.symm.trans h14))
  · exact ⟨ha,hc⟩

/-- Apply the later word restriction to this same B. Its actual phase16
row includes terminal14, which is retained when recovering its second
coefficient from the aligned B prefix. -/
theorem returning_phase15_twelve_one_second_trace
    (Q : Nat → List Nat) (h : ReturningLeftCap 0 Q)
    (V B : List Nat) (htrace : PhaseFifteenNineteenHeadTrace Q V B)
    (hB12 : B.headD 0=12) (hBtail : exitCarry B.tail.reverse 1=1)
    (h23 : PhaseTwentyThreeHeadState ((Q 23).headD 0)
      (exitCarry (Q 23).tail.reverse 1)
      ((Q 25).headD 0) (exitCarry (Q 25).tail.reverse 0)
      ((Q 27).headD 0) (exitCarry (Q 27).tail.reverse 1)
      ((Q 29).headD 0)) :
    PhaseFifteenNineteenHeadTrace Q V B ∧
      PhaseFifteenTwelveOneSecondTrace Q B := by
  have _ := h
  refine ⟨htrace,?_⟩
  have hPhead : (Q 23).headD 0=6 ∨ (Q 23).headD 0=7 := by
    have hs := h23
    simp only [PhaseTwentyThreeHeadState,List.mem_cons,List.not_mem_nil,
      or_false,Prod.mk.injEq] at hs
    rcases hs with ⟨h6,_,_,_,_,_,_⟩|⟨h6,_,_,_,_,_,_⟩|
      ⟨h7,_,_,_,_,_,_⟩|⟨h7,_,_,_,_,_,_⟩
    · exact Or.inl h6
    · exact Or.inl h6
    · exact Or.inr h7
    · exact Or.inr h7
  cases B with
  | nil =>
    change (0:Nat)=12 at hB12
    exact False.elim ((by decide : (0:Nat)≠12) hB12)
  | cons b C =>
    have hb : b=12 := by simpa only [List.headD_cons] using hB12
    subst b
    let D := N152CarrySeparation.NeutralRunInverse.aligned (12::C) 1 1
    have ht := htrace
    rcases ht with ⟨_,h16,h19,hstate,_⟩
    have hports := twelve_one_row_ports _ _ _ _ _ hstate hB12 hBtail
    rcases h16 with ⟨hB,_,_,_,_,hD,hrow16,hrow17,hE,hrow18,_⟩
    have hC : bounded C := by
      intro y hy
      exact hB y (List.mem_cons_of_mem 12 hy)
    have hCrev : exitCarry C.reverse 1=1 := by
      simpa only [List.tail_cons] using hBtail
    have hEbound : bounded (Q 17) := by rw [hrow17]; exact hE
    have hEform : Q 17=phase16Prefix D := hrow17
    have hUform :
        Q 18=N152CarrySeparation.NeutralRunInverse.aligned (Q 17) 1 1 := by
      rw [hrow17]
      exact hrow18
    rcases h19 with ⟨h18,h20,h19heads⟩
    rcases h18 with ⟨hU,he18,hA,_,hmap18,hWform,_,_,_⟩
    have hUbound : bounded (Q 18) := by rw [he18]; exact hU
    have hm18 : phase18Prefix (Q 18)=Q 19++[4] := by
      rw [he18]
      exact hmap18
    have hAtail : exitCarry (Q 19).tail.reverse 0=0 := by
      rcases h19heads with ⟨_,hc,_⟩|⟨_,hc,_⟩ <;> exact hc
    have hShead : (Q 21).headD 0=7 := by
      rcases h19heads with ⟨h11,_,_⟩|⟨_,_,h7⟩
      · exact False.elim ((by decide : (13:Nat)≠11) (hports.1.symm.trans h11))
      · exact h7
    rcases h20 with ⟨hW,he20,hS,hmap20,hZform,_,_,hZ,hmap22,_,h21heads⟩
    have hWbound : bounded (Q 20) := by rw [he20]; exact hW
    have hm20 : phase20Prefix (Q 20)=Q 21++[16] := by
      rw [he20]
      exact hmap20
    have hStail : exitCarry (Q 21).tail.reverse 1=1 := by
      rcases h21heads with ⟨h3,_⟩|⟨_,hc⟩
      · exact False.elim ((by decide : (7:Nat)≠3) (hShead.symm.trans h3))
      · exact hc
    have hs := phase16_twelve_one_second_states C D (Q 17) (Q 18)
      (Q 19) (Q 20) (Q 21) (Q 22) (Q 23)
      hC hD hEbound hUbound hA hWbound hS hZ hCrev rfl hEform hports.2
      hUform hm18 hports.1 hAtail hWform hm20 hShead hStail hZform hmap22 hPhead
    obtain ⟨hCne,hAne,hSne,hsource,hlater,hnext⟩ := hs
    have hDsecond : (Q 16).tail.headD 0=D.tail.headD 0 := by
      rw [hrow16]
      cases C with
      | nil => exact False.elim (hCne rfl)
      | cons x X =>
        simp only [D,aligned_cons,List.cons_append,List.tail_cons,List.headD_cons]
    refine ⟨by simpa only [List.tail_cons] using hCne,hAne,hSne,?_,hlater,hnext⟩
    simpa only [List.tail_cons,hDsecond] using hsource

/-- The witness B is obtained once from the existing early six-state
theorem. Later heads are computed on its same Q; no second B witness
or freely selected carry is used. -/
theorem returning_phase12_two_twelve_one_second_states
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
      (B.headD 0=12 → PhaseFifteenTwelveOneSecondTrace Q B) := by
  obtain ⟨B,htrace,_,_,hrows,hpaired,hearly,_,h21head,_,_⟩ :=
    returning_phase12_two_six_head_second_states Q h P hrow12
  have h23 := returning_phase23_twenty_seven_prefix Q h (Q 23) rfl
  have h27 := returning_phase27_thirty_one_prefix Q h (Q 27) rfl
  have h31 := returning_phase31_thirty_eight_trace Q h
  obtain ⟨h33,_⟩ := phase31_thirty_eight_head_states Q h31
  obtain ⟨_,hs31⟩ := phase31_thirty_eight_first_head_states Q h31 h33
  have h29 := phase29_nine_head_excluded Q h27 hs31
  have ht := htrace
  rcases ht with ⟨_,_,h19,_⟩
  rcases h19 with ⟨_,h20,_⟩
  have hlate := phase21_twenty_nine_correlated_head_states Q
    (N152CarrySeparation.NeutralRunInverse.aligned (Q 19) 1 0)
    h20 h23 h27 h21head h29
  refine ⟨B,htrace,hrows,hpaired,hearly,h23,h27,h31,hlate,?_⟩
  intro hB12
  have hc : exitCarry B.tail.reverse 1=1 := by
    rcases hrows with hr|hr
    · have hb10 := congrArg
        (fun t : Nat×Nat×Nat×Nat×Nat => t.2.2.2.1) hr
      exact False.elim ((by decide : (12:Nat)≠10) (hB12.symm.trans hb10))
    · exact congrArg (fun t : Nat×Nat×Nat×Nat×Nat => t.2.2.2.2) hr
  exact (returning_phase15_twelve_one_second_trace Q h (phase12Prefix P)
    B htrace hB12 hc hlate).2

#print axioms returning_phase15_twelve_one_second_trace
#print axioms returning_phase12_two_twelve_one_second_states
end UniformCapLeftTailDynamics

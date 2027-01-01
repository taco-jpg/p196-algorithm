import P196.Boundaries.UniformCaps.UniformCapLeftTailDynamics.RootEightPhaseFourteenSecondHead
import P196.Boundaries.UniformCaps.UniformCapLeftTailDynamics.RootEightPhaseSixteenPhysical

/-! The actual phase14 word bounds the head of the same B retained in
the complete phase15--18 trace. No independent prefix is introduced. -/
namespace UniformCapLeftTailDynamics
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N76UniformCapGluing N76UniformCapAccounting N76LiteralBridge
open PhaseTwelvePrefix PhaseFourteenPrefix PhaseFourteenSecondHead
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 5000000

theorem returning_phase15_trace_tail_head_bound
    (Q : Nat → List Nat) (h : ReturningLeftCap 0 Q)
    (V B : List Nat)
    (hrow14 : Q 14=N152CarrySeparation.NeutralRunInverse.aligned V 0 0)
    (hends : PhaseFourteenEnds Q V)
    (htrace : PhaseSixteenEighteenTrace Q B) :
    B≠[] ∧ B.headD 0≤14 ∧ (B.headD 0=14 → V.headD 0=2) := by
  rcases hends with ⟨hVne,hVhead,_,hmap14,_,_⟩
  rcases htrace with ⟨_,_,hrow15,_,_,_,_,_,_,_,_,_,_,_,hBlast⟩
  have hBne : B≠[] := by
    intro hz
    rw [hz] at hBlast
    change ((0:Nat)=12 ∧ exitCarry [] 1=0) ∨
      ((0:Nat)=16 ∧ exitCarry [] 1=1) at hBlast
    rcases hBlast with ⟨h12,_⟩|⟨h16,_⟩ <;> omega
  have h14 := h 14 (by decide)
  change Accept (leftFrame (tableFrame 14) 0 8 16)
    (Q 14++[8,8]) (Q 15++[16,16]) at h14
  rw [hrow14] at h14
  have hU : bounded (N152CarrySeparation.NeutralRunInverse.aligned V 0 0) := by
    intro x hx
    exact h14.1 x (List.mem_append_left _ hx)
  have hheads :
      (V.headD 0=2 ∧
        (N152CarrySeparation.NeutralRunInverse.aligned V 0 0).headD 0=4) ∨
      (V.headD 0=6 ∧
        (N152CarrySeparation.NeutralRunInverse.aligned V 0 0).headD 0=13) := by
    cases V with
    | nil => exact False.elim (hVne rfl)
    | cons v T =>
      rcases hVhead with ⟨hv,hc⟩|⟨hv,hc⟩
      · change v=2 at hv
        change exitCarry T.reverse 0=0 at hc
        left
        refine ⟨hv,?_⟩
        simp only [aligned_cons,hv,hc,Nat.add_zero,Nat.reduceAdd,
          Nat.reduceMod,List.headD_cons]
      · change v=6 at hv
        change exitCarry T.reverse 0=1 at hc
        right
        refine ⟨hv,?_⟩
        simp only [aligned_cons,hv,hc,Nat.add_zero,Nat.reduceAdd,
          Nat.reduceMod,List.headD_cons]
  have hUhead :
      (N152CarrySeparation.NeutralRunInverse.aligned V 0 0).headD 0=4 ∨
      (N152CarrySeparation.NeutralRunInverse.aligned V 0 0).headD 0=13 := by
    rcases hheads with ⟨_,h4⟩|⟨_,h13⟩
    · exact Or.inl h4
    · exact Or.inr h13
  have hmap :
      phase14Prefix (N152CarrySeparation.NeutralRunInverse.aligned V 0 0)=
        (11::B)++[16] := by
    simpa only [hrow15] using hmap14
  have hp := phase14_second_head_bound
    (N152CarrySeparation.NeutralRunInverse.aligned V 0 0) B hU hBne hUhead hmap
  refine ⟨hBne,hp.1,?_⟩
  intro hB14
  have h4 := hp.2 hB14
  rcases hheads with ⟨hV2,_⟩|⟨_,h13⟩
  · exact hV2
  · exact False.elim ((by decide : (4:Nat)≠13) (h4.symm.trans h13))

theorem returning_phase12_two_phase15_tail_head
    (Q : Nat → List Nat) (h : ReturningLeftCap 0 Q)
    (U : List Nat) (hrow12 : Q 12=U++[2]) :
    let V := phase12Prefix U
    PhaseFourteenEnds Q V ∧
      ∃ B, PhaseSixteenEighteenTrace Q B ∧ B≠[] ∧ B.headD 0≤14 ∧
        (B.headD 0=14 → V.headD 0=2) := by
  obtain ⟨hends,B,htrace⟩ := returning_phase12_two_eighteen_trace Q h U hrow12
  obtain ⟨_,_,_,_,_,hrow14⟩ := returning_phase12_two_fourteen_prefix Q h U hrow12
  exact ⟨hends,B,htrace,
    returning_phase15_trace_tail_head_bound Q h (phase12Prefix U) B
      hrow14 hends htrace⟩

#print axioms returning_phase15_trace_tail_head_bound
#print axioms returning_phase12_two_phase15_tail_head
end UniformCapLeftTailDynamics

import P196.UniformCapLeftTailDynamics.RootEightPhaseFiftyThreeSeventeenHeadSeventeenCollar
import P196.UniformCapLeftTailDynamics.RootEightPhaseSixtyThreeEightFutureRows

/-! The head17/state7 record is joined to the complete shared future.
The SAME phase62 map removes the generic three R63-head15 rows.
All complete maps, arbitrary tails and original carry outlets remain.
The K61-head17 excess cell uses the accepted excess obstruction;
it is never treated as a normal terminal-state step.
SOURCE_ONLY_NOT_COMPILED. -/
namespace UniformCapLeftTailDynamics
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open PhaseFourteenThirtySmallOnePrefixInverse PhaseSixteenTwentyPaddedTerminalStates
open PhaseTwentyTwentyFourSixTenSourcePeeling PhaseSixtyFiveTwelveForced
open PhaseFiftyThreeSeventeenHeadSeventeenCollar PhaseSixtyThreeEightFutureRows
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000
namespace PhaseFiftyThreeSeventeenFutureRows

private theorem first62_head_upper
    (k t g q r : Nat) (hk : k≤17) (ht : t≤1) (hq : q≤1)
    (hK : (k+t)/10=1)
    (hG : g=(k+1)%10+(k+t)%10)
    (hR : (g+1)%10+5+(g+q)/10=r) : r≤14 := by
  have hk9 : 9≤k := by omega
  by_cases hNine : k=9
  · have ht1 : t=1 := by omega
    subst k
    subst t
    simp only [Nat.reduceAdd,Nat.reduceMod] at hG
    have hg0 : g=0 := by omega
    rw [hg0] at hR
    have hDiv : (0+q)/10=0 := by omega
    rw [hDiv] at hR
    simp only [Nat.reduceAdd,Nat.reduceMod] at hR
    omega
  · have hk10 : 10≤k := by omega
    have hm1 : (k+1)%10=k+1-10 := by omega
    have hm2 : (k+t)%10=k+t-10 := by omega
    rw [hm1,hm2] at hG
    have hg16 : g≤16 := by omega
    by_cases hl : g≤8
    · have hMod : (g+1)%10=g+1 := Nat.mod_eq_of_lt (by omega)
      have hDiv : (g+q)/10=0 := by omega
      rw [hMod,hDiv] at hR
      omega
    · by_cases hNine : g=9
      · subst g
        simp only [Nat.reduceAdd,Nat.reduceMod] at hR
        have hDiv : (9+q)/10≤1 := by omega
        omega
      · have hMod : (g+1)%10=g+1-10 := by omega
        have hDiv : (g+q)/10=1 := by omega
        rw [hMod,hDiv] at hR
        omega

private theorem state_seven_excess_tail_zero
    (K : List Nat) (hK : bounded K)
    (hState : Terminal16State (K++[10]) 7)
    (hHead : K.headD 0=17) :
    exitCarry K.tail.reverse 1=0 ∧ exitCarry K.tail.reverse 0=0 := by
  have hNe : K≠[] := by
    intro hn
    simp only [hn,List.headD_nil] at hHead <;> omega
  obtain ⟨k,W,hWord⟩ := List.exists_cons_of_ne_nil hNe
  have hk : k=17 := by simpa only [hWord,List.headD_cons] using hHead
  have hW : bounded W := fun x hx => hK x
    (by rw [hWord]; exact List.mem_cons_of_mem k hx)
  have hWB : bounded (W++[10]) := by
    intro x hx
    rcases List.mem_append.mp hx with hx|hx
    · exact hW x hx
    · have hx10 : x=10 := List.mem_singleton.mp hx
      omega
  have hState' : Terminal16State (17::(W++[10])) 7 := by
    simpa only [hWord,hk,List.cons_append] using hState
  have hBound : exitCarry W.reverse 1≤1 := exit_bound W.reverse 1 (by decide)
    (fun x hx => hW x (List.mem_reverse.mp hx))
  have hW1 : exitCarry W.reverse 1=0 := by
    by_cases hz : exitCarry W.reverse 1=0
    · exact hz
    · have hOne : exitCarry W.reverse 1=1 := by omega
      have hLiteral : exitCarry (W++[10]).reverse 1=1 := by
        simpa only [List.reverse_append,List.reverse_cons,List.reverse_nil,
          List.nil_append,exit_append,exitCarry,Nat.reduceAdd,Nat.reduceDiv] using hOne
      exact False.elim
        (terminal16_excess_reverse_impossible (W++[10]) 7 hState' hWB hLiteral)
  have hMono : exitCarry W.reverse 0≤exitCarry W.reverse 1 := by
    simpa only [N76LiteralBridge.norm_eq] using
      MovingWall.norm_carry_mono 10 (by decide) W.reverse 0 1 (by decide)
  have hW0 : exitCarry W.reverse 0=0 := by omega
  simpa only [hWord,List.tail_cons] using And.intro hW1 hW0


structure SeventeenFutureRowsData
    (Q : Nat → List Nat) (C D E F K R A B : List Nat) : Prop where
  earlier : SeventeenHeadSeventeenData Q C D E F K R A B
  following : SixtyThreeEightFutureData Q R A B
  head63_upper : R.headD 0≤14
  excess61_tail_zero : K.headD 0=17 →
    exitCarry K.tail.reverse 1=0 ∧ exitCarry K.tail.reverse 0=0
  rows63_65_67 :
    (R.headD 0=10 ∧ exitCarry R.tail.reverse 1=1 ∧
      A.headD 0=10 ∧ exitCarry A.tail.reverse 1=0 ∧ B.headD 0=6) ∨
    (R.headD 0=11 ∧ exitCarry R.tail.reverse 1=0 ∧
      A.headD 0=11 ∧ exitCarry A.tail.reverse 1=0 ∧ B.headD 0=8) ∨
    (R.headD 0=11 ∧ exitCarry R.tail.reverse 1=0 ∧
      A.headD 0=11 ∧ exitCarry A.tail.reverse 1=1 ∧ B.headD 0=9) ∨
    (R.headD 0=12 ∧ exitCarry R.tail.reverse 1=1 ∧
      A.headD 0=14 ∧ exitCarry A.tail.reverse 1=1 ∧ B.headD 0=6) ∨
    (R.headD 0=13 ∧ exitCarry R.tail.reverse 1=0 ∧
      A.headD 0=15 ∧ exitCarry A.tail.reverse 1=1 ∧ B.headD 0=8) ∨
    (R.headD 0=13 ∧ exitCarry R.tail.reverse 1=1 ∧
      A.headD 0=16 ∧ exitCarry A.tail.reverse 1=0 ∧ B.headD 0=9)

theorem phase53_seventeen_future_six_rows
    (Q : Nat → List Nat) (C D E F K R A B : List Nat)
    (h : SeventeenHeadSeventeenData Q C D E F K R A B) :
    SeventeenFutureRowsData Q C D E F K R A B := by
  have hFuture := phase63_eight_existing_future_rows Q R A B h.later65_69 h.word63
  have hStateK : Terminal16State (K++[10]) 7 := by
    simpa only [Nat.reduceMul,Nat.reduceAdd] using h.earlier.final_state
  obtain ⟨k,W,hKWord⟩ := List.exists_cons_of_ne_nil h.earlier.final_nonempty
  have hk : k≤17 := by
    have hh := (terminal16_head_bounds (K++[10]) 7 hStateK).2
    simpa only [hKWord,List.cons_append,List.headD_cons,Nat.reduceAdd] using hh
  have hW : bounded W := fun x hx => h.earlier.final_bounded x
    (by rw [hKWord]; exact List.mem_cons_of_mem k hx)
  let t := exitCarry W.reverse 0
  have ht : t≤1 := exit_bound W.reverse 0 (by decide)
    (fun x hx => hW x (List.mem_reverse.mp hx))
  have hKq : (k+t)/10=1 := by
    simpa only [hKWord,List.reverse_cons,exit_append,exitCarry,t]
      using h.reverse61_tail
  let gK := (k+1)%10+(k+t)%10
  let IK := aligned W ((k+1)/10) 0
  have hIKWord : aligned K 1 0=gK::IK := by
    simp only [hKWord,aligned_cons,gK,IK,t]
  have hIK : bounded IK := fun x hx => h.bounded61_image x
    (by rw [hIKWord]; exact List.mem_cons_of_mem gK hx)
  let qK := exitCarry IK.reverse 0
  have hqK : qK≤1 := exit_bound IK.reverse 0 (by decide)
    (fun x hx => hIK x (List.mem_reverse.mp hx))
  obtain ⟨r,X,hRWord⟩ := List.exists_cons_of_ne_nil h.nonempty63_tail
  have hHead62 : (gK+1)%10+5+(gK+qK)/10=r := by
    have hh := congrArg (fun L : List Nat => L.headD 0) h.residual62
    rw [hIKWord,padded_scan_cons] at hh
    simpa only [hRWord,List.cons_append,List.headD_cons,List.reverse_cons,
      exit_append,exitCarry,qK,Nat.add_assoc] using hh
  have hr14 : r≤14 := first62_head_upper k t gK qK r hk ht hqK hKq rfl hHead62
  have hRUpper : R.headD 0≤14 := by
    simpa only [hRWord,List.headD_cons] using hr14
  refine
    { earlier := h
      following := hFuture
      head63_upper := hRUpper
      excess61_tail_zero := fun h17 =>
        state_seven_excess_tail_zero K h.earlier.final_bounded hStateK h17
      rows63_65_67 := ?_ }
  rcases hFuture.rows63_65_67 with h1|h2|h3|h4|h5|h6|h7|h8|h9
  · exact Or.inl h1
  · exact Or.inr (Or.inl h2)
  · exact Or.inr (Or.inr (Or.inl h3))
  · exact Or.inr (Or.inr (Or.inr (Or.inl h4)))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h5))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h6))))
  · have hh := h7.1
    omega
  · have hh := h8.1
    omega
  · have hh := h9.1
    omega

#print axioms phase53_seventeen_future_six_rows
end PhaseFiftyThreeSeventeenFutureRows
end UniformCapLeftTailDynamics

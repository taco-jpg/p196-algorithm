import P196.Boundaries.UniformCaps.UniformCapLeftTailDynamics.RootEightPhaseThirtyFourInterior
import P196.Boundaries.UniformCaps.UniformCapLeftTailDynamics.RootEightPhaseTwentyNineTenPenultimate

/-! Correlate the actual phase33 and phase35 terminal choices through the
complete phase34 map. The head10 wrapper retains the same P/R/X/Y trace. -/
namespace UniformCapLeftTailDynamics
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N76UniformCapAccounting UniformCapLeftTailDomains
open OpeningThirdInternal PhaseThirtyTwoPrefix PhaseThirtyFourInterior
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 5000000

abbrev PhaseThirtyFiveTerminalState (a b z : Nat) : Prop :=
  (a=10 ∧ b=1 ∧ z=2) ∨ (a=15 ∧ b=0 ∧ z=11)

private theorem aligned_terminal_state
    (A : List Nat) (hA : bounded A) (hne : A≠[])
    (ha : A.getLastD 0=10 ∨ A.getLastD 0=15)
    (hz : (N152CarrySeparation.NeutralRunInverse.aligned A 0 1).getLastD 0=2 ∨
      (N152CarrySeparation.NeutralRunInverse.aligned A 0 1).getLastD 0=11) :
    PhaseThirtyFiveTerminalState (A.getLastD 0) (exitCarry A.dropLast 0)
      ((N152CarrySeparation.NeutralRunInverse.aligned A 0 1).getLastD 0) := by
  have hb := exit_bound A.dropLast 0 (by decide) (phase14_drop_bound A hA hne)
  have he := phase14_aligned_last A 0 1 hne
  rcases ha with h10|h15
  · have hm : (10+exitCarry A.dropLast 0)%10=exitCarry A.dropLast 0 := by omega
    rw [h10,hm] at he
    have hv : (N152CarrySeparation.NeutralRunInverse.aligned A 0 1).getLastD 0=
        1+exitCarry A.dropLast 0 := by omega
    have hb1 : exitCarry A.dropLast 0=1 := by
      rcases hz with h2|h11 <;> omega
    exact Or.inl ⟨h10,hb1,by omega⟩
  · have hm : (15+exitCarry A.dropLast 0)%10=5+exitCarry A.dropLast 0 := by omega
    rw [h15,hm] at he
    have hv : (N152CarrySeparation.NeutralRunInverse.aligned A 0 1).getLastD 0=
        11+exitCarry A.dropLast 0 := by omega
    have hb0 : exitCarry A.dropLast 0=0 := by
      rcases hz with h2|h11 <;> omega
    exact Or.inr ⟨h15,hb0,by omega⟩

/-- The existing domain tables are joined only through the actual aligned
row. The second coordinate is the true preceding-prefix inlet0 carry. -/
theorem returning_phase35_terminal_state
    (Q : Nat → List Nat) (h : ReturningLeftCap 0 Q) :
    PhaseThirtyOneThirtyEightTrace Q ∧
      PhaseThirtyFiveTerminalState ((Q 35).getLastD 0)
        (exitCarry (Q 35).dropLast 0) ((Q 36).getLastD 0) := by
  have ht := returning_phase31_thirty_eight_trace Q h
  have ht' := ht
  rcases ht' with ⟨_,_,_,_,_,_,_,_,_,_,_,_,h35,hrow36,hc35,_⟩
  have hne : Q 35≠[] := by
    intro hz
    simp [hz,exitCarry] at hc35
  have hd35 := returning_left_domain (0 : Fin 2) Q h (35 : Fin 228)
  have hd36 := returning_left_domain (0 : Fin 2) Q h (36 : Fin 228)
  change (Q 35).getLastD 0∈admissibleLast 0 35 at hd35
  change (Q 36).getLastD 0∈admissibleLast 0 36 at hd36
  have hdom35 : admissibleLast 0 35=[10,15] := by decide
  have hdom36 : admissibleLast 0 36=[2,11] := by decide
  rw [hdom35] at hd35
  rw [hdom36] at hd36
  have ha : (Q 35).getLastD 0=10 ∨ (Q 35).getLastD 0=15 := by
    simpa only [List.mem_cons,List.mem_singleton,List.mem_nil_iff,or_false] using hd35
  have hz : (N152CarrySeparation.NeutralRunInverse.aligned (Q 35) 0 1).getLastD 0=2 ∨
      (N152CarrySeparation.NeutralRunInverse.aligned (Q 35) 0 1).getLastD 0=11 := by
    rw [hrow36] at hd36
    simpa only [List.mem_cons,List.mem_singleton,List.mem_nil_iff,or_false] using hd36
  refine ⟨ht,?_⟩
  simpa only [hrow36] using aligned_terminal_state (Q 35) h35 hne ha hz

private theorem sixteen_terminal_upper
    (Q : Nat → List Nat)
    (ht : PhaseThirtyOneThirtyEightTrace Q)
    (hp : PhaseThirtyThreeTerminalPair ((Q 33).getLastD 0)
      (exitCarry (Q 33).dropLast 0))
    (h16 : (Q 33).getLastD 0=16) :
    (Q 35).getLastD 0≤14 := by
  rcases ht with ⟨_,_,_,_,_,_,h33,hrow34,hc33,_,h34,hmap34,_⟩
  have h33ne : Q 33≠[] := by
    intro hz
    simp [hz,exitCarry] at hc33
  let H := (Q 33).dropLast
  have hH : bounded H := phase14_drop_bound (Q 33) h33 h33ne
  have hHc : exitCarry H 0=1 := by
    rcases hp with ⟨h12,_⟩|⟨_,hc⟩
    · exact False.elim ((by decide : (12:Nat)≠16) (h12.symm.trans h16))
    · exact hc
  have hHne : H≠[] := by
    intro hz
    simp [hz,exitCarry] at hHc
  have hs : Q 33=H++[16] := by
    simpa only [H,h16] using opening_split_last (Q 33) h33ne
  let W := N152CarrySeparation.NeutralRunInverse.aligned H 0 1
  have hsmall : N152CarrySeparation.NeutralRunInverse.aligned [16] 1 1=[14] := rfl
  have hrev : exitCarry ([16] : List Nat).reverse 1=1 := rfl
  have hword34 : Q 34=W++[14] := by
    have he := hrow34
    rw [hs] at he
    simpa only [aligned_append,hrev,hHc,hsmall,W] using he
  have hW : bounded W := by
    intro x hx
    exact h34 x (by rw [hword34]; exact List.mem_append_left _ hx)
  have hWne : W≠[] := by
    intro hz
    have he := congrArg List.length hz
    have h0 : H.length=0 := by
      simpa [W,N152CarrySeparation.NeutralRunInverse.aligned,digits_length] using he
    exact hHne (List.length_eq_zero_iff.mp h0)
  exact phase34_fourteen_last_le_fourteen W (Q 35) hW hWne
    (by simpa only [hword34] using hmap34)

/-- The phase33 terminal16 and phase35 terminal15 cannot coexist on the
same return. All complete rows and the paired true prefix carries survive. -/
theorem returning_phase33_phase35_terminal_relation
    (Q : Nat → List Nat) (h : ReturningLeftCap 0 Q) :
    PhaseThirtyOneThirtyEightTrace Q ∧
      PhaseThirtyThreeTerminalPair ((Q 33).getLastD 0)
        (exitCarry (Q 33).dropLast 0) ∧
      PhaseThirtyFiveTerminalState ((Q 35).getLastD 0)
        (exitCarry (Q 35).dropLast 0) ((Q 36).getLastD 0) ∧
      ((Q 33).getLastD 0=16 →
        (Q 35).getLastD 0=10 ∧ exitCarry (Q 35).dropLast 0=1 ∧
          (Q 36).getLastD 0=2) ∧
      ((Q 35).getLastD 0=15 →
        (Q 33).getLastD 0=12 ∧ exitCarry (Q 33).dropLast 0=0) := by
  obtain ⟨ht,hp⟩ := returning_phase33_terminal_pair Q h
  have h35 := (returning_phase35_terminal_state Q h).2
  have hforce : (Q 33).getLastD 0=16 →
      (Q 35).getLastD 0=10 ∧ exitCarry (Q 35).dropLast 0=1 ∧
        (Q 36).getLastD 0=2 := by
    intro h16
    have hu := sixteen_terminal_upper Q ht hp h16
    rcases h35 with h10|⟨h15,_,_⟩
    · exact h10
    · omega
  refine ⟨ht,hp,h35,hforce,?_⟩
  intro h15
  rcases hp with h12|⟨h16,_⟩
  · exact h12
  · have he := (hforce h16).1
    omega

/-- The original head10 P/R/X/Y witnesses and all earlier traces are
retained. The phase35 terminal15 further restricts the same phase31
penultimate cell in the phase29 terminal12 and17 branches. -/
theorem returning_phase29_ten_phase35_terminal
    (Q : Nat → List Nat) (h : ReturningLeftCap 0 Q)
    (hhead29 : (Q 29).headD 0=10) :
    PhaseTwentySevenThirtyOneTrace Q (Q 27) ∧
      PhaseThirtyOneThirtyEightTrace Q ∧
      PhaseThirtyOneHeadState ((Q 31).headD 0)
        (exitCarry (Q 31).tail.reverse 0) ((Q 33).headD 0) ∧
      PhaseTwentyNineTenInteriorTrace Q ∧
      PhaseThirtyThreeTerminalPair ((Q 33).getLastD 0)
        (exitCarry (Q 33).dropLast 0) ∧
      PhaseTwentyNineTenPenultimateState Q ∧
      PhaseThirtyFiveTerminalState ((Q 35).getLastD 0)
        (exitCarry (Q 35).dropLast 0) ((Q 36).getLastD 0) ∧
      ((Q 33).getLastD 0=16 → (Q 35).getLastD 0=10) ∧
      ((Q 35).getLastD 0=15 →
        ((Q 29).getLastD 0=12 →
          (((Q 31).dropLast.getLastD 0=12 ∧ exitCarry (Q 31).dropLast.dropLast 0=0) ∨
           ((Q 31).dropLast.getLastD 0=16 ∧ exitCarry (Q 31).dropLast.dropLast 0=1))) ∧
        ((Q 29).getLastD 0=17 →
          (Q 31).dropLast.getLastD 0=12 ∧ exitCarry (Q 31).dropLast.dropLast 0=0)) := by
  obtain ⟨h27,h31,hheads,ht,hpair,hpen⟩ :=
    returning_phase29_ten_interior_penultimate Q h hhead29
  obtain ⟨_,_,h35,hforce,hback⟩ := returning_phase33_phase35_terminal_relation Q h
  refine ⟨h27,h31,hheads,ht,hpair,hpen,h35,fun h16 => (hforce h16).1,?_⟩
  intro h15
  have ha12 := (hback h15).1
  have hs := hpen.1
  constructor
  · intro h12
    have hx := hpen.2.1 h12
    simp only [List.mem_cons,List.mem_singleton,List.mem_nil_iff,or_false] at hx
    rcases hs with ⟨_,_,⟨he,hc⟩|⟨he,hc⟩⟩|⟨ha16,_,_⟩
    · left
      exact ⟨by omega,hc⟩
    · right
      exact ⟨by omega,hc⟩
    · omega
  · intro h17
    obtain ⟨hx,hc⟩ := hpen.2.2 h17
    refine ⟨?_,hc⟩
    rcases hs with ⟨_,_,⟨he,_⟩|⟨he,_⟩⟩|⟨ha16,_,_⟩ <;> omega

#print axioms returning_phase35_terminal_state
#print axioms returning_phase33_phase35_terminal_relation
#print axioms returning_phase29_ten_phase35_terminal
end UniformCapLeftTailDynamics

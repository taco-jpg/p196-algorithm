import P196.Boundaries.UniformCaps.UniformCapLeftTailDynamics.RootEightPhaseEighteenPrefix
import P196.Boundaries.UniformCaps.UniformCapLeftTailDynamics.RootEightPhaseSixteenPhysical
import P196.Boundaries.UniformCaps.UniformCapLeftTailDynamics.DomainCertificate

/-! Full SAME-word phase18--20 trace. The paired terminal values retain
the carry of the actual preceding word, including the phase19 inlet1. -/
namespace UniformCapLeftTailDynamics
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N76UniformCapGluing N76UniformCapAccounting N76LiteralBridge
open OpeningThirdInternal PhaseTwelvePrefix PhaseSixteenPrefix PhaseEighteenPrefix
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 5000000

abbrev PhaseEighteenTwentyTrace (Q : Nat → List Nat) (U : List Nat) : Prop :=
  bounded U ∧ Q 18=U ∧ bounded (Q 19) ∧ Q 19≠[] ∧
    phase18Prefix U=Q 19++[4] ∧
    Q 20=N152CarrySeparation.NeutralRunInverse.aligned (Q 19) 1 0 ∧
    exitCarry (Q 19) 1=0 ∧ exitCarry (Q 19).reverse 0=1 ∧
    (((Q 19).getLastD 0=4 ∧ exitCarry (Q 19).dropLast 1=0 ∧
       (Q 20).getLastD 0=8) ∨
     ((Q 19).getLastD 0=8 ∧ exitCarry (Q 19).dropLast 1=1 ∧
       (Q 20).getLastD 0=17))

theorem returning_phase18_twenty_prefix
    (Q : Nat → List Nat) (h : ReturningLeftCap 0 Q)
    (U : List Nat) (hrow18 : Q 18=U) :
    PhaseEighteenTwentyTrace Q U := by
  have h18 := h 18 (by decide)
  change Accept (leftFrame (tableFrame 18) 0 2 4)
    (Q 18++[2,2]) (Q 19++[4,4]) at h18
  rw [hrow18] at h18
  have hU : bounded U := by
    intro x hx
    exact h18.1 x (List.mem_append_left _ hx)
  have hmap := phase18_two_prefix U (Q 19) h18
  have h19 := h 19 (by decide)
  change Accept (leftFrame (tableFrame 19) 0 4 8)
    (Q 19++[4,4]) (Q 20++[8,8]) at h19
  have hA : bounded (Q 19) := by
    intro x hx
    exact h19.1 x (List.mem_append_left _ hx)
  obtain ⟨h20,hc,hr⟩ := phase19_four_prefix (Q 19) (Q 20) h19
  have hne : Q 19≠[] := by
    intro hz
    simp [hz,exitCarry] at hr
  have hb := exit_bound (Q 19).dropLast 1 (by decide)
    (phase14_drop_bound (Q 19) hA hne)
  have d19 := UniformCapLeftTailDomains.returning_left_domain
    (0 : Fin 2) Q h (⟨19,by decide⟩ : Fin 228)
  have hD19 : UniformCapLeftTailDomains.admissibleLast 0 19=[4,8] := by
    decide +kernel
  change (Q 19).getLastD 0∈UniformCapLeftTailDomains.admissibleLast 0 19 at d19
  rw [hD19] at d19
  simp only [List.mem_cons,List.mem_singleton,List.mem_nil_iff,or_false] at d19
  change (Q 19).getLastD 0=4 ∨ (Q 19).getLastD 0=8 at d19
  have d20 := UniformCapLeftTailDomains.returning_left_domain
    (0 : Fin 2) Q h (⟨20,by decide⟩ : Fin 228)
  have hD20 : UniformCapLeftTailDomains.admissibleLast 0 20=[8,17] := by
    decide +kernel
  change (Q 20).getLastD 0∈UniformCapLeftTailDomains.admissibleLast 0 20 at d20
  rw [hD20] at d20
  simp only [List.mem_cons,List.mem_singleton,List.mem_nil_iff,or_false] at d20
  change (Q 20).getLastD 0=8 ∨ (Q 20).getLastD 0=17 at d20
  have he := phase14_aligned_last (Q 19) 1 0 hne
  rw [← h20] at he
  simp only [Nat.add_zero] at he
  have hp :
      (((Q 19).getLastD 0=4 ∧ exitCarry (Q 19).dropLast 1=0 ∧
         (Q 20).getLastD 0=8) ∨
       ((Q 19).getLastD 0=8 ∧ exitCarry (Q 19).dropLast 1=1 ∧
         (Q 20).getLastD 0=17)) := by
    rcases d19 with h4|h8
    · have hm : (4+exitCarry (Q 19).dropLast 1)%10=
          4+exitCarry (Q 19).dropLast 1 := Nat.mod_eq_of_lt (by omega)
      rw [h4,hm] at he
      simp only [Nat.reduceMod] at he
      exact Or.inl ⟨h4,by omega,by omega⟩
    · have hm : (8+exitCarry (Q 19).dropLast 1)%10=
          8+exitCarry (Q 19).dropLast 1 := Nat.mod_eq_of_lt (by omega)
      rw [h8,hm] at he
      simp only [Nat.reduceMod] at he
      exact Or.inr ⟨h8,by omega,by omega⟩
  exact ⟨hU,hrow18,hA,hne,hmap,h20,hc,hr,hp⟩

theorem returning_phase12_two_twenty_trace
    (Q : Nat → List Nat) (h : ReturningLeftCap 0 Q)
    (U : List Nat) (hrow12 : Q 12=U++[2]) :
    let V := phase12Prefix U
    PhaseFourteenEnds Q V ∧
      ∃ B, PhaseSixteenEighteenTrace Q B ∧
        PhaseEighteenTwentyTrace Q
          (N152CarrySeparation.NeutralRunInverse.aligned
            (phase16Prefix
              (N152CarrySeparation.NeutralRunInverse.aligned B 1 1)) 1 1) := by
  obtain ⟨hends,B,htrace⟩ := returning_phase12_two_eighteen_trace Q h U hrow12
  refine ⟨hends,B,htrace,?_⟩
  rcases htrace with ⟨_,_,_,_,_,_,_,_,_,hrow18,_,_,_,_,_⟩
  exact returning_phase18_twenty_prefix Q h _ hrow18

#print axioms returning_phase18_twenty_prefix
#print axioms returning_phase12_two_twenty_trace
end UniformCapLeftTailDynamics

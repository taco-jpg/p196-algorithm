import P196.Periodic.Rec0.ReturnReachability.Clock

/-! The complete rec0 returned word determines its phase. The first two
literal cap coefficients distinguish all eight phases. No injectivity
of numeric evaluation or separately chosen period is assumed. -/
namespace P8ReturnReachability
open Agent120.Neutral LatticeBand P8UniversalPump

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

theorem cap_prefix_two_injective (s t : Fin 8)
    (h : (cap s).take 2 = (cap t).take 2) :
    s = t := by
  have hfinite : ∀ s t : Fin 8,
      (cap s).take 2 = (cap t).take 2 → s = t := by
    decide +kernel
  exact hfinite s t h

theorem template_take_two (t : Fin 8) (q : Nat) (C : List Nat) :
    (template t q C).take 2 = (cap t).take 2 := by
  simp only [template, List.append_assoc]
  apply List.take_append_of_le_length
  rw [(phase_bounds t).1]
  decide

theorem template_phase_injective
    (s t : Fin 8) (a b : Nat) (C D : List Nat)
    (h : template s a C = template t b D) :
    s = t := by
  have hp := congrArg (fun P : List Nat => P.take 2) h
  simp only [template_take_two] at hp
  exact cap_prefix_two_injective s t hp

theorem eight_dvd_of_phase_return (T : Nat)
    (hphase : phaseIter 0 T = 0) :
    8 ∣ T := by
  have hv := phaseIter_val (0 : Fin 8) T
  rw [hphase] at hv
  apply Nat.dvd_of_mod_eq_zero
  simpa using hv.symm

theorem reference_phase_return
    (T q0 e : Nat) (C : List Nat)
    (hC : ∀ v ∈ C, v ≤ 18) (hq0 : T ≤ q0)
    (hret : wordIter T (template 0 q0 C) = template 0 (q0 + e) C) :
    phaseIter 0 T = 0 := by
  have hdec := wordIter_template 0 C hC T (q0 - T)
  have hwidth : T + (q0 - T) = q0 := by omega
  rw [hwidth] at hdec
  exact template_phase_injective
    (phaseIter 0 T) 0 (q0 - T) (q0 + e)
    (coreIter 0 C T) C (hdec.symm.trans hret)

theorem reference_clock
    (T q0 e : Nat) (C : List Nat)
    (hC : ∀ v ∈ C, v ≤ 18) (hq0 : T ≤ q0)
    (hret : wordIter T (template 0 q0 C) = template 0 (q0 + e) C) :
    8 ∣ T ∧ T = 80 * e := by
  have hphase := reference_phase_return T q0 e C hC hq0 hret
  have hperiod := eight_dvd_of_phase_return T hphase
  exact ⟨hperiod,
    reference_period_eq_eighty_gain T q0 e C hC hperiod hq0 hret⟩

theorem shielded_reference_phase_return
    (qmin T : Nat) (hshield : P8SharpShield.RawShield qmin T)
    (C : List Nat) (hC : ∀ v ∈ C, v ≤ 18)
    (q0 e : Nat) (hq0 : qmin ≤ q0)
    (hret : wordIter T (template 0 q0 C) = template 0 (q0 + e) C) :
    phaseIter 0 T = 0 := by
  obtain ⟨D, _, hend⟩ := hshield C hC q0 hq0 T (by omega)
  exact template_phase_injective
    (phaseIter 0 T) 0 1 (q0 + e) D C (hend.symm.trans hret)

theorem shielded_reference_clock
    (qmin T : Nat) (hshield : P8SharpShield.RawShield qmin T)
    (C : List Nat) (hC : ∀ v ∈ C, v ≤ 18)
    (q0 e : Nat) (hq0 : qmin ≤ q0)
    (hret : wordIter T (template 0 q0 C) = template 0 (q0 + e) C) :
    8 ∣ T ∧ T = 80 * e := by
  have hphase :=
    shielded_reference_phase_return qmin T hshield C hC q0 e hq0 hret
  have hperiod := eight_dvd_of_phase_return T hphase
  exact ⟨hperiod,
    shielded_reference_period_eq_eighty_gain
      qmin T hshield C hC q0 e hq0 hperiod hret⟩

#print axioms cap_prefix_two_injective
#print axioms template_take_two
#print axioms template_phase_injective
#print axioms eight_dvd_of_phase_return
#print axioms reference_phase_return
#print axioms reference_clock
#print axioms shielded_reference_phase_return
#print axioms shielded_reference_clock
end P8ReturnReachability

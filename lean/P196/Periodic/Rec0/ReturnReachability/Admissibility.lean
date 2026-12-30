import P196.Periodic.Rec0.ReturnReachability.Phase
import P196.Periodic.Rec0.SharpShield.Prefix

/-! A positive-time literal return supplies its own coefficient bound
through the existing bound on actual wordStep outputs. The zero-time
case is handled separately by list length. No return is supplied. -/
namespace P8ReturnReachability
open Agent120.Neutral LatticeBand P8UniversalPump

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

theorem raw_return_centre_bounded
    (T q0 e : Nat) (C : List Nat) (hT : 0 < T)
    (hret : wordIter T (template 0 q0 C) = template 0 (q0 + e) C) :
    ∀ v ∈ C, v ≤ 18 := by
  cases T with
  | zero => omega
  | succ n =>
      have hb :
          ∀ v ∈ wordIter (n + 1) (template 0 q0 C), v ≤ 18 :=
        P8SharpShield.wordStep_bounded _
      rw [hret] at hb
      intro v hv
      exact hb v (by simp [template, hv])

/-- Every positive-time literal rec0 return has a symmetric centre.
No coefficient bound, shield, reserve or prescribed phase is assumed. -/
theorem raw_return_centre_symmetric
    (T q0 e : Nat) (C : List Nat) (hT : 0 < T)
    (hret : wordIter T (template 0 q0 C) =
      template 0 (q0 + e) C) :
    C.reverse = C := by
  cases T with
  | zero => omega
  | succ n =>
      have hs :
          (wordIter (n + 1) (template 0 q0 C)).reverse =
            wordIter (n + 1) (template 0 q0 C) := by
        simpa only [wordIter, wordStep] using
          (pairs_reverse
            (digits 10
              (val 10 (wordIter n (template 0 q0 C)))))
      rw [hret] at hs
      apply template_injective_core (0 : Fin 8) (q0 + e)
      simpa only [
        template, List.reverse_append, reverse_rp,
        List.reverse_reverse, List.append_assoc
      ] using hs

theorem zero_time_return_gain
    (q0 e : Nat) (C : List Nat)
    (hret : wordIter 0 (template 0 q0 C) = template 0 (q0 + e) C) :
    e = 0 := by
  have hlen := congrArg List.length hret
  simp only [
    wordIter, template, List.length_append, length_rp,
    List.length_reverse, (phase_bounds (0 : Fin 8)).1,
    (phase_bounds (0 : Fin 8)).2.1
  ] at hlen
  omega

theorem reference_clock_of_raw_return
    (T q0 e : Nat) (C : List Nat) (hq0 : T ≤ q0)
    (hret : wordIter T (template 0 q0 C) = template 0 (q0 + e) C) :
    8 ∣ T ∧ T = 80 * e := by
  by_cases hT : T = 0
  · subst T
    have he := zero_time_return_gain q0 e C hret
    exact ⟨Nat.dvd_zero 8, by simp [he]⟩
  · have hC := raw_return_centre_bounded T q0 e C (by omega) hret
    exact reference_clock T q0 e C hC hq0 hret

theorem shielded_reference_clock_of_raw_return
    (qmin T : Nat) (hshield : P8SharpShield.RawShield qmin T)
    (C : List Nat) (q0 e : Nat) (hq0 : qmin ≤ q0)
    (hret : wordIter T (template 0 q0 C) = template 0 (q0 + e) C) :
    8 ∣ T ∧ T = 80 * e := by
  by_cases hT : T = 0
  · subst T
    have he := zero_time_return_gain q0 e C hret
    exact ⟨Nat.dvd_zero 8, by simp [he]⟩
  · have hC := raw_return_centre_bounded T q0 e C (by omega) hret
    exact shielded_reference_clock
      qmin T hshield C hC q0 e hq0 hret

theorem shielded_return_lychrel_of_raw_return
    (qmin T : Nat) (hshield : P8SharpShield.RawShield qmin T)
    (C : List Nat) (q0 e : Nat) (hq0 : qmin ≤ q0) (hT : 0 < T)
    (hret : wordIter T (template 0 q0 C) = template 0 (q0 + e) C) :
    0 < val 10 (template 0 q0 C) ∧
      Lychrel 10 (val 10 (template 0 q0 C)) := by
  have hC := raw_return_centre_bounded T q0 e C hT hret
  have hphase :=
    shielded_reference_phase_return
      qmin T hshield C hC q0 e hq0 hret
  exact P8SharpShield.reference_return_lychrel
    qmin T hshield C hC q0 e hq0 hT hphase hret

#print axioms raw_return_centre_bounded
#print axioms raw_return_centre_symmetric
#print axioms zero_time_return_gain
#print axioms reference_clock_of_raw_return
#print axioms shielded_reference_clock_of_raw_return
#print axioms shielded_return_lychrel_of_raw_return
end P8ReturnReachability

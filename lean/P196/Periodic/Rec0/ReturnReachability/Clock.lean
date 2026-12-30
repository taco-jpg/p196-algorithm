import P196.Periodic.Rec0.SharpShield.Lift

/-! Exact period/gain accounting for rec0 returns.
Physical steps and lifting are imported unchanged. The earlier paper
overflow accounting is credited to P8Rec0_T14_Refund_Ledger.md. -/
namespace P8ReturnReachability
open Agent120.Neutral LatticeBand P8UniversalPump

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

theorem marker_length (t : Fin 8) :
    (marker t).length = if t.val % 2 = 0 then 1 else 0 := by
  have h : ∀ t : Fin 8,
      (marker t).length = if t.val % 2 = 0 then 1 else 0 := by
    decide +kernel
  exact h t

theorem nextCore_length (t : Fin 8) (C : List Nat) :
    (nextCore t C).length = C.length + 40 + (marker t).length := by
  simp only [
    nextCore, pairs, List.length_zipWith, List.length_reverse, Nat.min_self,
    coreDigits, List.length_append, lowTile, norm_length,
    List.length_reverse, (phase_bounds t).2.1
  ]
  omega

theorem marker_phaseIter_zero_length (n : Nat) :
    (marker (phaseIter 0 n)).length =
      if n % 2 = 0 then 1 else 0 := by
  rw [marker_length]
  have hp : (phaseIter 0 n).val % 2 = n % 2 := by
    rw [phaseIter_val]
    omega
  rw [hp]

theorem coreIter_zero_length (C : List Nat) (n : Nat) :
    (coreIter 0 C n).length = C.length + 40 * n + (n + 1) / 2 := by
  induction n with
  | zero => simp [coreIter]
  | succ n ih =>
      rw [coreIter, nextCore_length, ih, marker_phaseIter_zero_length]
      split <;> omega

theorem reference_period_eq_eighty_gain
    (T q0 e : Nat) (C : List Nat)
    (hC : ∀ v ∈ C, v ≤ 18)
    (hperiod : 8 ∣ T) (hq0 : T ≤ q0)
    (hret : wordIter T (template 0 q0 C) = template 0 (q0 + e) C) :
    T = 80 * e := by
  have hcore := reference_core_return 0 T q0 e C hC
    (phaseIter_period 0 T hperiod) hq0 hret
  have hlen := congrArg List.length hcore
  simp only [
    coreIter_zero_length, List.length_append, length_rp,
    List.length_reverse, (phase_bounds (0 : Fin 8)).2.1
  ] at hlen
  have hmod : T % 8 = 0 := Nat.mod_eq_zero_of_dvd hperiod
  omega

theorem shielded_reference_period_eq_eighty_gain
    (qmin T : Nat) (hshield : P8SharpShield.RawShield qmin T)
    (C : List Nat) (hC : ∀ v ∈ C, v ≤ 18)
    (q0 e : Nat) (hq0 : qmin ≤ q0) (hperiod : 8 ∣ T)
    (hret : wordIter T (template 0 q0 C) = template 0 (q0 + e) C) :
    T = 80 * e := by
  have hphase := phaseIter_period 0 T hperiod
  have hwide :
      wordIter T (template 0 (q0 + T) C) =
        template 0 (q0 + T + e) C :=
    P8SharpShield.reference_return_all_widths
      qmin T hshield C hC q0 e hq0 hphase hret
      (q0 + T) (by omega)
  exact reference_period_eq_eighty_gain T (q0 + T) e C hC
    hperiod (by omega) hwide

theorem clock240_of_six_divides
    {T e : Nat} (hclock : T = 80 * e) (hsix : 6 ∣ T) :
    240 ∣ T ∧ 3 ∣ e := by
  have hmod : T % 6 = 0 := Nat.mod_eq_zero_of_dvd hsix
  constructor
  · apply Nat.dvd_of_mod_eq_zero
    omega
  · apply Nat.dvd_of_mod_eq_zero
    omega

#print axioms marker_length
#print axioms nextCore_length
#print axioms marker_phaseIter_zero_length
#print axioms coreIter_zero_length
#print axioms reference_period_eq_eighty_gain
#print axioms shielded_reference_period_eq_eighty_gain
#print axioms clock240_of_six_divides
end P8ReturnReachability

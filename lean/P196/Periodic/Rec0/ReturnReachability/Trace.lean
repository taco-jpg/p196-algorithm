import P196.Periodic.Rec0.ReturnReachability.Bridge

/-! A protected trajectory for one specific rec0 source suffices.
No universal quantification over other centres or starting reserves is needed.
Larger reserves follow by exact insertion along the retained trajectory.
The finite-trajectory insertion argument is credited to
reports/boundaries/centre-renewal/coupled-defect-packet.md and the original N10 insertion lemma.
No protected returning trajectory is supplied here. -/
namespace P8ReturnReachability
open Agent120.Neutral LatticeBand P8UniversalPump

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

/-- Only the actual trajectory of this particular source is protected. -/
def TraceShield (q T : Nat) (C : List Nat) : Prop :=
  ∀ n : Nat, n ≤ T →
    ∃ D : List Nat, (∀ v ∈ D, v ≤ 18) ∧
      wordIter n (template 0 q C) = template (phaseIter 0 n) 1 D

/-- Exact insertion along one protected source trajectory.
The physical one-step theorem and template cancellation are reused. -/
theorem trace_finite_lift
    (q T : Nat) (C : List Nat) (htrace : TraceShield q T C)
    (n : Nat) (hn : n ≤ T) :
    ∃ D : List Nat, (∀ v ∈ D, v ≤ 18) ∧
      wordIter n (template 0 q C) = template (phaseIter 0 n) 1 D ∧
      ∀ k : Nat, wordIter n (template 0 (q + k) C) =
        template (phaseIter 0 n) (k + 1) D := by
  induction n with
  | zero =>
      obtain ⟨D, hD, hbase⟩ := htrace 0 hn
      refine ⟨D, hD, hbase, ?_⟩
      intro k
      have h := (P8SharpShield.template_add_iff 0 q 1 k C D).mpr hbase
      simpa only [wordIter, phaseIter, Nat.add_comm 1 k] using h
  | succ n ih =>
      obtain ⟨D, hD, hbase, hall⟩ := ih (by omega)
      obtain ⟨E, hE, hnext⟩ := htrace (n + 1) hn
      have hbridge :
          template (phaseIter 0 (n + 1)) 0 (nextCore (phaseIter 0 n) D) =
            template (phaseIter 0 (n + 1)) 1 E := by
        have hstep : wordStep (template (phaseIter 0 n) 1 D) =
            template (nextPhase (phaseIter 0 n)) 0
              (nextCore (phaseIter 0 n) D) :=
          actual_pair_step (phaseIter 0 n) 0 D hD
        rw [wordIter, hbase, hstep] at hnext
        exact hnext
      refine ⟨E, hE, hnext, ?_⟩
      intro k
      rw [wordIter, hall k]
      have hstep : wordStep (template (phaseIter 0 n) (k + 1) D) =
          template (nextPhase (phaseIter 0 n)) k
            (nextCore (phaseIter 0 n) D) :=
        actual_pair_step (phaseIter 0 n) k D hD
      rw [hstep]
      have h :=
        (P8SharpShield.template_add_iff (phaseIter 0 (n + 1)) 0 1 k
          (nextCore (phaseIter 0 n) D) E).mpr hbridge
      simpa only [Nat.zero_add, Nat.add_comm 1 k] using h

theorem trace_reference_phase_return
    (q T e : Nat) (C : List Nat) (htrace : TraceShield q T C)
    (hret : wordIter T (template 0 q C) = template 0 (q + e) C) :
    phaseIter 0 T = 0 := by
  obtain ⟨D, _, hend⟩ := htrace T (by omega)
  exact template_phase_injective
    (phaseIter 0 T) 0 1 (q + e) D C (hend.symm.trans hret)

theorem trace_return_all_widths
    (q T e : Nat) (C : List Nat) (htrace : TraceShield q T C)
    (hret : wordIter T (template 0 q C) = template 0 (q + e) C)
    (k : Nat) :
    wordIter T (template 0 (q + k) C) =
      template 0 (q + k + e) C := by
  have hphase := trace_reference_phase_return q T e C htrace hret
  obtain ⟨D, _, hbase, hall⟩ :=
    trace_finite_lift q T C htrace T (by omega)
  rw [hphase] at hbase hall
  have hcentre : template 0 1 D = template 0 (q + e) C :=
    hbase.symm.trans hret
  have h :=
    (P8SharpShield.template_add_iff 0 1 (q + e) k D C).mpr hcentre
  have harith : q + e + k = q + k + e := by omega
  exact (hall k).trans
    (by simpa only [Nat.add_comm 1 k, harith] using h)

theorem trace_reference_clock
    (q T e : Nat) (C : List Nat) (htrace : TraceShield q T C)
    (hret : wordIter T (template 0 q C) = template 0 (q + e) C) :
    8 ∣ T ∧ T = 80 * e := by
  have hwide := trace_return_all_widths q T e C htrace hret T
  exact reference_clock_of_raw_return T (q + T) e C (by omega) hwide

theorem trace_intersection_period240
    (q T e : Nat) (C : List Nat) (htrace : TraceShield q T C)
    (hret : wordIter T (template 0 q C) = template 0 (q + e) C)
    (n t : Nat)
    (hjoin : Lychrel196.orbit (seed q C) n = Lychrel196.orbit 196 t) :
    240 ∣ T ∧ 3 ∣ e := by
  exact clock240_of_six_divides
    (trace_reference_clock q T e C htrace hret).2
    (raw_return_time_divisible_six T q e C hret
      (seed_not_dvd3_of_orbit_intersection q C n t hjoin))

theorem trace_return_blocks
    (q T e : Nat) (C : List Nat) (htrace : TraceShield q T C)
    (hret : wordIter T (template 0 q C) = template 0 (q + e) C)
    (k : Nat) :
    wordIter (k * T) (template 0 q C) = template 0 (q + k * e) C := by
  induction k with
  | zero => simp only [Nat.zero_mul, Nat.add_zero, wordIter]
  | succ k ih =>
      rw [Nat.succ_mul, wordIter_add, ih]
      have h := trace_return_all_widths q T e C htrace hret (k * e)
      simpa only [Nat.succ_mul, Nat.add_assoc] using h

theorem trace_return_safe
    (q T e : Nat) (C : List Nat) (htrace : TraceShield q T C)
    (hret : wordIter T (template 0 q C) = template 0 (q + e) C)
    (hT : 0 < T) (n : Nat) :
    ¬ IsPal 10 (val 10 (wordIter n (template 0 q C))) := by
  let k := n / T
  let r := n % T
  have hr : r < T := Nat.mod_lt n hT
  have hnr : n = k * T + r := by
    dsimp [k, r]
    simpa only [Nat.mul_comm] using (Nat.div_add_mod n T).symm
  have hblocks := trace_return_blocks q T e C htrace hret k
  obtain ⟨D, hD, _, hall⟩ := trace_finite_lift q T C htrace r (by omega)
  rw [hnr, wordIter_add, hblocks, hall (k * e)]
  exact template_safe (phaseIter 0 r) (k * e) D hD

/-- One finite protected trajectory and its positive-time complete return
give a positive ordinary Lychrel seed at the original reserve. -/
theorem trace_return_lychrel
    (q T e : Nat) (C : List Nat) (htrace : TraceShield q T C)
    (hret : wordIter T (template 0 q C) = template 0 (q + e) C)
    (hT : 0 < T) :
    0 < val 10 (template 0 q C) ∧ Lychrel 10 (val 10 (template 0 q C)) := by
  have hC := raw_return_centre_bounded T q e C hT hret
  constructor
  · exact template_positive 0 q C hC
  · intro n
    rw [P8UniversalPump.orbit_wordIter]
    exact trace_return_safe q T e C htrace hret hT n

#print axioms trace_finite_lift
#print axioms trace_reference_phase_return
#print axioms trace_return_all_widths
#print axioms trace_reference_clock
#print axioms trace_intersection_period240
#print axioms trace_return_blocks
#print axioms trace_return_safe
#print axioms trace_return_lychrel
end P8ReturnReachability

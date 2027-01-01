import P196.OriginalMotifFourObstruction
import P196.OriginalModNinePhase

/-!
A control-phase cycle in exact original MotifDynamics has an affine copy
offset and an affine full-coefficient mass. Three cycles therefore give a
mass midpoint identity. Exact numeric entry into the literal 196 orbit,
together with its accepted modulo9 phase law, forces an even cycle length.
The original no-four and no-six frame-return obstructions then give length
at least eight.

Control-phase equality is explicit: equality of two Frame values alone does
not repeat an itinerary. No safety, Low, rank, stock-color, or certificate
existence premise is introduced. The supplied-row endpoint retains the
original n-to-n+1 representation shift.
-/
namespace P196.OriginalMotif196PeriodBound

open DecimalDigits FoldedDecimal OverflowCarryNormalization
open Agent107.FoldedTransducer
open Agent104.DFASafety.FinitePrefixCertificate
open P196.OriginalMotifCertificate
open P196.OriginalMotifPrefixCycle
open P196.OriginalArithmeticGuard (V V_foldPrefix value_stepWord)
open P196.Direct196Overflow.Population (phase)

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

private theorem state_offset {p : Nat} (C : MotifDynamics p)
    (i : Fin p) (k t : Nat) :
    certificateState C i k t =
      ((certificateState C i 0 t).1, (certificateState C i 0 t).2 + k) := by
  induction t with
  | zero => simp only [certificateState, Nat.zero_add]
  | succ t ih =>
    have hs := congrArg
      (fun s : Fin p × Nat =>
        (C.next s.1, s.2 + (C.edge s.1).added)) ih
    calc
      certificateState C i k (t + 1) =
          (C.next (certificateState C i 0 t).1,
            ((certificateState C i 0 t).2 + k) +
              (C.edge (certificateState C i 0 t).1).added) := hs
      _ = ((certificateState C i 0 (t + 1)).1,
          (certificateState C i 0 (t + 1)).2 + k) := by
        apply Prod.ext
        · rfl
        · change ((certificateState C i 0 t).2 + k) +
              (C.edge (certificateState C i 0 t).1).added =
            ((certificateState C i 0 t).2 +
              (C.edge (certificateState C i 0 t).1).added) + k
          omega

private theorem state_add {p : Nat} (C : MotifDynamics p)
    (i : Fin p) (k m n : Nat) :
    certificateState C i k (m + n) =
      certificateState C (certificateState C i k m).1
        (certificateState C i k m).2 n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Nat.add_succ]
    exact congrArg
      (fun s : Fin p × Nat =>
        (C.next s.1, s.2 + (C.edge s.1).added)) ih

private theorem phase_independent {p : Nat} (C : MotifDynamics p)
    (i : Fin p) (k a t : Nat) :
    (certificateState C i k t).1 = (certificateState C i a t).1 := by
  rw [state_offset C i k t, state_offset C i a t]

/-- Actual control-phase equality repeats the itinerary at every cycle.
The gain is exactly the nonnegative offset accumulated from initial offset
zero; no equality of distinct Frame values is used to infer phase equality. -/
theorem motif_phase_cycle_states {p : Nat} (C : MotifDynamics p)
    (i : Fin p) (k t : Nat)
    (hphase : (certificateState C i k t).1 = i) :
    ∀ j, certificateState C i k (t * j) =
      (i, k + (certificateState C i 0 t).2 * j) := by
  let G := (certificateState C i 0 t).2
  have hzero : (certificateState C i 0 t).1 = i := by
    rw [state_offset C i k t] at hphase
    exact hphase
  intro j
  change certificateState C i k (t * j) = (i, k + G * j)
  induction j with
  | zero => simp only [Nat.mul_zero, certificateState, Nat.add_zero]
  | succ j ih =>
    rw [Nat.mul_succ, state_add, ih, state_offset]
    simp only [hzero]
    apply Prod.ext
    · rfl
    · change G + (k + G * j) = k + G * (j + 1)
      simp only [Nat.mul_succ]
      omega

/-- Literal private adapters from the accepted original period-parity source. -/
private theorem nat_sum_append (xs ys : List Nat) :
    (xs++ys).sum=xs.sum+ys.sum := by
  induction xs with
  | nil =>
      simp only [List.nil_append,List.sum_nil,Nat.zero_add]
  | cons a xs ih =>
      simp only [List.cons_append,List.sum_cons,ih,Nat.add_assoc]

private theorem nat_sum_reverse (xs : List Nat) :
    xs.reverse.sum=xs.sum := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
      rw [List.reverse_cons,nat_sum_append,ih]
      simp only [List.sum_cons,List.sum_nil,Nat.add_zero]
      exact Nat.add_comm _ _

private theorem motifPower_sum (B : List Nat) (n : Nat) :
    (motifPower B n).sum = n * B.sum := by
  induction n with
  | zero => simp only [motifPower, List.sum_nil, Nat.zero_mul]
  | succ n ih =>
    rw [motifPower, nat_sum_append, ih, Nat.succ_mul]
    exact Nat.add_comm _ _

private theorem frame_mass (f : Frame) (k : Nat) :
    (fullCoefficients (f.word k)).sum =
      2 * (f.left.sum + (k + 1) * f.motif.sum + f.right.sum) +
        f.center.toList.sum := by
  simp only [fullCoefficients, Frame.word, nat_sum_append, nat_sum_reverse,
    motifPower_sum]
  omega

private theorem frame_mass_midpoint (f : Frame) (k G : Nat) :
    (fullCoefficients (f.word k)).sum +
      (fullCoefficients (f.word (k + 2 * G))).sum =
    2 * (fullCoefficients (f.word (k + G))).sum := by
  rw [frame_mass, frame_mass, frame_mass]
  simp only [Nat.add_mul, Nat.mul_assoc, Nat.one_mul]
  omega

private theorem cycle_mass_midpoint {p : Nat} (C : MotifDynamics p)
    (i : Fin p) (k t : Nat)
    (hphase : (certificateState C i k t).1 = i) :
    (fullCoefficients ((C.frame i).word k)).sum +
      (fullCoefficients
        ((C.frame (certificateState C i k (2 * t)).1).word
          (certificateState C i k (2 * t)).2)).sum =
    2 * (fullCoefficients
      ((C.frame (certificateState C i k t).1).word
        (certificateState C i k t).2)).sum := by
  let G := (certificateState C i 0 t).2
  have h1 : certificateState C i k t = (i, k + G) := by
    simpa only [Nat.mul_one] using
      motif_phase_cycle_states C i k t hphase 1
  have h2 : certificateState C i k (2 * t) = (i, k + 2 * G) := by
    have hs := motif_phase_cycle_states C i k t hphase 2
    change certificateState C i k (t * 2) = (i, k + G * 2) at hs
    simpa only [Nat.mul_comm t 2, Nat.mul_comm G 2] using hs
  rw [h1, h2]
  exact frame_mass_midpoint (C.frame i) k G

private theorem list_value_mod9 (xs : List Nat) :
    value (fun j => xs.getD j 0) xs.length % 9 = xs.sum % 9 := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    change value (fun j => (a :: xs).getD j 0) (xs.length + 1) % 9 =
      (a + xs.sum) % 9
    rw [value_shift]
    simp only [List.getD_cons_zero, List.getD_cons_succ]
    have hmul :
        (10 * value (fun j => xs.getD j 0) xs.length) % 9 =
          value (fun j => xs.getD j 0) xs.length % 9 := by omega
    rw [Nat.add_mod, hmul, ih]
    exact (Nat.add_mod a xs.sum 9).symm

private theorem word_mass_mod9 (w : Word) :
    V w % 9 = (fullCoefficients w).sum % 9 :=
  list_value_mod9 (fullCoefficients w)

private theorem state_value {p : Nat} (C : MotifDynamics p)
    (i : Fin p) (k : Nat) :
    ∀ t,
      V ((C.frame (certificateState C i k t).1).word
        (certificateState C i k t).2) =
      Lychrel196.orbit (V ((C.frame i).word k)) t := by
  intro t
  induction t with
  | zero => rfl
  | succ t ih =>
    have he := motif_edge_sound (C.edge (certificateState C i k t).1)
      (certificateState C i k t).2
    change
      V ((C.frame (C.next (certificateState C i k t).1)).word
        ((certificateState C i k t).2 +
          (C.edge (certificateState C i k t).1).added)) =
      Lychrel196.step (Lychrel196.orbit (V ((C.frame i).word k)) t)
    rw [← he.2, value_stepWord _ he.1, ih]

private theorem actual_state_mass_phase {p : Nat} (C : MotifDynamics p)
    (i : Fin p) (k n : Nat)
    (hactual : V ((C.frame i).word k) = Lychrel196.orbit 196 n)
    (t : Nat) :
    (fullCoefficients
      ((C.frame (certificateState C i k t).1).word
        (certificateState C i k t).2)).sum % 9 = phase (n + t) := by
  calc
    _ = V ((C.frame (certificateState C i k t).1).word
        (certificateState C i k t).2) % 9 := (word_mass_mod9 _).symm
    _ = Lychrel196.orbit (V ((C.frame i).word k)) t % 9 :=
      congrArg (fun x : Nat => x % 9) (state_value C i k t)
    _ = Lychrel196.orbit 196 (n + t) % 9 := by
      rw [hactual, ← LychrelCertificates.orbit_add]
    _ = phase (n + t) := P196.OriginalModNinePhase.orbit_value_phase (n + t)

/-- Exact numeric entry is sufficient. The finite original edge itinerary
preserves the SAME numeric orbit, and its three returned phase samples have
zero second difference in full-coefficient mass. -/
theorem actual196_motif_phase_period_even {p : Nat} (C : MotifDynamics p)
    (i : Fin p) (k n t : Nat)
    (hactual : V ((C.frame i).word k) = Lychrel196.orbit 196 n)
    (hphase : (certificateState C i k t).1 = i) :
    t % 2 = 0 := by
  have hm := congrArg (fun x : Nat => x % 9)
    (cycle_mass_midpoint C i k t hphase)
  have h0 := actual_state_mass_phase C i k n hactual 0
  have h1 := actual_state_mass_phase C i k n hactual t
  have h2 := actual_state_mass_phase C i k n hactual (2 * t)
  simp only [certificateState, Nat.add_zero] at h0
  change
    ((fullCoefficients ((C.frame i).word k)).sum +
      (fullCoefficients
        ((C.frame (certificateState C i k (2 * t)).1).word
          (certificateState C i k (2 * t)).2)).sum) % 9 =
    (2 * (fullCoefficients
      ((C.frame (certificateState C i k t).1).word
        (certificateState C i k t).2)).sum) % 9 at hm
  rw [Nat.add_mod, Nat.mul_mod, h0, h2, h1] at hm
  have hmid :
      (phase n + phase (n + 2 * t)) % 9 =
        (2 * phase (n + t)) % 9 := by
    simpa only [show 2 % 9 = 2 by decide] using hm
  exact P196.OriginalModNinePhase.phase_midpoint_even n t hmid

/-- A positive original196 control-phase cycle has length at least eight.
The exclusion of two steps uses three repetitions of the actual phase cycle,
not a repeated-Frame assumption at unrelated controls. -/
theorem actual196_motif_phase_period_at_least_eight {p : Nat}
    (C : MotifDynamics p) (i : Fin p) (k n t : Nat)
    (ht : 0 < t)
    (hactual : V ((C.frame i).word k) = Lychrel196.orbit 196 n)
    (hphase : (certificateState C i k t).1 = i) :
    8 ≤ t := by
  have heven := actual196_motif_phase_period_even C i k n t hactual hphase
  have hphase2 : (certificateState C i 2 t).1 = i :=
    (phase_independent C i 2 k t).trans hphase
  have hnot4 : t ≠ 4 := by
    intro ht4
    rw [ht4] at hphase2
    exact P196.OriginalMotifFourObstruction.motif_dynamics_no_four_return C i
      (congrArg C.frame hphase2)
  have hnot6 : t ≠ 6 := by
    intro ht6
    rw [ht6] at hphase2
    exact P196.OriginalMotifPositiveReturn.motif_dynamics_no_six_frame_return C i
      (congrArg C.frame hphase2)
  have hnot2 : t ≠ 2 := by
    intro ht2
    have hs := motif_phase_cycle_states C i 2 t hphase2 3
    have hp := congrArg (fun s : Fin p × Nat => s.1) hs
    rw [ht2] at hp
    exact P196.OriginalMotifPositiveReturn.motif_dynamics_no_six_frame_return C i
      (congrArg C.frame hp)
  omega

/-- Original supplied-row entry, with the explicit one-step numeric shift:
column sums of row n evaluate to numeric row n+1. Width, true center, and all
edge paths remain those of the unchanged foldPrefix and MotifDynamics. -/
theorem supplied_actual196_motif_phase_period_at_least_eight {p : Nat}
    (C : MotifDynamics p) (i : Fin p) (k n t L : Nat)
    (d q : Nat → Nat)
    (hcan : Canonical (Lychrel196.orbit 196 n) d L)
    (hrep : ∀ j, j < L → columnSum d L j = q j)
    (ha : Admissible L q)
    (hentry : foldPrefix L q = (C.frame i).word k)
    (ht : 0 < t)
    (hphase : (certificateState C i k t).1 = i) :
    8 ≤ t := by
  have hactual :
      V ((C.frame i).word k) = Lychrel196.orbit 196 (n + 1) := by
    rw [← hentry, V_foldPrefix ha]
    exact (step_eq_word_value (Lychrel196.orbit 196 n) d q L hcan hrep).symm
  exact actual196_motif_phase_period_at_least_eight
    C i k (n + 1) t ht hactual hphase

#print axioms P196.OriginalMotif196PeriodBound.motif_phase_cycle_states
#print axioms P196.OriginalMotif196PeriodBound.actual196_motif_phase_period_even
#print axioms P196.OriginalMotif196PeriodBound.actual196_motif_phase_period_at_least_eight
#print axioms P196.OriginalMotif196PeriodBound.supplied_actual196_motif_phase_period_at_least_eight

end P196.OriginalMotif196PeriodBound

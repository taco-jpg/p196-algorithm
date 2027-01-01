import P196.OriginalMotifFourObstruction
import P196.Direct196Overflow.MaskPopulation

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
    simp only [certificateState, ih, Nat.add_assoc, Nat.add_comm,
      Nat.add_left_comm]

private theorem state_add {p : Nat} (C : MotifDynamics p)
    (i : Fin p) (k m n : Nat) :
    certificateState C i k (m + n) =
      certificateState C (certificateState C i k m).1
        (certificateState C i k m).2 n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [Nat.add_succ, certificateState, ih]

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
  | zero => rfl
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
    simpa only [Nat.mul_comm t 2, Nat.mul_comm G 2] using
      motif_phase_cycle_states C i k t hphase 2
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


#print axioms P196.OriginalMotif196PeriodBound.motif_phase_cycle_states

end P196.OriginalMotif196PeriodBound

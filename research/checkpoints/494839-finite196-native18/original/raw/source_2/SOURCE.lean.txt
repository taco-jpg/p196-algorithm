import P196.OriginalMotifCarryCoefficient

/-!
Exact finite returned-path restriction on the original reflected-carry trace.
Every edge is the unchanged full MotifEdge, including both caps, all ports,
the terminal rule, the true center, and the exact copy gain.
Only the complete Frame return is assumed; no repeated control schedule,
actual196 occurrence, safety certificate, or vanishing correction is inferred.
The trace is the existing three-value probe of the FULL original carry word.
A right-cap-only decomposition or a uniform sign law is not assumed.
SOURCE_ONLY_UNCOMPILED. No source, kernel, native, or grid execution.
-/
namespace P196.OriginalMotifCycleCarry

open P196.OriginalMotifCertificate
open P196.OriginalMotifCycleBudget
open P196.OriginalMotifGeometricValue
open P196.OriginalMotifCarryCoefficient

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

/-- Actual overflow selects the original numeric multiplier, at every step. -/
def overflowProduct (h : Nat → Nat) : Nat → Int
  | 0 => 1
  | n + 1 =>
      ((if h n = 0 then 2 else 11 : Nat) : Int) * overflowProduct h n

/-- The complete positional carry correction, with its actual accumulated
copy shift and all later overflow multipliers retained recursively. -/
def weightedCarryTrace (T : Int) (f : Nat → Frame)
    (h g : Nat → Nat) : Nat → Int
  | 0 => 0
  | n + 1 =>
      ((if h n = 0 then 2 else 11 : Nat) : Int) *
        weightedCarryTrace T f h g n +
      ((if h n = 0 then 1 else 10 : Nat) : Int) *
        T ^ budgetSum g n * quadraticProbe T (reflectedCarryValue (f n))

/- Literal elementary Int-power adapter from the GeometricValue source;
the original private constant is not imported. -/
private theorem int_pow_add (a : Int) (m n : Nat) :
    a ^ (m + n) = a ^ m * a ^ n := by
  induction n with
  | zero => simp only [Nat.add_zero, Int.pow_zero, Int.mul_one]
  | succ n ih =>
      rw [Nat.add_succ, Int.pow_succ, ih, Int.pow_succ, Int.mul_assoc]

private theorem scaled_edge {a b : Frame} (e : MotifEdge a b) (n : Nat) :
    let T : Int := 10 ^ a.motif.length
    let D : Int := (if e.overflow = 0 then 1 else 10 : Nat)
    let F : Int := (if e.overflow = 0 then 2 else 11 : Nat)
    (10 : Int) ^ b.left.length * centralDefect b *
        T ^ ((n + e.added) + 1) * T * ((T - 1) * (T - 1)) +
      99 * (T - 1) *
        (D * T ^ n * quadraticProbe T (reflectedCarryValue a)) =
      F * ((10 : Int) ^ a.left.length * centralDefect a *
        T ^ (n + 1) * T * ((T - 1) * (T - 1))) := by
  let T : Int := 10 ^ a.motif.length
  let D : Int := (if e.overflow = 0 then 1 else 10 : Nat)
  let F : Int := (if e.overflow = 0 then 2 else 11 : Nat)
  have he := motif_edge_middle_transport e
  change (10 : Int) ^ b.left.length * centralDefect b *
      T ^ (e.added + 1) * T * ((T - 1) * (T - 1)) +
    99 * D * (T - 1) * quadraticProbe T (reflectedCarryValue a) =
      F * ((10 : Int) ^ a.left.length * centralDefect a *
        T * T * ((T - 1) * (T - 1))) at he
  have hx := congrArg (fun z : Int => T ^ n * z) he
  dsimp only at hx
  have hb : T ^ ((n + e.added) + 1) = T ^ n * T ^ (e.added + 1) := by
    rw [Nat.add_assoc, int_pow_add]
  have ha : T ^ (n + 1) = T ^ n * T := Int.pow_succ T n
  change (10 : Int) ^ b.left.length * centralDefect b *
      T ^ ((n + e.added) + 1) * T * ((T - 1) * (T - 1)) +
    99 * (T - 1) *
      (D * T ^ n * quadraticProbe T (reflectedCarryValue a)) =
    F * ((10 : Int) ^ a.left.length * centralDefect a *
      T ^ (n + 1) * T * ((T - 1) * (T - 1)))
  rw [hb, ha]
  simpa only [Int.mul_add, Int.mul_assoc, Int.mul_left_comm, Int.mul_comm,
    Int.mul_one, Int.one_mul] using hx

/-- A complete returned Frame imposes this exact finite carry equation.
All finite caps and true centers remain inside the supplied Frames and
original reflectedCarryValue. The weighted correction is not discarded. -/
theorem returned_cycle_carry_trace
    (p : Nat) (f : Nat → Frame)
    (e : ∀ j, j < p → MotifEdge (f j) (f (j + 1)))
    (hreturn : f p = f 0)
    (h g : Nat → Nat)
    (hh : ∀ j (hj : j < p), h j = (e j hj).overflow)
    (hg : ∀ j (hj : j < p), g j = (e j hj).added) :
    let T : Int := 10 ^ (f 0).motif.length
    let G : Nat := budgetSum g p
    99 * (T - 1) * weightedCarryTrace T f h g p =
      (overflowProduct h p - T ^ G) *
        ((10 : Int) ^ (f 0).left.length * centralDefect (f 0) *
          T * T * ((T - 1) * (T - 1))) := by
  let T : Int := 10 ^ (f 0).motif.length
  let G : Nat := budgetSum g p
  let S : Nat → Int := fun j =>
    (10 : Int) ^ (f j).left.length * centralDefect (f j) *
      T ^ (budgetSum g j + 1) * T * ((T - 1) * (T - 1))
  let B : Int :=
    (10 : Int) ^ (f 0).left.length * centralDefect (f 0) *
      T * T * ((T - 1) * (T - 1))
  have hlen : ∀ j, j ≤ p → (f j).motif.length = (f 0).motif.length := by
    intro j
    induction j with
    | zero => intro _; rfl
    | succ j ih =>
        intro hj
        exact (edge_motif_length (e j (by omega))).trans (ih (by omega))
  have hstep (j : Nat) (hj : j < p) :
      S (j + 1) +
        99 * (T - 1) *
          (((if h j = 0 then 1 else 10 : Nat) : Int) *
            T ^ budgetSum g j *
              quadraticProbe T (reflectedCarryValue (f j))) =
        ((if h j = 0 then 2 else 11 : Nat) : Int) * S j := by
    have he := scaled_edge (e j hj) (budgetSum g j)
    dsimp only at he
    rw [hlen j (by omega), ← hg j hj, ← hh j hj] at he
    simpa only [S, budgetSum] using he
  have hfinite : ∀ n, n ≤ p →
      S n + 99 * (T - 1) * weightedCarryTrace T f h g n =
        overflowProduct h n * S 0 := by
    intro n
    induction n with
    | zero =>
        intro _
        simp only [weightedCarryTrace, overflowProduct, Int.mul_zero,
          Int.add_zero, Int.one_mul]
    | succ n ih =>
        intro hn
        have hs := hstep n (by omega)
        have hp := ih (by omega)
        let F : Int := (if h n = 0 then 2 else 11 : Nat)
        let C : Int :=
          ((if h n = 0 then 1 else 10 : Nat) : Int) *
            T ^ budgetSum g n *
              quadraticProbe T (reflectedCarryValue (f n))
        change S (n + 1) +
          99 * (T - 1) * (F * weightedCarryTrace T f h g n + C) =
            (F * overflowProduct h n) * S 0
        calc
          _ = (S (n + 1) + 99 * (T - 1) * C) +
                F * (99 * (T - 1) * weightedCarryTrace T f h g n) := by
                  simp only [Int.mul_add, Int.mul_assoc, Int.mul_left_comm,
                    Int.mul_comm, Int.add_assoc, Int.add_left_comm, Int.add_comm]
          _ = F * S n +
                F * (99 * (T - 1) * weightedCarryTrace T f h g n) := by
                  rw [hs]
          _ = F * (S n + 99 * (T - 1) * weightedCarryTrace T f h g n) := by
                  rw [Int.mul_add]
          _ = F * (overflowProduct h n * S 0) := by rw [hp]
          _ = (F * overflowProduct h n) * S 0 := (Int.mul_assoc _ _ _).symm
  have hs0 : S 0 = B := by
    simp only [S, B, budgetSum, Nat.zero_add, Int.pow_succ, Int.pow_zero,
      Int.one_mul]
  have hsp : S p = T ^ G * B := by
    change (10 : Int) ^ (f p).left.length * centralDefect (f p) *
      T ^ (G + 1) * T * ((T - 1) * (T - 1)) = T ^ G * B
    rw [hreturn, Int.pow_succ]
    simp only [B, Int.mul_assoc, Int.mul_left_comm, Int.mul_comm]
  have hf := hfinite p (Nat.le_refl p)
  rw [hsp, hs0] at hf
  change 99 * (T - 1) * weightedCarryTrace T f h g p =
    (overflowProduct h p - T ^ G) * B
  rw [Int.sub_mul]
  omega

private theorem motif_scale_gt_one (a : Frame) (ha : a.motif ≠ []) :
    (1 : Int) < 10 ^ a.motif.length := by
  cases hm : a.motif.length with
  | zero =>
      have hz : a.motif = [] := List.length_eq_zero_iff.mp hm
      exact False.elim (ha hz)
  | succ n =>
      have hp : (0 : Int) < 10 ^ n := Int.pow_pos (by decide)
      rw [Int.pow_succ]
      omega

/-- Zero defect on a complete nonempty-motif return requires exact weighted
cancellation of the full positional carry probes. No local probe is assumed zero. -/
theorem zero_defect_returned_cycle_trace
    (p : Nat) (f : Nat → Frame)
    (e : ∀ j, j < p → MotifEdge (f j) (f (j + 1)))
    (hreturn : f p = f 0)
    (h g : Nat → Nat)
    (hh : ∀ j (hj : j < p), h j = (e j hj).overflow)
    (hg : ∀ j (hj : j < p), g j = (e j hj).added)
    (hnonempty : (f 0).motif ≠ [])
    (hzero : centralDefect (f 0) = 0) :
    weightedCarryTrace ((10 : Int) ^ (f 0).motif.length) f h g p = 0 := by
  have hx := returned_cycle_carry_trace p f e hreturn h g hh hg
  dsimp only at hx
  rw [hzero] at hx
  simp only [Int.mul_zero, Int.zero_mul] at hx
  have hT := motif_scale_gt_one (f 0) hnonempty
  have hc : (0 : Int) < 99 * ((10 : Int) ^ (f 0).motif.length - 1) :=
    Int.mul_pos (by decide) (by omega)
  rcases Int.mul_eq_zero.mp hx with hz | hz
  · omega
  · exact hz

private theorem multipliers_pos (h : Nat) :
    (0 : Int) < ((if h = 0 then 2 else 11 : Nat) : Int) ∧
      (0 : Int) < ((if h = 0 then 1 else 10 : Nat) : Int) := by
  by_cases hz : h = 0
  · simpa only [if_pos hz] using
      (show (0 : Int) < 2 ∧ (0 : Int) < 1 from by decide)
  · simpa only [if_neg hz] using
      (show (0 : Int) < 11 ∧ (0 : Int) < 10 from by decide)

private theorem trace_nonneg (T : Int) (f : Nat → Frame) (h g : Nat → Nat)
    (hT : 0 < T) :
    ∀ n, (∀ j, j < n → 0 ≤ quadraticProbe T (reflectedCarryValue (f j))) →
      0 ≤ weightedCarryTrace T f h g n := by
  intro n
  induction n with
  | zero =>
      intro _
      change (0 : Int) ≤ 0
      omega
  | succ n ih =>
      intro hC
      have hp := ih (fun j hj => hC j (by omega))
      have hF := multipliers_pos (h n)
      have hpower : 0 < T ^ budgetSum g n := Int.pow_pos hT
      have ha : 0 ≤
          ((if h n = 0 then 2 else 11 : Nat) : Int) *
            weightedCarryTrace T f h g n :=
        Int.mul_nonneg (by omega) hp
      have hd : 0 <
          ((if h n = 0 then 1 else 10 : Nat) : Int) * T ^ budgetSum g n :=
        Int.mul_pos hF.2 hpower
      have hb : 0 ≤
          (((if h n = 0 then 1 else 10 : Nat) : Int) * T ^ budgetSum g n) *
            quadraticProbe T (reflectedCarryValue (f n)) :=
        Int.mul_nonneg (by omega) (hC n (by omega))
      change 0 ≤
        ((if h n = 0 then 2 else 11 : Nat) : Int) *
          weightedCarryTrace T f h g n +
        ((if h n = 0 then 1 else 10 : Nat) : Int) *
          T ^ budgetSum g n * quadraticProbe T (reflectedCarryValue (f n))
      omega

private theorem trace_pos (T : Int) (f : Nat → Frame) (h g : Nat → Nat)
    (hT : 0 < T) :
    ∀ n, (∀ j, j < n → 0 ≤ quadraticProbe T (reflectedCarryValue (f j))) →
      (∃ j, j < n ∧ 0 < quadraticProbe T (reflectedCarryValue (f j))) →
      0 < weightedCarryTrace T f h g n := by
  intro n
  induction n with
  | zero =>
      intro _ hp
      rcases hp with ⟨j, hj, _⟩
      omega
  | succ n ih =>
      intro hC hp
      have hprefix : ∀ j, j < n →
          0 ≤ quadraticProbe T (reflectedCarryValue (f j)) :=
        fun j hj => hC j (by omega)
      have hW := trace_nonneg T f h g hT n hprefix
      have hF := multipliers_pos (h n)
      have hpower : 0 < T ^ budgetSum g n := Int.pow_pos hT
      have hd : 0 <
          ((if h n = 0 then 1 else 10 : Nat) : Int) * T ^ budgetSum g n :=
        Int.mul_pos hF.2 hpower
      have hlocal : 0 ≤
          (((if h n = 0 then 1 else 10 : Nat) : Int) * T ^ budgetSum g n) *
            quadraticProbe T (reflectedCarryValue (f n)) :=
        Int.mul_nonneg (by omega) (hC n (by omega))
      rcases hp with ⟨j, hj, hjpos⟩
      change 0 <
        ((if h n = 0 then 2 else 11 : Nat) : Int) *
          weightedCarryTrace T f h g n +
        ((if h n = 0 then 1 else 10 : Nat) : Int) *
          T ^ budgetSum g n * quadraticProbe T (reflectedCarryValue (f n))
      by_cases hlast : j = n
      · rw [hlast] at hjpos
        have hterm := Int.mul_pos hd hjpos
        have hprior : 0 ≤
            ((if h n = 0 then 2 else 11 : Nat) : Int) *
              weightedCarryTrace T f h g n :=
          Int.mul_nonneg (by omega) hW
        omega
      · have hprior := ih hprefix ⟨j, by omega, hjpos⟩
        have hterm := Int.mul_pos hF.1 hprior
        omega

/-- A zero-defect complete return cannot have a positive carry probe with
all probes nonnegative. A positive probe forces a negative probe elsewhere.
The existence of a positive probe is explicit, not supplied by this theorem. -/
theorem zero_defect_return_requires_negative_probe
    (p : Nat) (f : Nat → Frame)
    (e : ∀ j, j < p → MotifEdge (f j) (f (j + 1)))
    (hreturn : f p = f 0)
    (h g : Nat → Nat)
    (hh : ∀ j (hj : j < p), h j = (e j hj).overflow)
    (hg : ∀ j (hj : j < p), g j = (e j hj).added)
    (hnonempty : (f 0).motif ≠ [])
    (hzero : centralDefect (f 0) = 0)
    (hpositive : ∃ j, j < p ∧
      0 < quadraticProbe ((10 : Int) ^ (f 0).motif.length)
        (reflectedCarryValue (f j))) :
    ∃ j, j < p ∧
      quadraticProbe ((10 : Int) ^ (f 0).motif.length)
        (reflectedCarryValue (f j)) < 0 := by
  classical
  apply Classical.byContradiction
  intro hnone
  let T : Int := 10 ^ (f 0).motif.length
  have hC : ∀ j, j < p → 0 ≤ quadraticProbe T (reflectedCarryValue (f j)) := by
    intro j hj
    by_cases hz : 0 ≤ quadraticProbe T (reflectedCarryValue (f j))
    · exact hz
    · have hn : quadraticProbe T (reflectedCarryValue (f j)) < 0 := by omega
      exact False.elim (hnone ⟨j, hj, hn⟩)
  have hT : 0 < T := Int.pow_pos (by decide)
  have hp := trace_pos T f h g hT p hC hpositive
  have hz := zero_defect_returned_cycle_trace p f e hreturn h g hh hg
    hnonempty hzero
  change 0 < weightedCarryTrace ((10 : Int) ^ (f 0).motif.length) f h g p at hp
  rw [hz] at hp
  omega

#print axioms P196.OriginalMotifCycleCarry.returned_cycle_carry_trace
#print axioms P196.OriginalMotifCycleCarry.zero_defect_returned_cycle_trace
#print axioms P196.OriginalMotifCycleCarry.zero_defect_return_requires_negative_probe

end P196.OriginalMotifCycleCarry

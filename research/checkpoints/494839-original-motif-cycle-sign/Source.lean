import P196.OriginalMotifCycleMultiplier

/-!
A complete original Frame return determines the total overflow exactly.
The true-center and terminal-extra length equation is telescoped first;
the admitted returning_cycle_terminal_budget supplies the copy budget.
The resulting multiplier is strictly larger than the squared decimal
copy scale. The full positional carry trace therefore has the same sign
as the initial central defect.

All MotifEdge fields, including both caps and the terminal center, remain
unchanged. No actual196 occurrence, fixed overflow calendar, Six-labelled
motif, or vanishing carry correction is inferred.
SOURCE_ONLY_UNCOMPILED. No compiler, native, helper, or grid execution.
-/
namespace P196.OriginalMotifCycleSign

open Agent107.FoldedTransducer
open P196.OriginalForwardImage
open P196.OriginalMotifCertificate
open P196.OriginalMotifCycleBudget
open P196.OriginalMotifGeometricValue
open P196.OriginalMotifCarryCoefficient
open P196.OriginalMotifCycleCarry

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

/- The following three private declarations are literal credited adapters
from the qualified OriginalMotifPowerReduction source 4e975106.
No private imported name is called. -/
private def Trace (B : List Nat) (p : Nat → State) : Prop :=
  ∀ i, i < B.length → Transition (p i) (B.getD i 0) (p (i+1))

private theorem trace_overflow (B : List Nat) (p : Nat → State)
    (hp : Trace B p) :
    ∀ i, i ≤ B.length → (p i).overflow = (p 0).overflow := by
  intro i
  induction i with
  | zero => exact fun _ => rfl
  | succ i ih =>
    intro hi
    have h := congrArg State.overflow (hp i (by omega)).2.2.2.2
    change (p (i+1)).overflow = (p i).overflow at h
    exact h.trans (ih (by omega))

private theorem path_overflow_eq {B X : List Nat} {s t : State}
    (p : PairPath s B X t) : t.overflow = s.overflow := by
  obtain ⟨a, ha0, hae, ha, _⟩ := p.realization
  have h := trace_overflow B a ha B.length (Nat.le_refl _)
  rw [hae, ha0] at h
  exact h

/- Literal elementary power adapters from the qualified GeometricValue
source 6a039101. -/
private theorem int_pow_add (a : Int) (m n : Nat) :
    a ^ (m + n) = a ^ m * a ^ n := by
  induction n with
  | zero => simp only [Nat.add_zero, Int.pow_zero, Int.mul_one]
  | succ n ih =>
      rw [Nat.add_succ, Int.pow_succ, ih, Int.pow_succ, Int.mul_assoc]

private theorem int_pow_mul (a : Int) (m n : Nat) :
    a ^ (m * n) = (a ^ m) ^ n := by
  induction n with
  | zero => simp only [Nat.mul_zero, Int.pow_zero]
  | succ n ih =>
      rw [Nat.mul_succ, int_pow_add, ih, Int.pow_succ]

/- Literal positivity adapter from the qualified CycleMultiplier source
e9845263. -/
private theorem ten_power_gt_one (m : Nat) (hm : 0 < m) :
    (1 : Int) < 10 ^ m := by
  cases m with
  | zero => omega
  | succ m =>
      have hpow : (0 : Int) < 10 ^ m := Int.pow_pos (by decide)
      rw [Int.pow_succ]
      omega

private theorem terminal_center_length_balance (s : State) (c : Option Nat)
    (hs : s.overflow ≤ 1) :
    (terminalCenter s c).toList.length +
        2 * (terminalExtra s c).toList.length =
      c.toList.length + s.overflow := by
  have hcases : s.overflow = 0 ∨ s.overflow = 1 := by omega
  rcases hcases with hz | ho
  · cases c <;> simp [terminalCenter, terminalExtra, hz]
  · cases c <;> simp [terminalCenter, terminalExtra, ho]

/-- The actual original overflow is the change in true-center length plus
twice the length of the terminal coefficient appended to the right cap. -/
theorem edge_center_overflow_balance {a b : Frame} (e : MotifEdge a b) :
    b.center.toList.length +
        2 * (terminalExtra e.finish a.center).toList.length =
      a.center.toList.length + e.overflow := by
  have hp := path_overflow_eq e.prefixPath
  change e.port.overflow = e.overflow at hp
  have hs := path_overflow_eq e.suffix
  have hf : e.finish.overflow = e.overflow := hs.trans hp
  have hv : e.finish.overflow ≤ 1 := by
    rw [hf]
    exact e.start_valid
  have hb := terminal_center_length_balance e.finish a.center hv
  rw [e.center_layout, hf] at hb
  exact hb

/-- On a complete returned Frame path, total actual overflow is twice
the unchanged motif length times the complete accumulated copy gain. -/
theorem returned_cycle_overflow_budget
    (p : Nat) (f : Nat → Frame)
    (e : ∀ j, j < p → MotifEdge (f j) (f (j + 1)))
    (hreturn : f p = f 0)
    (h g : Nat → Nat)
    (hh : ∀ j (hj : j < p), h j = (e j hj).overflow)
    (hg : ∀ j (hj : j < p), g j = (e j hj).added) :
    budgetSum h p = 2 * ((f 0).motif.length * budgetSum g p) := by
  let x : Nat → Nat := fun j =>
    if hj : j < p then
      (terminalExtra (e j hj).finish (f j).center).toList.length
    else 0
  have hx : ∀ j (hj : j < p), x j =
      (terminalExtra (e j hj).finish (f j).center).toList.length := by
    intro j hj
    simp only [x, dif_pos hj]
  have hb : ∀ n, n ≤ p →
      (f n).center.toList.length + 2 * budgetSum x n =
        (f 0).center.toList.length + budgetSum h n := by
    intro n
    induction n with
    | zero =>
        intro _
        simp only [budgetSum, Nat.mul_zero, Nat.add_zero]
    | succ n ih =>
        intro hn
        have hj : n < p := by omega
        have he := edge_center_overflow_balance (e n hj)
        rw [← hh n hj, ← hx n hj] at he
        have hi := ih (by omega)
        simp only [budgetSum, Nat.mul_add]
        omega
  have hc := hb p (Nat.le_refl _)
  rw [hreturn] at hc
  have ht := returning_cycle_terminal_budget p f e hreturn g x hg hx
  omega

private theorem binary_overflow_product_ge_decimal
    (h : Nat → Nat) (p : Nat)
    (hbinary : ∀ j, j < p → h j ≤ 1) :
    (10 : Int) ^ budgetSum h p ≤ overflowProduct h p := by
  revert hbinary
  induction p with
  | zero =>
      intro _
      change (1 : Int) ≤ 1
      decide
  | succ p ih =>
      intro hbinary
      have hb : ∀ j, j < p → h j ≤ 1 := by
        intro j hj
        exact hbinary j (by omega)
      have hi := ih hb
      have hpos : (0 : Int) < 10 ^ budgetSum h p := Int.pow_pos (by decide)
      change (10 : Int) ^ (budgetSum h p + h p) ≤
        ((if h p = 0 then 2 else 11 : Nat) : Int) * overflowProduct h p
      by_cases hz : h p = 0
      · rw [hz]
        change (10 : Int) ^ budgetSum h p ≤ 2 * overflowProduct h p
        omega
      · have ho : h p = 1 := by
          have hv := hbinary p (by omega)
          omega
        rw [ho]
        change (10 : Int) ^ (budgetSum h p + 1) ≤ 11 * overflowProduct h p
        rw [Int.pow_succ]
        omega

private theorem binary_overflow_product_gt_decimal
    (h : Nat → Nat) (p : Nat) (hp : 0 < p)
    (hbinary : ∀ j, j < p → h j ≤ 1) :
    (10 : Int) ^ budgetSum h p < overflowProduct h p := by
  cases p with
  | zero => omega
  | succ p =>
      have hb : ∀ j, j < p → h j ≤ 1 := by
        intro j hj
        exact hbinary j (by omega)
      have hi := binary_overflow_product_ge_decimal h p hb
      have hpos : (0 : Int) < 10 ^ budgetSum h p := Int.pow_pos (by decide)
      change (10 : Int) ^ (budgetSum h p + h p) <
        ((if h p = 0 then 2 else 11 : Nat) : Int) * overflowProduct h p
      by_cases hz : h p = 0
      · rw [hz]
        change (10 : Int) ^ budgetSum h p < 2 * overflowProduct h p
        omega
      · have ho : h p = 1 := by
          have hv := hbinary p (by omega)
          omega
        rw [ho]
        change (10 : Int) ^ (budgetSum h p + 1) < 11 * overflowProduct h p
        rw [Int.pow_succ]
        omega

/-- The original multiplier strictly exceeds the squared decimal motif
copy scale on every positive complete return. No motif-label premise occurs. -/
theorem returned_cycle_multiplier_gt_square_scale
    (p : Nat) (f : Nat → Frame)
    (e : ∀ j, j < p → MotifEdge (f j) (f (j + 1)))
    (hp : 0 < p)
    (hreturn : f p = f 0)
    (h g : Nat → Nat)
    (hh : ∀ j (hj : j < p), h j = (e j hj).overflow)
    (hg : ∀ j (hj : j < p), g j = (e j hj).added) :
    ((10 : Int) ^ (f 0).motif.length) ^ (2 * budgetSum g p) <
      overflowProduct h p := by
  have hbinary : ∀ j, j < p → h j ≤ 1 := by
    intro j hj
    rw [hh j hj]
    exact (e j hj).start_valid
  have ht := binary_overflow_product_gt_decimal h p hp hbinary
  have hb := returned_cycle_overflow_budget p f e hreturn h g hh hg
  have he : 2 * ((f 0).motif.length * budgetSum g p) =
      (f 0).motif.length * (2 * budgetSum g p) := by
    simp only [Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm]
  rw [hb, he, int_pow_mul] at ht
  exact ht

private theorem returned_cycle_positive_scaling
    (p : Nat) (f : Nat → Frame)
    (e : ∀ j, j < p → MotifEdge (f j) (f (j + 1)))
    (hp : 0 < p)
    (hreturn : f p = f 0)
    (h g : Nat → Nat)
    (hh : ∀ j (hj : j < p), h j = (e j hj).overflow)
    (hg : ∀ j (hj : j < p), g j = (e j hj).added)
    (hnonempty : (f 0).motif ≠ []) :
    ∃ L K : Int, 0 < L ∧ 0 < K ∧
      L * weightedCarryTrace ((10 : Int) ^ (f 0).motif.length) f h g p =
        K * centralDefect (f 0) := by
  let T : Int := 10 ^ (f 0).motif.length
  let G : Nat := budgetSum g p
  let A : Int := overflowProduct h p
  have hm : 0 < (f 0).motif.length := List.length_pos_iff.mpr hnonempty
  have hT : 1 < T := ten_power_gt_one (f 0).motif.length hm
  have hsquare := returned_cycle_multiplier_gt_square_scale p f e hp
    hreturn h g hh hg
  change T ^ (2 * G) < A at hsquare
  have hpower : 0 < T ^ G := Int.pow_pos (by omega)
  have hpower_one : 1 ≤ T ^ G := by omega
  have hmul := Int.mul_le_mul_of_nonneg_left hpower_one
    (show 0 ≤ T ^ G by omega)
  have hsmall : T ^ G ≤ T ^ G * T ^ G := by
    simpa only [Int.mul_one] using hmul
  have htwo : 2 * G = G + G := by omega
  rw [htwo, int_pow_add] at hsquare
  have hfactor : 0 < A - T ^ G := by omega
  have hscale :
      0 < (10 : Int) ^ (f 0).left.length * T * T *
        ((T - 1) * (T - 1)) := by
    apply Int.mul_pos
    · apply Int.mul_pos
      · exact Int.mul_pos (Int.pow_pos (by decide)) (by omega)
      · omega
    · exact Int.mul_pos (by omega) (by omega)
  have ht := returned_cycle_carry_trace p f e hreturn h g hh hg
  dsimp only at ht
  change 99 * (T - 1) *
      weightedCarryTrace T f h g p =
    (A - T ^ G) *
      ((10 : Int) ^ (f 0).left.length * centralDefect (f 0) *
        T * T * ((T - 1) * (T - 1))) at ht
  refine ⟨99 * (T - 1),
    (A - T ^ G) * ((10 : Int) ^ (f 0).left.length * T * T *
      ((T - 1) * (T - 1))), ?_, ?_, ?_⟩
  · exact Int.mul_pos (by decide) (by omega)
  · exact Int.mul_pos hfactor hscale
  · simpa only [Int.mul_assoc, Int.mul_left_comm, Int.mul_comm] using ht

private theorem positive_scaling_sign
    (L K x y : Int) (hL : 0 < L) (hK : 0 < K)
    (heq : L * x = K * y) :
    (0 < x ↔ 0 < y) ∧ (x < 0 ↔ y < 0) := by
  constructor
  · constructor
    · intro hx
      have hleft := Int.mul_pos hL hx
      by_cases hy : 0 < y
      · exact hy
      · have hright := Int.mul_nonpos_of_nonneg_of_nonpos
          (show 0 ≤ K by omega) (show y ≤ 0 by omega)
        omega
    · intro hy
      have hright := Int.mul_pos hK hy
      by_cases hx : 0 < x
      · exact hx
      · have hleft := Int.mul_nonpos_of_nonneg_of_nonpos
          (show 0 ≤ L by omega) (show x ≤ 0 by omega)
        omega
  · constructor
    · intro hx
      have hleft := Int.mul_neg_of_pos_of_neg hL hx
      by_cases hy : y < 0
      · exact hy
      · have hright := Int.mul_nonneg
          (show 0 ≤ K by omega) (show 0 ≤ y by omega)
        omega
    · intro hy
      have hright := Int.mul_neg_of_pos_of_neg hK hy
      by_cases hx : x < 0
      · exact hx
      · have hleft := Int.mul_nonneg
          (show 0 ≤ L by omega) (show 0 ≤ x by omega)
        omega

/-- The complete aggregate original carry correction is positive exactly
when the initial central defect is positive. Individual probes need not
have one common sign. -/
theorem returned_cycle_trace_positive_iff_defect_positive
    (p : Nat) (f : Nat → Frame)
    (e : ∀ j, j < p → MotifEdge (f j) (f (j + 1)))
    (hp : 0 < p)
    (hreturn : f p = f 0)
    (h g : Nat → Nat)
    (hh : ∀ j (hj : j < p), h j = (e j hj).overflow)
    (hg : ∀ j (hj : j < p), g j = (e j hj).added)
    (hnonempty : (f 0).motif ≠ []) :
    (0 < weightedCarryTrace ((10 : Int) ^ (f 0).motif.length) f h g p) ↔
      0 < centralDefect (f 0) := by
  obtain ⟨L, K, hL, hK, heq⟩ :=
    returned_cycle_positive_scaling p f e hp hreturn h g hh hg hnonempty
  exact (positive_scaling_sign L K _ _ hL hK heq).1

/-- The same exact full-cap equation also determines the negative sign.
No actual196 occurrence or opposite-sign local bound is supplied. -/
theorem returned_cycle_trace_negative_iff_defect_negative
    (p : Nat) (f : Nat → Frame)
    (e : ∀ j, j < p → MotifEdge (f j) (f (j + 1)))
    (hp : 0 < p)
    (hreturn : f p = f 0)
    (h g : Nat → Nat)
    (hh : ∀ j (hj : j < p), h j = (e j hj).overflow)
    (hg : ∀ j (hj : j < p), g j = (e j hj).added)
    (hnonempty : (f 0).motif ≠ []) :
    (weightedCarryTrace ((10 : Int) ^ (f 0).motif.length) f h g p < 0) ↔
      centralDefect (f 0) < 0 := by
  obtain ⟨L, K, hL, hK, heq⟩ :=
    returned_cycle_positive_scaling p f e hp hreturn h g hh hg hnonempty
  exact (positive_scaling_sign L K _ _ hL hK heq).2

#print axioms P196.OriginalMotifCycleSign.edge_center_overflow_balance
#print axioms P196.OriginalMotifCycleSign.returned_cycle_overflow_budget
#print axioms P196.OriginalMotifCycleSign.returned_cycle_multiplier_gt_square_scale
#print axioms P196.OriginalMotifCycleSign.returned_cycle_trace_positive_iff_defect_positive
#print axioms P196.OriginalMotifCycleSign.returned_cycle_trace_negative_iff_defect_negative

end P196.OriginalMotifCycleSign

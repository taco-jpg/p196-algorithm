import P196.OriginalMotifCycleCarry

/-!
The finite overflow multiplier cannot equal the decimal copy scale.
Modulo five separates positive copy gain; a positive path separates zero gain.
The returned-cycle consequence keeps the complete original Frames, both caps,
true centers, full MotifEdges, and exact overflow/gain projections.
This proves a zero-trace equivalence, not a sign law or cycle-existence claim.
SOURCE_ONLY_UNCOMPILED. No source, kernel, native, or grid execution.
-/
namespace P196.OriginalMotifCycleMultiplier

open P196.OriginalMotifCertificate
open P196.OriginalMotifCycleBudget
open P196.OriginalMotifGeometricValue
open P196.OriginalMotifCarryCoefficient
open P196.OriginalMotifCycleCarry

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

private theorem overflow_product_ge_one (h : Nat → Nat) (p : Nat) :
    (1 : Int) ≤ overflowProduct h p := by
  induction p with
  | zero =>
      change (1 : Int) ≤ 1
      decide
  | succ p ih =>
      change 1 ≤ ((if h p = 0 then 2 else 11 : Nat) : Int) *
        overflowProduct h p
      by_cases hz : h p = 0
      · rw [if_pos hz]
        change 1 ≤ (2 : Int) * overflowProduct h p
        omega
      · rw [if_neg hz]
        change 1 ≤ (11 : Int) * overflowProduct h p
        omega

private theorem overflow_product_gt_one (h : Nat → Nat)
    (p : Nat) (hp : 0 < p) :
    (1 : Int) < overflowProduct h p := by
  cases p with
  | zero => omega
  | succ p =>
      have hprev := overflow_product_ge_one h p
      change 1 < ((if h p = 0 then 2 else 11 : Nat) : Int) *
        overflowProduct h p
      by_cases hz : h p = 0
      · rw [if_pos hz]
        change 1 < (2 : Int) * overflowProduct h p
        omega
      · rw [if_neg hz]
        change 1 < (11 : Int) * overflowProduct h p
        omega

private theorem overflow_product_mod_five_ne_zero (h : Nat → Nat)
    (p : Nat) :
    overflowProduct h p % 5 ≠ 0 := by
  induction p with
  | zero =>
      change (1 : Int) % 5 ≠ 0
      decide
  | succ p ih =>
      intro hz
      have hlo : (0 : Int) ≤ overflowProduct h p % 5 :=
        Int.emod_nonneg _ (by decide)
      have hhi : overflowProduct h p % 5 < (5 : Int) :=
        Int.emod_lt_of_pos _ (by decide)
      change (((if h p = 0 then 2 else 11 : Nat) : Int) *
        overflowProduct h p) % 5 = 0 at hz
      by_cases hzero : h p = 0
      · rw [if_pos hzero] at hz
        change ((2 : Int) * overflowProduct h p) % 5 = 0 at hz
        rw [Int.mul_emod] at hz
        change (2 * (overflowProduct h p % 5)) % 5 = 0 at hz
        omega
      · rw [if_neg hzero] at hz
        change ((11 : Int) * overflowProduct h p) % 5 = 0 at hz
        rw [Int.mul_emod] at hz
        change (1 * (overflowProduct h p % 5)) % 5 = 0 at hz
        omega

private theorem ten_power_mod_five (m : Nat) (hm : 0 < m) :
    (10 : Int) ^ m % 5 = 0 := by
  cases m with
  | zero => omega
  | succ m =>
      rw [Int.pow_succ, Int.mul_emod]
      change (((10 : Int) ^ m % 5) * 0) % 5 = 0
      rw [Int.mul_zero]
      rfl

/-- Every positive overflow schedule has a multiplier different from every
decimal motif-copy scale, including the zero-gain scale one. -/
theorem overflow_product_ne_decimal_scale
    (h : Nat → Nat) (p m G : Nat) (hp : 0 < p) (hm : 0 < m) :
    overflowProduct h p ≠ ((10 : Int) ^ m) ^ G := by
  intro heq
  cases G with
  | zero =>
      rw [Int.pow_zero] at heq
      have hgt := overflow_product_gt_one h p hp
      omega
  | succ G =>
      have hbase := ten_power_mod_five m hm
      have hscale : (((10 : Int) ^ m) ^ (G + 1)) % 5 = 0 := by
        rw [Int.pow_succ, Int.mul_emod, hbase, Int.mul_zero]
        rfl
      apply overflow_product_mod_five_ne_zero h p
      rw [heq]
      exact hscale

private theorem ten_power_gt_one (m : Nat) (hm : 0 < m) :
    (1 : Int) < 10 ^ m := by
  cases m with
  | zero => omega
  | succ m =>
      have hpow : (0 : Int) < 10 ^ m := Int.pow_pos (by decide)
      rw [Int.pow_succ]
      omega

/-- On a positive complete original Frame return with a nonempty motif,
zero aggregate carry trace is equivalent to zero initial central defect.
No individual-probe sign or cancellation hypothesis is supplied. -/
theorem returned_cycle_trace_zero_iff_defect_zero
    (p : Nat) (f : Nat → Frame)
    (e : ∀ j, j < p → MotifEdge (f j) (f (j + 1)))
    (hp : 0 < p)
    (hreturn : f p = f 0)
    (h g : Nat → Nat)
    (hh : ∀ j (hj : j < p), h j = (e j hj).overflow)
    (hg : ∀ j (hj : j < p), g j = (e j hj).added)
    (hnonempty : (f 0).motif ≠ []) :
    weightedCarryTrace ((10 : Int) ^ (f 0).motif.length) f h g p = 0 ↔
      centralDefect (f 0) = 0 := by
  constructor
  · intro hz
    let T : Int := 10 ^ (f 0).motif.length
    have hm : 0 < (f 0).motif.length :=
      List.length_pos_iff.mpr hnonempty
    have hT : 1 < T := ten_power_gt_one (f 0).motif.length hm
    have hfactor : overflowProduct h p - T ^ budgetSum g p ≠ 0 := by
      intro hzero
      exact overflow_product_ne_decimal_scale h p (f 0).motif.length
        (budgetSum g p) hp hm (Int.eq_of_sub_eq_zero hzero)
    have ht := returned_cycle_carry_trace p f e hreturn h g hh hg
    dsimp only at ht
    rw [hz] at ht
    simp only [Int.mul_zero] at ht
    have hbase :
        (10 : Int) ^ (f 0).left.length * centralDefect (f 0) *
          T * T * ((T - 1) * (T - 1)) = 0 :=
      (Int.mul_eq_zero.mp ht.symm).resolve_left hfactor
    have hscale :
        0 < (10 : Int) ^ (f 0).left.length * T * T *
          ((T - 1) * (T - 1)) := by
      apply Int.mul_pos
      · apply Int.mul_pos
        · exact Int.mul_pos (Int.pow_pos (by decide)) (by omega)
        · omega
      · exact Int.mul_pos (by omega) (by omega)
    have hproduct :
        centralDefect (f 0) *
          ((10 : Int) ^ (f 0).left.length * T * T *
            ((T - 1) * (T - 1))) = 0 := by
      simpa only [Int.mul_assoc, Int.mul_left_comm, Int.mul_comm] using hbase
    exact (Int.mul_eq_zero.mp hproduct).resolve_right (Int.ne_of_gt hscale)
  · intro hz
    exact zero_defect_returned_cycle_trace p f e hreturn h g hh hg
      hnonempty hz

#print axioms P196.OriginalMotifCycleMultiplier.overflow_product_ne_decimal_scale
#print axioms P196.OriginalMotifCycleMultiplier.returned_cycle_trace_zero_iff_defect_zero

end P196.OriginalMotifCycleMultiplier

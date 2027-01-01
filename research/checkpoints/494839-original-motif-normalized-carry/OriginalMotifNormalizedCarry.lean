import P196.OriginalMotifCycleCarry
import P196.OriginalMotifRightPadding

/-!
Exact decimal right-cap normalization of the full original middle transport.
The complete carry correction remains visible. No bound or prefix-only
determination of that correction is assumed.
Uniform forward padding scales the entire returned carry trace together with
the central defect. Both scale-normalized quantities are therefore invariant.
This is not a returned-cycle existence or exclusion theorem.
SOURCE_ONLY_UNCOMPILED. No source, native, or grid execution.
-/
namespace P196.OriginalMotifNormalizedCarry
open Agent107.FoldedTransducer
open P196.OriginalMotifCertificate
open P196.OriginalMotifCycleBudget
open P196.OriginalMotifGeometricValue
open P196.OriginalMotifCarryCoefficient
open P196.OriginalMotifCycleCarry
open P196.OriginalMotifRightPadding
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

/- The two power adapters are literal qualified GeometricValue copies. -/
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

private theorem right_scale {a b : Frame} (e : MotifEdge a b)
    (hLeft : b.left.length = a.left.length) :
    (10 : Int) ^ b.right.length *
        ((10 : Int) ^ a.motif.length) ^ e.added =
      (10 : Int) ^ a.right.length *
        (10 : Int) ^ (terminalExtra e.finish a.center).toList.length := by
  have hb := edge_total_budget e
  rw [hLeft, edge_motif_length e] at hb
  have hn : b.right.length + a.motif.length * e.added =
      a.right.length + (terminalExtra e.finish a.center).toList.length := by
    omega
  rw [← int_pow_mul, ← int_pow_add, hn, int_pow_add]

private theorem rescale_identity
    (K F X A B U V C : Int)
    (h : K * (X * B) + C = F * (K * A))
    (hscale : U * X = V) :
    U * C = K * (F * (U * A) - V * B) := by
  have hx := congrArg (fun z : Int => U * z) h
  dsimp only at hx
  rw [Int.mul_add] at hx
  have hleft : U * (K * (X * B)) = K * (V * B) := by
    rw [← hscale]
    simp only [Int.mul_assoc, Int.mul_left_comm, Int.mul_comm]
  have hright : U * (F * (K * A)) = K * (F * (U * A)) := by
    simp only [Int.mul_assoc, Int.mul_left_comm, Int.mul_comm]
  rw [hleft, hright] at hx
  rw [Int.mul_sub]
  omega

/-- Cleared-denominator transport for arbitrary motifs on a complete edge
whose literal left lengths agree. The correction and true terminal remain. -/
theorem rigid_edge_normalized_carry {a b : Frame}
    (e : MotifEdge a b)
    (hLeft : b.left.length = a.left.length) :
    let T : Int := 10 ^ a.motif.length
    let D : Int := (if e.overflow = 0 then 1 else 10 : Nat)
    let F : Int := (if e.overflow = 0 then 2 else 11 : Nat)
    let K : Int := (10 : Int) ^ a.left.length *
      T * T * ((T - 1) * (T - 1))
    (10 : Int) ^ b.right.length *
        (99 * D * (T - 1) *
          quadraticProbe T (reflectedCarryValue a)) =
      K * (F * ((10 : Int) ^ b.right.length * centralDefect a) -
        (10 : Int) ^
            (terminalExtra e.finish a.center).toList.length *
          ((10 : Int) ^ a.right.length * centralDefect b)) := by
  let T : Int := 10 ^ a.motif.length
  let D : Int := (if e.overflow = 0 then 1 else 10 : Nat)
  let F : Int := (if e.overflow = 0 then 2 else 11 : Nat)
  let K : Int := (10 : Int) ^ a.left.length *
    T * T * ((T - 1) * (T - 1))
  let C : Int := 99 * D * (T - 1) *
    quadraticProbe T (reflectedCarryValue a)
  have he := motif_edge_middle_transport e
  change (10 : Int) ^ b.left.length * centralDefect b *
      T ^ (e.added + 1) * T * ((T - 1) * (T - 1)) + C =
    F * ((10 : Int) ^ a.left.length * centralDefect a *
      T * T * ((T - 1) * (T - 1))) at he
  rw [hLeft, Int.pow_succ] at he
  have hlocal : K * (T ^ e.added * centralDefect b) + C =
      F * (K * centralDefect a) := by
    simpa only [K, Int.mul_assoc, Int.mul_left_comm, Int.mul_comm] using he
  have hs := right_scale e hLeft
  change (10 : Int) ^ b.right.length * T ^ e.added =
    (10 : Int) ^ a.right.length *
      (10 : Int) ^ (terminalExtra e.finish a.center).toList.length at hs
  have h := rescale_identity K F (T ^ e.added)
    (centralDefect a) (centralDefect b)
    ((10 : Int) ^ b.right.length)
    ((10 : Int) ^ a.right.length *
      (10 : Int) ^ (terminalExtra e.finish a.center).toList.length)
    C hlocal hs
  change (10 : Int) ^ b.right.length * C =
    K * (F * ((10 : Int) ^ b.right.length * centralDefect a) -
      (10 : Int) ^ (terminalExtra e.finish a.center).toList.length *
        ((10 : Int) ^ a.right.length * centralDefect b))
  simpa only [Int.mul_assoc, Int.mul_left_comm, Int.mul_comm] using h

/- Literal nonempty-motif scale adapter from qualified CycleCarry. -/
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

/-- Forward right padding scales the complete original returned carry trace.
The original edge/gain/overflow schedule is unchanged. This does not choose
a right-cap origin or produce any returned path. -/
theorem returned_cycle_rightPad_trace
    (p : Nat) (f : Nat → Frame)
    (e : ∀ j, j < p → MotifEdge (f j) (f (j + 1)))
    (hreturn : f p = f 0)
    (h g : Nat → Nat)
    (hh : ∀ j (hj : j < p), h j = (e j hj).overflow)
    (hg : ∀ j (hj : j < p), g j = (e j hj).added)
    (hnonempty : (f 0).motif ≠ []) :
    let T : Int := 10 ^ (f 0).motif.length
    weightedCarryTrace T (fun j => rightPad (f j)) h g p =
      T * weightedCarryTrace T f h g p := by
  let T : Int := 10 ^ (f 0).motif.length
  let G : Nat := budgetSum g p
  let U : Int := overflowProduct h p - T ^ G
  let A : Int := (10 : Int) ^ (f 0).left.length
  let W : Int := weightedCarryTrace T f h g p
  let Wpad : Int := weightedCarryTrace T (fun j => rightPad (f j)) h g p
  let ep : ∀ j, j < p →
      MotifEdge (rightPad (f j)) (rightPad (f (j + 1))) :=
    fun j hj => rightPadEdge (e j hj)
  have hhpad : ∀ j (hj : j < p), h j = (ep j hj).overflow := by
    intro j hj
    exact hh j hj
  have hgpad : ∀ j (hj : j < p), g j = (ep j hj).added := by
    intro j hj
    exact hg j hj
  have hold := returned_cycle_carry_trace p f e hreturn h g hh hg
  change 99 * (T - 1) * W =
    U * (A * centralDefect (f 0) * T * T *
      ((T - 1) * (T - 1))) at hold
  have hpad := returned_cycle_carry_trace p (fun j => rightPad (f j))
    ep (congrArg rightPad hreturn) h g hhpad hgpad
  change 99 * (T - 1) * Wpad =
    U * (A * centralDefect (rightPad (f 0)) * T * T *
      ((T - 1) * (T - 1))) at hpad
  rw [centralDefect_rightPad] at hpad
  change 99 * (T - 1) * Wpad =
    U * (A * (T * centralDefect (f 0)) * T * T *
      ((T - 1) * (T - 1))) at hpad
  have heq : 99 * (T - 1) * Wpad = 99 * (T - 1) * (T * W) := by
    calc
      _ = U * (A * (T * centralDefect (f 0)) * T * T *
            ((T - 1) * (T - 1))) := hpad
      _ = T * (U * (A * centralDefect (f 0) * T * T *
            ((T - 1) * (T - 1)))) := by
              simp only [Int.mul_assoc, Int.mul_left_comm, Int.mul_comm]
      _ = T * (99 * (T - 1) * W) :=
        congrArg (fun z : Int => T * z) hold.symm
      _ = 99 * (T - 1) * (T * W) := by
        simp only [Int.mul_assoc, Int.mul_left_comm, Int.mul_comm]
  have hT : (1 : Int) < T := motif_scale_gt_one (f 0) hnonempty
  have hc : (0 : Int) < 99 * (T - 1) :=
    Int.mul_pos (by decide) (by omega)
  exact Int.eq_of_mul_eq_mul_left (Int.ne_of_gt hc) heq

/-- Both central defect and complete returned carry trace admit the same
decimal normalization. No negative-gain stripping is performed. -/
theorem returned_cycle_rightPad_normalized_trace
    (p : Nat) (f : Nat → Frame)
    (e : ∀ j, j < p → MotifEdge (f j) (f (j + 1)))
    (hreturn : f p = f 0)
    (h g : Nat → Nat)
    (hh : ∀ j (hj : j < p), h j = (e j hj).overflow)
    (hg : ∀ j (hj : j < p), g j = (e j hj).added)
    (hnonempty : (f 0).motif ≠ []) :
    let T : Int := 10 ^ (f 0).motif.length
    (10 : Int) ^ (f 0).right.length *
        weightedCarryTrace T (fun j => rightPad (f j)) h g p =
      (10 : Int) ^ (rightPad (f 0)).right.length *
        weightedCarryTrace T f h g p := by
  have hw := returned_cycle_rightPad_trace p f e hreturn h g hh hg hnonempty
  have hr : (rightPad (f 0)).right.length =
      (f 0).motif.length + (f 0).right.length :=
    List.length_append _ _
  dsimp only at hw ⊢
  rw [hw, hr, int_pow_add]
  simp only [Int.mul_assoc, Int.mul_left_comm, Int.mul_comm]

#print axioms P196.OriginalMotifNormalizedCarry.rigid_edge_normalized_carry
#print axioms P196.OriginalMotifNormalizedCarry.returned_cycle_rightPad_trace
#print axioms P196.OriginalMotifNormalizedCarry.returned_cycle_rightPad_normalized_trace

end P196.OriginalMotifNormalizedCarry

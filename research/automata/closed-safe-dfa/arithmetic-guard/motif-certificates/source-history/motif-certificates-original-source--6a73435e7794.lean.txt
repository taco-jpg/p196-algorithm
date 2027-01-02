import P196.OriginalMotifCertificate

/-!
The complete original central word is retained. A literal commutation of the
motif across that word makes the reflected original carry value affine in
the squared repetition scale. The exact three-value middle probe therefore
vanishes. No finite phase return, zero-defect arithmetic bridge, or actual196
occurrence is assumed here. SOURCE_ONLY_UNCOMPILED.
-/
namespace P196.OriginalMotifCentralCarryProbe

open DecimalDigits FoldedDecimal
open Agent107.FoldedTransducer
open Agent104.DFASafety.FinitePrefixCertificate
open P196.OriginalForwardImage P196.OriginalMotifCertificate

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

private def endCarry : Nat → List Nat → Nat
  | c, [] => c
  | c, q :: xs => endCarry ((q + c) / 10) xs

private def carryTrace : Nat → List Nat → List Nat
  | _, [] => []
  | c, q :: xs => c :: carryTrace ((q + c) / 10) xs

private def horner : List Nat → Nat
  | [] => 0
  | q :: xs => q * 10 ^ xs.length + horner xs

private def seededCarry (q : Nat → Nat) (c : Nat) : Nat → Nat
  | 0 => c
  | i + 1 => (q i + seededCarry q c i) / 10

private theorem seeded_zero (q : Nat → Nat) :
    seededCarry q 0 = carry q := by
  funext i
  induction i with
  | zero => rfl
  | succ i ih => simp only [seededCarry, carry, ih]

private theorem seeded_shift (q : Nat → Nat) (c i : Nat) :
    seededCarry q c (i + 1) =
      seededCarry (fun j => q (j + 1)) ((q 0 + c) / 10) i := by
  induction i with
  | zero => rfl
  | succ i ih => simp only [seededCarry, ih]

private theorem trace_length (c : Nat) (xs : List Nat) :
    (carryTrace c xs).length = xs.length := by
  induction xs generalizing c with
  | nil => rfl
  | cons q xs ih =>
      simp only [carryTrace, List.length_cons, ih]

private theorem trace_value (c : Nat) (xs : List Nat) :
    horner (carryTrace c xs) =
      value (reflected (seededCarry (fun i => xs.getD i 0) c) xs.length)
        xs.length := by
  induction xs generalizing c with
  | nil => rfl
  | cons q xs ih =>
      have hshift :
          (fun i => seededCarry (fun j => (q :: xs).getD j 0) c (i + 1)) =
            seededCarry (fun j => xs.getD j 0) ((q + c) / 10) := by
        funext i
        simpa only [List.getD_cons_zero, List.getD_cons_succ] using
          seeded_shift (fun j => (q :: xs).getD j 0) c i
      rw [List.length_cons, reflected_value_shift, hshift, ← ih]
      simp only [carryTrace, horner, trace_length, seededCarry]
      exact Nat.add_comm _ _

private theorem original_trace_value (w : Word) :
    horner (carryTrace 0 (fullCoefficients w)) =
      value (reflected (carry (columns w)) (width w)) (width w) := by
  have h := trace_value 0 (fullCoefficients w)
  rw [seeded_zero] at h
  exact h

private theorem end_append (c : Nat) (xs ys : List Nat) :
    endCarry c (xs ++ ys) = endCarry (endCarry c xs) ys := by
  induction xs generalizing c with
  | nil => rfl
  | cons q xs ih =>
      simpa only [List.cons_append, endCarry] using ih ((q + c) / 10)

private theorem trace_append (c : Nat) (xs ys : List Nat) :
    carryTrace c (xs ++ ys) =
      carryTrace c xs ++ carryTrace (endCarry c xs) ys := by
  induction xs generalizing c with
  | nil => rfl
  | cons q xs ih =>
      simp only [List.cons_append, carryTrace, endCarry, ih]

private theorem path_end {s t : State} {xs ys : List Nat}
    (h : PairPath s xs ys t) :
    endCarry s.low xs = t.low := by
  induction h with
  | nil s => rfl
  | @cons s t u q xs ys he ht ih =>
      have hl : t.low = (q + s.low) / 10 := by
        rw [he.2.2.2.2]
        rfl
      change endCarry ((q + s.low) / 10) xs = u.low
      rw [← hl]
      exact ih

private theorem end_power (c : Nat) (B : List Nat)
    (h : endCarry c B = c) (n : Nat) :
    endCarry c (motifPower B n) = c := by
  induction n with
  | zero => rfl
  | succ n ih => rw [motifPower, end_append, h, ih]

private theorem trace_power (c : Nat) (B : List Nat)
    (h : endCarry c B = c) (n : Nat) :
    carryTrace c (motifPower B n) =
      motifPower (carryTrace c B) n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [motifPower, trace_append, h, ih, motifPower]

private theorem power_append (B : List Nat) (m n : Nat) :
    motifPower B m ++ motifPower B n = motifPower B (m + n) := by
  induction m with
  | zero => simp only [motifPower, List.nil_append, Nat.zero_add]
  | succ m ih =>
      rw [motifPower, List.append_assoc, ih]
      simpa only [Nat.succ_add] using
        (show B ++ motifPower B (m + n) =
          motifPower B ((m + n) + 1) from rfl)

private theorem power_reverse (B : List Nat) (n : Nat) :
    (motifPower B n).reverse = motifPower B.reverse n := by
  induction n with
  | zero => rfl
  | succ n ih =>
      rw [motifPower, List.reverse_append, ih]
      have h := power_append B.reverse n 1
      simpa only [motifPower, List.append_nil] using h

private theorem slide_power (B M : List Nat)
    (h : B ++ M = M ++ B.reverse) (n : Nat) :
    motifPower B n ++ M = M ++ motifPower B.reverse n := by
  induction n with
  | zero => simp only [motifPower, List.nil_append, List.append_nil]
  | succ n ih =>
      rw [motifPower, List.append_assoc, ih, ← List.append_assoc, h,
        List.append_assoc, motifPower]

private theorem central_collapse (B M : List Nat)
    (h : B ++ M = M ++ B.reverse) (n : Nat) :
    (motifPower B n ++ M) ++ (motifPower B n).reverse =
      motifPower B (n + n) ++ M := by
  rw [power_reverse, List.append_assoc, ← slide_power B M h n,
    ← List.append_assoc, power_append]

private theorem frame_collapse (f : Frame)
    (h : f.motif ++ fullCoefficients (⟨f.right, f.center⟩ : Word) =
      fullCoefficients (⟨f.right, f.center⟩ : Word) ++ f.motif.reverse)
    (k : Nat) :
    fullCoefficients (f.word k) =
      f.left ++ (motifPower f.motif (2 * (k + 1)) ++
        (fullCoefficients (⟨f.right, f.center⟩ : Word) ++ f.left.reverse)) := by
  let M := fullCoefficients (⟨f.right, f.center⟩ : Word)
  have hn : (k + 1) + (k + 1) = 2 * (k + 1) := by omega
  calc
    fullCoefficients (f.word k) =
        f.left ++ (((motifPower f.motif (k + 1) ++ M) ++
          (motifPower f.motif (k + 1)).reverse) ++ f.left.reverse) := by
      simp only [M, fullCoefficients, Frame.word, List.reverse_append,
        List.append_assoc]
    _ = f.left ++ ((motifPower f.motif ((k + 1) + (k + 1)) ++ M) ++
          f.left.reverse) := by
      rw [central_collapse f.motif M h (k + 1)]
    _ = _ := by rw [hn]; simp only [List.append_assoc]

private theorem frame_trace {a b : Frame} (e : MotifEdge a b)
    (h : a.motif ++ fullCoefficients (⟨a.right, a.center⟩ : Word) =
      fullCoefficients (⟨a.right, a.center⟩ : Word) ++ a.motif.reverse)
    (k : Nat) :
    carryTrace 0 (fullCoefficients (a.word k)) =
      carryTrace 0 a.left ++
        (motifPower (carryTrace e.port.low a.motif) (2 * (k + 1)) ++
          carryTrace e.port.low
            (fullCoefficients (⟨a.right, a.center⟩ : Word) ++ a.left.reverse)) := by
  have hp : endCarry 0 a.left = e.port.low := path_end e.prefixPath
  have hl : endCarry e.port.low a.motif = e.port.low := path_end e.loop
  rw [frame_collapse a h k, trace_append, hp, trace_append,
    end_power _ _ hl, trace_power _ _ hl]

private theorem horner_append (xs ys : List Nat) :
    horner (xs ++ ys) =
      horner xs * 10 ^ ys.length + horner ys := by
  induction xs with
  | nil => simp only [List.nil_append, horner, Nat.zero_mul, Nat.zero_add]
  | cons q xs ih =>
      simp only [List.cons_append, horner, List.length_append,
        Nat.pow_add, ih, Nat.add_mul]
      simp only [Nat.mul_assoc, Nat.add_assoc]

private theorem triple_probe (L D R : List Nat) :
    horner (L ++ (D ++ (D ++ (D ++ R)))) +
        10 ^ D.length * horner (L ++ (D ++ R)) =
      (10 ^ D.length + 1) * horner (L ++ (D ++ (D ++ R))) := by
  simp only [horner_append, List.length_append, Nat.pow_add,
    Nat.mul_add, Nat.add_mul, Nat.one_mul, Nat.mul_one,
    Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm,
    Nat.add_assoc, Nat.add_left_comm, Nat.add_comm]

/-- Literal symmetry across the complete center kills the exact middle
probe of the original reflected carry word. The supplied original prefix
and motif loop fix the entering carry; no suffix term is discarded. -/
theorem central_commutation_carry_probe {a b : Frame} (e : MotifEdge a b)
    (h : a.motif ++ fullCoefficients (⟨a.right, a.center⟩ : Word) =
      fullCoefficients (⟨a.right, a.center⟩ : Word) ++ a.motif.reverse) :
    let T : Nat := 10 ^ a.motif.length
    let C : Nat → Nat := fun k =>
      value (reflected (carry (columns (a.word k))) (width (a.word k)))
        (width (a.word k))
    C 2 + (T * T) * C 0 = (T * T + 1) * C 1 := by
  dsimp only
  rw [← original_trace_value (a.word 2), ← original_trace_value (a.word 0),
    ← original_trace_value (a.word 1),
    frame_trace e h 2, frame_trace e h 0, frame_trace e h 1]
  let L := carryTrace 0 a.left
  let B := carryTrace e.port.low a.motif
  let R := carryTrace e.port.low
    (fullCoefficients (⟨a.right, a.center⟩ : Word) ++ a.left.reverse)
  have hp := triple_probe L (B ++ B) R
  have hs : 10 ^ (B ++ B).length =
      10 ^ a.motif.length * 10 ^ a.motif.length := by
    simp only [List.length_append, B, trace_length, Nat.pow_add]
  rw [hs] at hp
  simpa only [L, B, R, motifPower, List.append_nil, List.append_assoc] using hp

#print axioms P196.OriginalMotifCentralCarryProbe.central_commutation_carry_probe

end P196.OriginalMotifCentralCarryProbe

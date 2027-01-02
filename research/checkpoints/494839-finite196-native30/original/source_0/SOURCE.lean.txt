import P196.OriginalMotifCarryCoefficient

/-!
Complete long-cap preserving-nine edge family.
The flat and growth prefixes follow the separately prepared ExtendibleSignFlip; the suffix is
10,0 and an arbitrary zero loop. The full defect and original carry probe are
computed through the qualified exact middle-transport identity.
SOURCE_ONLY_UNCOMPILED. No returned path or actual196 entry is asserted.
-/
namespace P196.OriginalMotifNineLongCapProbe
open DecimalDigits FoldedDecimal
open Agent107.FoldedTransducer
open Agent104.DFASafety.FinitePrefixCertificate
open P196.OriginalForwardImage P196.OriginalMotifCertificate
open P196.OriginalMotifGeometricValue P196.OriginalMotifCarryCoefficient
open P196.OriginalArithmeticGuard (V)
set_option maxRecDepth 10000
set_option maxHeartbeats 6000000
set_option autoImplicit false
set_option Elab.async false

private def port : State := ⟨0,0,1,-1,true⟩
private def middle : State := ⟨0,1,0,-1,true⟩
private def finish : State := ⟨0,0,0,-1,true⟩

private theorem zeros_path (n : Nat) :
    PairPath finish (motifPower [0] n) (motifPower [0] n) finish := by
  have h0 : Transition finish 0 finish := by decide
  have he0 : emit finish 0 finish.high = 0 := by decide
  induction n with
  | zero => exact PairPath.nil finish
  | succ n ih =>
      simpa only [motifPower, List.cons_append, List.nil_append, he0] using
        PairPath.cons h0 ih

private def input (n : Nat) : Frame :=
  ⟨[6,4], [9], 10 :: 0 :: motifPower [0] n, some 0⟩
private def output (n : Nat) : Frame :=
  ⟨[12,9], [9], 0 :: 1 :: motifPower [0] n, some 0⟩

private def edge (n : Nat) : MotifEdge (input n) (output n) := by
  have h6 : Transition (initial 0) 6 (⟨0,0,0,-1,true⟩ : State) := by decide
  have h4 : Transition (⟨0,0,0,-1,true⟩ : State) 4 port := by decide
  have h9 : Transition port 9 port := by decide
  have h10 : Transition port 10 middle := by decide
  have h0 : Transition middle 0 finish := by decide
  have he6 : emit (initial 0) 6 0 = 12 := by decide
  have he4 : emit (⟨0,0,0,-1,true⟩ : State) 4 port.high = 9 := by decide
  have he9 : emit port 9 port.high = 9 := by decide
  have he10 : emit port 10 middle.high = 0 := by decide
  have he0 : emit middle 0 finish.high = 1 := by decide
  have hp : PairPath (initial 0) [6,4] [12,9] port := by
    simpa only [he6, he4] using
      PairPath.cons h6 (PairPath.cons h4 (PairPath.nil port))
  have hl : PairPath port [9] [9] port := by
    simpa only [he9] using PairPath.cons h9 (PairPath.nil port)
  have hs : PairPath port (10 :: 0 :: motifPower [0] n)
      (0 :: 1 :: motifPower [0] n) finish := by
    simpa only [he10, he0] using
      PairPath.cons h10 (PairPath.cons h0 (zeros_path n))
  exact {
    overflow := 0
    port := port
    finish := finish
    outLeft := [12,9]
    outMotif := [9]
    outRight := 0 :: 1 :: motifPower [0] n
    bridge := []
    added := 0
    leftAdded := 0
    rightAdded := 0
    added_split := rfl
    start_valid := by decide
    prefixPath := hp
    loop := hl
    suffix := hs
    terminal := by
      change Terminal finish (some 0)
      decide
    left_layout := rfl
    bridge_layout := rfl
    right_layout := by
      change (0 :: 1 :: motifPower [0] n) ++ [] =
        0 :: 1 :: motifPower [0] n
      simp only [List.append_nil]
    center_layout := rfl
  }

theorem nine_fixed_prefix_long_cap_edges (n : Nat) :
    ∃ (e : MotifEdge
      (⟨[6,4], [9], 10 :: 0 :: motifPower [0] n, some 0⟩ : Frame)
      (⟨[12,9], [9], 0 :: 1 :: motifPower [0] n, some 0⟩ : Frame)),
      e.overflow = 0 ∧ e.port = (⟨0,0,1,-1,true⟩ : State) ∧
      e.finish = (⟨0,0,0,-1,true⟩ : State) ∧
      e.outLeft = [12,9] ∧ e.outMotif = [9] ∧
      e.outRight = 0 :: 1 :: motifPower [0] n ∧
      e.bridge = [] ∧ e.added = 0 ∧ e.leftAdded = 0 ∧ e.rightAdded = 0 ∧
      ∀ k : Nat,
        Ready ((⟨[6,4], [9], 10 :: 0 :: motifPower [0] n, some 0⟩ : Frame).word k) ∧
        stepWord ((⟨[6,4], [9], 10 :: 0 :: motifPower [0] n, some 0⟩ : Frame).word k) =
          ((⟨[12,9], [9], 0 :: 1 :: motifPower [0] n, some 0⟩ : Frame).word k) := by
  refine ⟨edge n, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, ?_⟩
  intro k
  simpa only [show (edge n).added = 0 from rfl, Nat.add_zero] using
    motif_edge_sound (edge n) k


/- The seven generic value/list adapters immediately below are literal copies
from qualified OriginalMotifGeometricValue (6a039101006590557ca5d80bf482deac4719b377).
The new arithmetic starts with zero_power_value and the explicit cap family. -/
private theorem coefficientValue_nil : coefficientValue [] = 0 := rfl

private theorem coefficientValue_cons (q : Nat) (xs : List Nat) :
    coefficientValue (q :: xs) = (q : Int) + 10 * coefficientValue xs := by
  have h := value_shift (fun i => (q :: xs).getD i 0) xs.length
  simpa only [coefficientValue, List.length_cons, List.getD_cons_zero,
    List.getD_cons_succ, Int.ofNat_add, Int.ofNat_mul] using congrArg Int.ofNat h

private theorem coefficientValue_append (xs ys : List Nat) :
    coefficientValue (xs ++ ys) =
      coefficientValue xs + (10 : Int) ^ xs.length * coefficientValue ys := by
  induction xs with
  | nil =>
      simp only [List.nil_append, coefficientValue_nil, List.length_nil,
        Int.pow_zero, Int.one_mul, Int.zero_add]
  | cons q xs ih =>
      simp only [List.cons_append, coefficientValue_cons, List.length_cons, ih,
        Int.pow_succ, Int.mul_add]
      simp only [Int.add_assoc, Int.mul_comm, Int.mul_left_comm, Int.mul_assoc]

private theorem int_pow_add (a : Int) (m n : Nat) :
    a ^ (m + n) = a ^ m * a ^ n := by
  induction n with
  | zero => simp only [Nat.add_zero, Int.pow_zero, Int.mul_one]
  | succ n ih =>
      rw [Nat.add_succ, Int.pow_succ, ih, Int.pow_succ, Int.mul_assoc]

private theorem power_length (B : List Nat) (n : Nat) :
    (motifPower B n).length = B.length * n := by
  induction n with
  | zero => simp only [motifPower, List.length_nil, Nat.mul_zero]
  | succ n ih =>
      simp only [motifPower, List.length_append, ih, Nat.mul_succ]
      exact Nat.add_comm _ _

private theorem power_commute (B : List Nat) (n : Nat) :
    motifPower B n ++ B = B ++ motifPower B n := by
  induction n with
  | zero => simp only [motifPower, List.nil_append, List.append_nil]
  | succ n ih =>
      change (B ++ motifPower B n) ++ B = B ++ (B ++ motifPower B n)
      rw [List.append_assoc, ih]

private theorem power_reverse (B : List Nat) (n : Nat) :
    (motifPower B n).reverse = motifPower B.reverse n := by
  induction n with
  | zero => rfl
  | succ n ih =>
      rw [motifPower, List.reverse_append, ih]
      exact power_commute B.reverse n

private theorem zero_power_value (n : Nat) :
    coefficientValue (motifPower [0] n) = 0 := by
  induction n with
  | zero => rfl
  | succ n ih =>
      simpa only [motifPower, List.cons_append, List.nil_append,
        coefficientValue_cons, ih, Int.ofNat_zero, Int.mul_zero,
        Int.add_zero] using (show (0 : Int) = 0 from rfl)

private theorem inner_width (a b n : Nat) :
    width (⟨a :: b :: motifPower [0] n, some 0⟩ : Word) = 2 * n + 5 := by
  simp only [width, fullCoefficients, List.length_append, List.length_reverse,
    List.length_cons, List.length_nil, Option.toList_some, power_length,
    Nat.one_mul]
  omega

private theorem inner_value (a b n : Nat) :
    (V (⟨a :: b :: motifPower [0] n, some 0⟩ : Word) : Int) =
      (a : Int) + 10 * (b : Int) +
        (10 : Int) ^ (2 * n + 3) * (b : Int) +
        (10 : Int) ^ (2 * n + 4) * (a : Int) := by
  change coefficientValue (fullCoefficients
    (⟨a :: b :: motifPower [0] n, some 0⟩ : Word)) = _
  have hn : 2 * n = n + n := by omega
  simp only [fullCoefficients, Option.toList_some, List.reverse_cons,
    List.append_assoc, coefficientValue_append, coefficientValue_cons,
    coefficientValue_nil, power_reverse, show [0].reverse = [0] from rfl,
    zero_power_value, List.length_append, List.length_reverse,
    List.length_cons, List.length_nil, power_length, Nat.zero_add, Nat.one_mul, hn,
    int_pow_add, Int.pow_succ, Int.pow_zero, Int.ofNat_zero,
    Int.mul_zero, Int.zero_mul, Int.mul_one, Int.one_mul,
    Int.add_zero, Int.zero_add]
  simp only [Int.mul_add, Int.add_mul, Int.mul_assoc, Int.mul_left_comm,
    Int.mul_comm, Int.add_assoc, Int.add_left_comm, Int.add_comm]

private theorem input_defect (n : Nat) : centralDefect (input n) = 99 := by
  unfold centralDefect
  change coefficientValue [9] + ((10 : Int) ^ 1 - 1) *
      (V (⟨10 :: 0 :: motifPower [0] n, some 0⟩ : Word) : Int) -
      (10 : Int) ^ width (⟨10 :: 0 :: motifPower [0] n, some 0⟩ : Word) *
        coefficientValue [9] = 99
  rw [inner_value, inner_width]
  have he : 2 * n + 5 = (2 * n + 4) + 1 := by omega
  rw [he, Int.pow_succ]
  simp only [coefficientValue_cons, coefficientValue_nil,
    Int.pow_succ, Int.pow_zero, Int.one_mul, Int.mul_one,
    Int.ofNat_zero, Int.mul_zero, Int.zero_mul, Int.add_zero, Int.zero_add,
    Int.mul_add, Int.add_mul, Int.mul_sub, Int.sub_mul,
    Int.mul_assoc, Int.mul_left_comm, Int.mul_comm]
  omega

private theorem output_defect (n : Nat) :
    centralDefect (output n) = 99 - 891 * (10 : Int) ^ (2 * n + 3) := by
  unfold centralDefect
  change coefficientValue [9] + ((10 : Int) ^ 1 - 1) *
      (V (⟨0 :: 1 :: motifPower [0] n, some 0⟩ : Word) : Int) -
      (10 : Int) ^ width (⟨0 :: 1 :: motifPower [0] n, some 0⟩ : Word) *
        coefficientValue [9] = _
  rw [inner_value, inner_width]
  have he : 2 * n + 5 = ((2 * n + 3) + 1) + 1 := by omega
  rw [he, Int.pow_succ, Int.pow_succ]
  simp only [coefficientValue_cons, coefficientValue_nil,
    Int.pow_succ, Int.pow_zero, Int.one_mul, Int.mul_one,
    Int.ofNat_zero, Int.ofNat_one, Int.mul_zero, Int.zero_mul,
    Int.add_zero, Int.zero_add, Int.mul_add, Int.add_mul,
    Int.mul_sub, Int.sub_mul, Int.mul_assoc, Int.mul_left_comm, Int.mul_comm]
  omega

/-- Exact defect and complete original carry-probe formulas for the same
complete preserving-nine edge. The varying cap is retained in the probe. -/
theorem nine_long_cap_defect_and_probe (n : Nat) :
    centralDefect
      (⟨[6,4], [9], 10 :: 0 :: motifPower [0] n, some 0⟩ : Frame) = 99 ∧
    centralDefect
      (⟨[12,9], [9], 0 :: 1 :: motifPower [0] n, some 0⟩ : Frame) =
        99 - 891 * (10 : Int) ^ (2 * n + 3) ∧
    quadraticProbe 10 (reflectedCarryValue
      (⟨[6,4], [9], 10 :: 0 :: motifPower [0] n, some 0⟩ : Frame)) =
        90000 + 810000 * (10 : Int) ^ (2 * n + 3) := by
  refine ⟨input_defect n, output_defect n, ?_⟩
  have h := motif_edge_middle_transport (edge n)
  dsimp only at h
  change (10 : Int) ^ 2 * centralDefect (output n) *
        10 ^ (0 + 1) * 10 * ((10 - 1) * (10 - 1)) +
      99 * 1 * (10 - 1) *
        quadraticProbe 10 (reflectedCarryValue (input n)) =
      2 * ((10 : Int) ^ 2 * centralDefect (input n) *
        10 * 10 * ((10 - 1) * (10 - 1))) at h
  rw [input_defect, output_defect] at h
  simp only [Int.pow_succ, Int.pow_zero, Int.one_mul, Int.mul_one,
    Int.mul_add, Int.add_mul, Int.mul_sub, Int.sub_mul,
    Int.mul_assoc, Int.mul_left_comm, Int.mul_comm] at h
  change quadraticProbe 10 (reflectedCarryValue (input n)) = _
  simp only [Int.pow_succ, Int.pow_zero, Int.one_mul, Int.mul_one,
    Int.mul_add, Int.add_mul, Int.mul_sub, Int.sub_mul,
    Int.mul_assoc, Int.mul_left_comm, Int.mul_comm]
  omega


private def growthPort : State := ⟨1,1,0,9,true⟩
private def growthZero : State := ⟨1,0,0,0,true⟩
private def growthOne : State := ⟨1,0,0,1,true⟩

private theorem growth_zeros_path (n : Nat) :
    PairPath growthZero (motifPower [0] n) (motifPower [0] n) growthZero := by
  have h0 : Transition growthZero 0 growthZero := by decide
  have he0 : emit growthZero 0 growthZero.high = 0 := by decide
  induction n with
  | zero => exact PairPath.nil growthZero
  | succ n ih =>
      simpa only [motifPower, List.cons_append, List.nil_append, he0] using
        PairPath.cons h0 ih

private def third (n : Nat) : Frame :=
  ⟨[3,2], [9], 10 :: 1 :: 1 :: motifPower [0] (n + 1), none⟩

private def onwardEdge (n : Nat) : MotifEdge (output (n + 1)) (third n) := by
  have h12 : Transition (initial 1) 12 (⟨1,1,0,2,true⟩ : State) := by decide
  have h9p : Transition (⟨1,1,0,2,true⟩ : State) 9 growthPort := by decide
  have h9 : Transition growthPort 9 growthPort := by decide
  have h0 : Transition growthPort 0 growthZero := by decide
  have h1 : Transition growthZero 1 growthOne := by decide
  have h0' : Transition growthOne 0 growthZero := by decide
  have he12 : emit (initial 1) 12 0 = 3 := by decide
  have he9p : emit (⟨1,1,0,2,true⟩ : State) 9 growthPort.high = 2 := by decide
  have he9 : emit growthPort 9 growthPort.high = 9 := by decide
  have he0 : emit growthPort 0 growthZero.high = 10 := by decide
  have he1 : emit growthZero 1 growthOne.high = 1 := by decide
  have he0' : emit growthOne 0 growthZero.high = 1 := by decide
  have hp : PairPath (initial 1) [12,9] [3,2] growthPort := by
    simpa only [he12, he9p] using
      PairPath.cons h12 (PairPath.cons h9p (PairPath.nil growthPort))
  have hl : PairPath growthPort [9] [9] growthPort := by
    simpa only [he9] using PairPath.cons h9 (PairPath.nil growthPort)
  have hs : PairPath growthPort (0 :: 1 :: motifPower [0] (n + 1))
      (10 :: 1 :: 1 :: motifPower [0] n) growthZero := by
    simpa only [motifPower, List.cons_append, List.nil_append, he0, he1, he0'] using
      PairPath.cons h0 (PairPath.cons h1
        (PairPath.cons h0' (growth_zeros_path n)))
  exact {
    overflow := 1
    port := growthPort
    finish := growthZero
    outLeft := [3,2]
    outMotif := [9]
    outRight := 10 :: 1 :: 1 :: motifPower [0] n
    bridge := []
    added := 0
    leftAdded := 0
    rightAdded := 0
    added_split := rfl
    start_valid := by decide
    prefixPath := hp
    loop := hl
    suffix := hs
    terminal := by
      change Terminal growthZero (some 0)
      decide
    left_layout := rfl
    bridge_layout := rfl
    right_layout := by
      change (10 :: 1 :: 1 :: motifPower [0] n) ++ [0] =
        10 :: 1 :: 1 :: motifPower [0] (n + 1)
      simp only [List.cons_append]
      rw [power_commute]
      rfl
    center_layout := rfl
  }

/-- The arbitrary long-cap family has a full second preserving-nine edge.
The growth step retains its terminal extra coefficient and true even center. -/
theorem nine_long_cap_has_preserving_successor (n : Nat) :
    ∃ (e : MotifEdge
      (⟨[12,9], [9], 0 :: 1 :: motifPower [0] (n + 1), some 0⟩ : Frame)
      (⟨[3,2], [9], 10 :: 1 :: 1 :: motifPower [0] (n + 1), none⟩ : Frame)),
      e.overflow = 1 ∧ e.port = (⟨1,1,0,9,true⟩ : State) ∧
      e.finish = (⟨1,0,0,0,true⟩ : State) ∧
      e.bridge = [] ∧ e.added = 0 ∧ e.leftAdded = 0 ∧ e.rightAdded = 0 ∧
      ∀ k : Nat,
        Ready ((⟨[12,9], [9], 0 :: 1 :: motifPower [0] (n + 1), some 0⟩ : Frame).word k) ∧
        stepWord ((⟨[12,9], [9], 0 :: 1 :: motifPower [0] (n + 1), some 0⟩ : Frame).word k) =
          ((⟨[3,2], [9], 10 :: 1 :: 1 :: motifPower [0] (n + 1), none⟩ : Frame).word k) := by
  refine ⟨onwardEdge n, rfl, rfl, rfl, rfl, rfl, rfl, rfl, ?_⟩
  intro k
  simpa only [show (onwardEdge n).added = 0 from rfl, Nat.add_zero] using
    motif_edge_sound (onwardEdge n) k

private theorem ten_power_ge_nat (n : Nat) :
    (n : Int) + 1 ≤ (10 : Int) ^ n := by
  induction n with
  | zero => decide
  | succ n ih =>
      rw [Int.pow_succ]
      change (n : Int) + 1 + 1 ≤ (10 : Int) ^ n * 10
      omega

/-- Even with a complete preserving successor and constant initial defect99,
the complete carry probe divided by the literal cap scale has no finite bound.
The witness contains two actual all-exponent edges, not a returned path. -/
theorem nine_extendible_normalized_probe_unbounded (M : Nat) :
    ∃ (n : Nat)
      (e0 : MotifEdge
        (⟨[6,4], [9], 10 :: 0 :: motifPower [0] (n + 1), some 0⟩ : Frame)
        (⟨[12,9], [9], 0 :: 1 :: motifPower [0] (n + 1), some 0⟩ : Frame))
      (e1 : MotifEdge
        (⟨[12,9], [9], 0 :: 1 :: motifPower [0] (n + 1), some 0⟩ : Frame)
        (⟨[3,2], [9], 10 :: 1 :: 1 :: motifPower [0] (n + 1), none⟩ : Frame)),
      e0.overflow = 0 ∧ e1.overflow = 1 ∧
      e0.added = 0 ∧ e1.added = 0 ∧
      centralDefect
        (⟨[6,4], [9], 10 :: 0 :: motifPower [0] (n + 1), some 0⟩ : Frame) = 99 ∧
      (M : Int) * (10 : Int) ^ (n + 3) <
        quadraticProbe 10 (reflectedCarryValue
          (⟨[6,4], [9], 10 :: 0 :: motifPower [0] (n + 1), some 0⟩ : Frame)) := by
  refine ⟨M, edge (M + 1), onwardEdge M, rfl, rfl, rfl, rfl, input_defect (M + 1), ?_⟩
  rw [(nine_long_cap_defect_and_probe (M + 1)).2.2]
  have hpow := ten_power_ge_nat (M + 2)
  have hcast : ((M + 2 : Nat) : Int) = (M : Int) + 2 := by omega
  rw [hcast] at hpow
  have ha : (0 : Int) < 810000 * (10 : Int) ^ (M + 2) - (M : Int) := by omega
  have hb : (0 : Int) < (10 : Int) ^ (M + 3) := Int.pow_pos (by decide)
  have hprod := Int.mul_pos ha hb
  have he : 2 * (M + 1) + 3 = (M + 3) + (M + 2) := by omega
  rw [he, int_pow_add (10 : Int) (M + 3) (M + 2)]
  simp only [Int.sub_mul, Int.mul_assoc, Int.mul_left_comm, Int.mul_comm] at hprod ⊢
  omega

#print axioms P196.OriginalMotifNineLongCapProbe.nine_fixed_prefix_long_cap_edges
#print axioms P196.OriginalMotifNineLongCapProbe.nine_long_cap_defect_and_probe
#print axioms P196.OriginalMotifNineLongCapProbe.nine_long_cap_has_preserving_successor
#print axioms P196.OriginalMotifNineLongCapProbe.nine_extendible_normalized_probe_unbounded
end P196.OriginalMotifNineLongCapProbe

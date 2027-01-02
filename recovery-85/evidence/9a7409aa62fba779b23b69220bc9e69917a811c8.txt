import P196.OriginalMotifGeometricValue

/-!
Uniform right-cap padding for the unchanged complete original MotifEdge.
One entire input motif is prepended to every source right cap. Its original
closed loop supplies the extra suffix path; the bridge commutation transports
the output motif to the target cap without changing any copy gain.

The same complete returned path therefore admits arbitrary parameter-origin
shifts. Its unnormalized central defect scales by 10^motif.length, while the
cross-multiplied normalization by 10^right.length is invariant.
This is a conditional reparameterization, not a returned-cycle construction
from nothing, a phasewise stripping theorem, or an exclusion of any cycle.

Private path, word-shift, and coefficient-value adapters are literal reuse
from qualified MotifCertificate, ZeroRightNormalForm, and GeometricValue.
No imported private declaration is referenced. SOURCE_ONLY_UNCOMPILED.
-/
namespace P196.OriginalMotifRightPadding

open DecimalDigits FoldedDecimal
open Agent107.FoldedTransducer
open P196.OriginalForwardImage
open Agent104.DFASafety.FinitePrefixCertificate
open P196.OriginalArithmeticGuard (V)
open P196.OriginalMotifCertificate
open P196.OriginalMotifGeometricValue

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

private theorem path_append {s t : State} {xs ys : List Nat}
    (hp : PairPath s xs ys t) :
    ∀ {u : State} {zs ws : List Nat}, PairPath t zs ws u →
      PairPath s (xs ++ zs) (ys ++ ws) u := by
  induction hp with
  | nil s =>
      intro u zs ws hq
      exact hq
  | cons he ht ih =>
      intro u zs ws hq
      exact PairPath.cons he (ih hq)

private theorem motifPower_add (B : List Nat) (m n : Nat) :
    motifPower B (m + n) = motifPower B m ++ motifPower B n := by
  induction m with
  | zero => simp [motifPower]
  | succ m ih =>
    simpa only [Nat.succ_add, motifPower, List.append_assoc] using
      congrArg (fun xs : List Nat => B ++ xs) ih

private theorem right_shift_word (f : Frame) (q : Nat) (R0 : List Nat)
    (hR : f.right = motifPower f.motif q ++ R0) (k : Nat) :
    f.word k =
      (⟨f.left, f.motif, R0, f.center⟩ : Frame).word (k + q) := by
  change (⟨(f.left ++ motifPower f.motif (k + 1)) ++ f.right,
      f.center⟩ : Word) =
    ⟨(f.left ++ motifPower f.motif ((k + q) + 1)) ++ R0, f.center⟩
  apply congrArg (fun xs : List Nat => (⟨xs, f.center⟩ : Word))
  rw [hR]
  have hn : (k + 1) + q = (k + q) + 1 := by omega
  calc
    (f.left ++ motifPower f.motif (k + 1)) ++
        (motifPower f.motif q ++ R0) =
      (f.left ++ (motifPower f.motif (k + 1) ++
        motifPower f.motif q)) ++ R0 := by
          simp only [List.append_assoc]
    _ = (f.left ++ motifPower f.motif ((k + 1) + q)) ++ R0 := by
      rw [← motifPower_add]
    _ = (f.left ++ motifPower f.motif ((k + q) + 1)) ++ R0 := by
      rw [hn]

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

private theorem power_commute (B : List Nat) (n : Nat) :
    motifPower B n ++ B = B ++ motifPower B n := by
  induction n with
  | zero => simp only [motifPower, List.nil_append, List.append_nil]
  | succ n ih =>
      change (B ++ motifPower B n) ++ B = B ++ (B ++ motifPower B n)
      rw [List.append_assoc, ih]

/-- Move the parameter origin by one whole motif copy, retaining the literal
left cap, motif, and true center. -/
def rightPad (a : Frame) : Frame :=
  ⟨a.left, a.motif, a.motif ++ a.right, a.center⟩

/-- The padded family is the exact original family with parameter k+1. -/
theorem rightPad_word (a : Frame) (k : Nat) :
    (rightPad a).word k = a.word (k + 1) := by
  have hR : (rightPad a).right =
      motifPower (rightPad a).motif 1 ++ a.right := by
    simp only [rightPad, motifPower, List.append_nil]
  have h := right_shift_word (rightPad a) 1 a.right hR k
  simpa only [rightPad] using h

/-- Complete original edge padding. Overflow, port, finish, both gains,
bridge, and true terminal data are retained, including a nonempty bridge. -/
def rightPadEdge {a b : Frame} (e : MotifEdge a b) :
    MotifEdge (rightPad a) (rightPad b) :=
  { overflow := e.overflow
    port := e.port
    finish := e.finish
    outLeft := e.outLeft
    outMotif := e.outMotif
    outRight := e.outMotif ++ e.outRight
    bridge := e.bridge
    added := e.added
    leftAdded := e.leftAdded
    rightAdded := e.rightAdded
    added_split := e.added_split
    start_valid := e.start_valid
    prefixPath := e.prefixPath
    loop := e.loop
    suffix := path_append e.loop e.suffix
    terminal := e.terminal
    left_layout := e.left_layout
    bridge_layout := e.bridge_layout
    right_layout := by
      change e.bridge ++ ((e.outMotif ++ e.outRight) ++
          (terminalExtra e.finish a.center).toList) =
        motifPower b.motif e.rightAdded ++ (b.motif ++ b.right)
      calc
        _ = (e.bridge ++ e.outMotif) ++
            (e.outRight ++ (terminalExtra e.finish a.center).toList) := by
              simp only [List.append_assoc]
        _ = (b.motif ++ e.bridge) ++
            (e.outRight ++ (terminalExtra e.finish a.center).toList) := by
              rw [← e.bridge_layout]
        _ = b.motif ++ (e.bridge ++
            (e.outRight ++ (terminalExtra e.finish a.center).toList)) :=
          List.append_assoc _ _ _
        _ = b.motif ++ (motifPower b.motif e.rightAdded ++ b.right) := by
          rw [e.right_layout]
        _ = (b.motif ++ motifPower b.motif e.rightAdded) ++ b.right :=
          (List.append_assoc _ _ _).symm
        _ = (motifPower b.motif e.rightAdded ++ b.motif) ++ b.right := by
          rw [← power_commute]
        _ = motifPower b.motif e.rightAdded ++ (b.motif ++ b.right) :=
          List.append_assoc _ _ _
    center_layout := e.center_layout }

private theorem padded_central_coefficients (a : Frame) :
    fullCoefficients (⟨(rightPad a).right, (rightPad a).center⟩ : Word) =
      a.motif ++ (fullCoefficients (⟨a.right, a.center⟩ : Word) ++
        a.motif.reverse) := by
  simp only [rightPad, fullCoefficients, List.reverse_append, List.append_assoc]

private theorem padded_central_value (a : Frame) :
    (V (⟨(rightPad a).right, (rightPad a).center⟩ : Word) : Int) =
      coefficientValue a.motif + (10 : Int) ^ a.motif.length *
        ((V (⟨a.right, a.center⟩ : Word) : Int) +
          (10 : Int) ^ width (⟨a.right, a.center⟩ : Word) *
            coefficientValue a.motif.reverse) := by
  change coefficientValue
      (fullCoefficients (⟨(rightPad a).right, (rightPad a).center⟩ : Word)) = _
  rw [padded_central_coefficients, coefficientValue_append,
    coefficientValue_append]
  rfl

private theorem padded_central_width (a : Frame) :
    width (⟨(rightPad a).right, (rightPad a).center⟩ : Word) =
      (a.motif.length + width (⟨a.right, a.center⟩ : Word)) +
        a.motif.length := by
  change (fullCoefficients
      (⟨(rightPad a).right, (rightPad a).center⟩ : Word)).length =
    (a.motif.length +
      (fullCoefficients (⟨a.right, a.center⟩ : Word)).length) +
        a.motif.length
  rw [padded_central_coefficients, List.length_append, List.length_append,
    List.length_reverse]
  omega

/-- Exact defect scaling, with arbitrary motif and either true center.
No digit bound, edge, safety, or actual entry premise is needed. -/
theorem centralDefect_rightPad (a : Frame) :
    centralDefect (rightPad a) =
      (10 : Int) ^ a.motif.length * centralDefect a := by
  have hpow :
      (10 : Int) ^ width
        (⟨(rightPad a).right, (rightPad a).center⟩ : Word) =
      ((10 : Int) ^ a.motif.length *
        (10 : Int) ^ width (⟨a.right, a.center⟩ : Word)) *
          (10 : Int) ^ a.motif.length := by
    rw [padded_central_width, int_pow_add, int_pow_add]
  unfold centralDefect
  change coefficientValue a.motif +
      ((10 : Int) ^ a.motif.length - 1) *
        (V (⟨(rightPad a).right, (rightPad a).center⟩ : Word) : Int) -
      (10 : Int) ^ width
        (⟨(rightPad a).right, (rightPad a).center⟩ : Word) *
          coefficientValue a.motif.reverse =
    (10 : Int) ^ a.motif.length *
      (coefficientValue a.motif +
        ((10 : Int) ^ a.motif.length - 1) *
          (V (⟨a.right, a.center⟩ : Word) : Int) -
        (10 : Int) ^ width (⟨a.right, a.center⟩ : Word) *
          coefficientValue a.motif.reverse)
  rw [padded_central_value, hpow]
  simp only [Int.mul_add, Int.add_mul, Int.mul_sub, Int.sub_mul,
    Int.mul_one, Int.one_mul, Int.mul_assoc, Int.mul_left_comm, Int.mul_comm]
  omega

/-- Cross multiplication states the exact scale-normalized defect invariant
without introducing a rational quotient or selecting a canonical right cap. -/
theorem rightPad_normalized_defect (a : Frame) :
    (10 : Int) ^ a.right.length * centralDefect (rightPad a) =
      (10 : Int) ^ (rightPad a).right.length * centralDefect a := by
  have hr : (rightPad a).right.length = a.motif.length + a.right.length :=
    List.length_append _ _
  rw [hr, centralDefect_rightPad, int_pow_add]
  simp only [Int.mul_assoc, Int.mul_left_comm, Int.mul_comm]

/-- Any supplied positive returned path with a nonzero initial nine defect
has another complete returned representation with the same left/port/calendar
and gains, but a different raw defect. This remains conditional on that full
path; it establishes no returned path exists. -/
theorem returned_nine_padding_nonunique
    (p : Nat) (hp : 0 < p) (f : Nat → Frame)
    (e : ∀ j, j < p → MotifEdge (f j) (f (j + 1)))
    (hreturn : f p = f 0) (hInitial : (f 0).motif = [9])
    (hDefect : centralDefect (f 0) ≠ 0) :
    ∃ (g : Nat → Frame)
      (v : ∀ j, j < p → MotifEdge (g j) (g (j + 1))),
      g p = g 0 ∧
      (∀ j, g j = rightPad (f j)) ∧
      (∀ j (hj : j < p),
        (v j hj).overflow = (e j hj).overflow ∧
        (v j hj).port = (e j hj).port ∧
        (v j hj).finish = (e j hj).finish ∧
        (v j hj).outLeft = (e j hj).outLeft ∧
        (v j hj).outMotif = (e j hj).outMotif ∧
        (v j hj).bridge = (e j hj).bridge ∧
        (v j hj).added = (e j hj).added ∧
        (v j hj).leftAdded = (e j hj).leftAdded ∧
        (v j hj).rightAdded = (e j hj).rightAdded) ∧
      centralDefect (g 0) ≠ centralDefect (f 0) := by
  let g : Nat → Frame := fun j => rightPad (f j)
  let v : ∀ j, j < p → MotifEdge (g j) (g (j + 1)) :=
    fun j hj => rightPadEdge (e j hj)
  refine ⟨g, v, congrArg rightPad hreturn, (fun _ => rfl), ?_, ?_⟩
  · intro j hj
    exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  · have hscale := centralDefect_rightPad (f 0)
    rw [hInitial] at hscale
    change centralDefect (g 0) = 10 * centralDefect (f 0) at hscale
    intro he
    have hz : centralDefect (f 0) = 0 := by omega
    exact hDefect hz

#print axioms P196.OriginalMotifRightPadding.rightPad
#print axioms P196.OriginalMotifRightPadding.rightPad_word
#print axioms P196.OriginalMotifRightPadding.rightPadEdge
#print axioms P196.OriginalMotifRightPadding.centralDefect_rightPad
#print axioms P196.OriginalMotifRightPadding.rightPad_normalized_defect
#print axioms P196.OriginalMotifRightPadding.returned_nine_padding_nonunique

end P196.OriginalMotifRightPadding

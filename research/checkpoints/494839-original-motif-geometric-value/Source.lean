import P196.OriginalMotifCertificate

/-!
Exact geometric value and carry correction for arbitrary original Frames.
All coefficients refer to the unchanged literal numeric value V.
The fixed-frame quadratic formula does not assert a homogeneous transport law.
The complete original edge below disproves bare doubling of its middle defect.
SOURCE_ONLY_UNCOMPILED. No source or kernel execution is reported.
The geometric-word route is credited to the existing N29 paper report
004e62fe0c98bd7ac850df0ce51146c08068e2d6; no theorem is imported from that report.
-/
namespace P196.OriginalMotifGeometricValue

open DecimalDigits FoldedDecimal
open Agent107.FoldedTransducer
open Agent104.DFASafety.FinitePrefixCertificate
open P196.OriginalForwardImage P196.OriginalMotifCertificate
open P196.OriginalArithmeticGuard (V)

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

/-- Original little-endian coefficient evaluation, embedded in the integers. -/
def coefficientValue (xs : List Nat) : Int :=
  (value (fun i => xs.getD i 0) xs.length : Nat)

/-- The exact middle coefficient after removing the left-cap scale.
The central word retains the entire right cap and the true Option center. -/
def centralDefect (f : Frame) : Int :=
  coefficientValue f.motif +
    ((10 : Int) ^ f.motif.length - 1) *
      (V (⟨f.right, f.center⟩ : Word) : Int) -
    (10 : Int) ^ width (⟨f.right, f.center⟩ : Word) *
      coefficientValue f.motif.reverse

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

private theorem int_pow_mul (a : Int) (m n : Nat) :
    a ^ (m * n) = (a ^ m) ^ n := by
  induction n with
  | zero => simp only [Nat.mul_zero, Int.pow_zero]
  | succ n ih =>
      rw [Nat.mul_succ, int_pow_add, ih, Int.pow_succ]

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

private def geometricSum (T : Int) : Nat → Int
  | 0 => 0
  | n + 1 => 1 + T * geometricSum T n

private theorem power_value (B : List Nat) (n : Nat) :
    coefficientValue (motifPower B n) =
      coefficientValue B * geometricSum ((10 : Int) ^ B.length) n := by
  induction n with
  | zero => simp only [motifPower, coefficientValue_nil, geometricSum, Int.mul_zero]
  | succ n ih =>
      rw [motifPower, coefficientValue_append, ih, geometricSum]
      simp only [Int.mul_add, Int.mul_one, Int.mul_assoc, Int.mul_left_comm,
        Int.mul_comm]
      simp only [Int.one_mul]

private theorem geometricSum_closed (T : Int) (n : Nat) :
    (T - 1) * geometricSum T n = T ^ n - 1 := by
  induction n with
  | zero =>
      simp only [geometricSum, Int.mul_zero, Int.pow_zero, Int.sub_self]
  | succ n ih =>
      rw [geometricSum, Int.mul_add, Int.mul_one]
      have hm : (T - 1) * (T * geometricSum T n) =
          T * ((T - 1) * geometricSum T n) := by
        simp only [Int.mul_assoc, Int.mul_left_comm, Int.mul_comm]
      rw [hm, ih, Int.pow_succ, Int.mul_sub, Int.mul_one]
      have hc : T * T ^ n = T ^ n * T := Int.mul_comm _ _
      rw [hc]
      omega

private theorem surrounded_power_value (L B M : List Nat) (n : Nat) :
    coefficientValue (L ++ (motifPower B n ++
      (M ++ ((motifPower B n).reverse ++ L.reverse)))) =
    coefficientValue L + (10 : Int) ^ L.length *
      (coefficientValue B * geometricSum ((10 : Int) ^ B.length) n +
        ((10 : Int) ^ B.length) ^ n *
          (coefficientValue M + (10 : Int) ^ M.length *
            (coefficientValue B.reverse * geometricSum ((10 : Int) ^ B.length) n +
              ((10 : Int) ^ B.length) ^ n * coefficientValue L.reverse))) := by
  rw [coefficientValue_append L _, coefficientValue_append (motifPower B n) _,
    coefficientValue_append M _,
    coefficientValue_append (motifPower B n).reverse L.reverse]
  simp only [power_reverse, power_value, power_length,
    List.length_reverse, int_pow_mul]

private theorem frame_value_geometric (f : Frame) (k : Nat) :
    let A : Int := 10 ^ f.left.length
    let T : Int := 10 ^ f.motif.length
    let X : Int := T ^ (k + 1)
    let S : Int := geometricSum T (k + 1)
    let W : Int := 10 ^ width (⟨f.right, f.center⟩ : Word)
    (V (f.word k) : Int) =
      coefficientValue f.left +
        A * (coefficientValue f.motif * S +
          X * ((V (⟨f.right, f.center⟩ : Word) : Int) +
            W * (coefficientValue f.motif.reverse * S +
              X * coefficientValue f.left.reverse))) := by
  have hfull : fullCoefficients (f.word k) =
      f.left ++ (motifPower f.motif (k + 1) ++
        (fullCoefficients (⟨f.right, f.center⟩ : Word) ++
          ((motifPower f.motif (k + 1)).reverse ++ f.left.reverse))) := by
    simp only [fullCoefficients, Frame.word, List.reverse_append, List.append_assoc]
  change coefficientValue (fullCoefficients (f.word k)) = _
  rw [hfull]
  exact surrounded_power_value f.left f.motif
    (fullCoefficients (⟨f.right, f.center⟩ : Word)) (k + 1)

private theorem quadratic_expand
    (A K X S L P Z W Q R : Int) (h : K * S = X - 1) :
    K * (L + A * (P * S + X * (Z + W * (Q * S + X * R)))) =
      K * L - A * P + A * (P + K * Z - W * Q) * X +
        A * W * (Q + K * R) * (X * X) := by
  calc
    K * (L + A * (P * S + X * (Z + W * (Q * S + X * R)))) =
        K * L + A * P * (K * S) + A * X * K * Z +
          A * X * W * Q * (K * S) + A * X * W * X * K * R := by
      simp only [Int.mul_add, Int.add_mul, Int.mul_assoc, Int.mul_left_comm,
        Int.mul_comm, Int.add_assoc, Int.add_left_comm, Int.add_comm]
    _ = K * L - A * P + A * (P + K * Z - W * Q) * X +
        A * W * (Q + K * R) * (X * X) := by
      simp only [h, Int.mul_sub, Int.sub_mul, Int.mul_one, Int.one_mul,
        Int.mul_add, Int.add_mul, Int.mul_assoc, Int.mul_left_comm, Int.mul_comm]
      omega

/-- Exact denominator-cleared quadratic for every original Frame, including
empty motifs and either true center. No digit bound or edge is needed. -/
theorem frame_value_quadratic (f : Frame) (k : Nat) :
    let A : Int := 10 ^ f.left.length
    let T : Int := 10 ^ f.motif.length
    let X : Int := T ^ (k + 1)
    let W : Int := 10 ^ width (⟨f.right, f.center⟩ : Word)
    (T - 1) * (V (f.word k) : Int) =
      (T - 1) * coefficientValue f.left - A * coefficientValue f.motif +
        A * centralDefect f * X +
        A * W * (coefficientValue f.motif.reverse +
          (T - 1) * coefficientValue f.left.reverse) * (X * X) := by
  dsimp only
  rw [frame_value_geometric]
  unfold centralDefect
  exact quadratic_expand _ _ _ _ _ _ _ _ _ _
    (geometricSum_closed ((10 : Int) ^ f.motif.length) (k + 1))

private theorem reflected_value_succ (d : Nat → Nat) (L : Nat) :
    value (reflected d (L + 1)) (L + 1) =
      d L + 10 * value (reflected d L) L := by
  rw [value_shift]
  have hhead : reflected d (L + 1) 0 = d L := by
    simp only [reflected, Nat.add_sub_cancel, Nat.sub_zero]
  rw [hhead]
  apply congrArg (fun z : Nat => d L + 10 * z)
  apply value_congr
  intro i hi
  change d (L + 1 - 1 - (i + 1)) = d (L - 1 - i)
  congr 1
  omega

/-- Original carries give the exact reflected-value correction.
The complete reversed carry word is retained, including its zero boundary. -/
theorem reflected_output_carry (q : Nat → Nat) (L : Nat) :
    value (reflected (output q) L) L +
      99 * value (reflected (carry q) L) L + 10 * carry q L =
        value (reflected q L) L := by
  induction L with
  | zero => rfl
  | succ L ih =>
      rw [reflected_value_succ, reflected_value_succ, reflected_value_succ]
      have hc := column_equation q L
      simp only [Nat.mul_add] at *
      omega

private theorem reflected_extended_value (q : Nat → Nat) (L : Nat) :
    value (reflected (extended q L) (L + 1)) (L + 1) =
      carry q L + 10 * value (reflected (output q) L) L := by
  rw [reflected_value_succ]
  have hv : value (reflected (extended q L) L) L =
      value (reflected (output q) L) L := by
    apply value_congr
    intro i hi
    change extended q L (L - 1 - i) = output q (L - 1 - i)
    exact if_pos (by omega)
  rw [hv]
  simp only [extended, Nat.lt_irrefl, if_false]

/-- The exact original numeric step is affine in its current value with
a nonnegative, explicitly weighted carry correction. Overflow selects
eleven, not two; no correction is discarded. -/
theorem original_value_carry_correction (L : Nat) (q : Nat → Nat)
    (ha : Admissible L q) :
    value (nextColumns q L) (nextWidth q L) +
      99 * ((if carry q L = 0 then 1 else 10) *
        value (reflected (carry q) L) L + carry q L) =
      (if carry q L = 0 then 2 else 11) * value q L := by
  have hr : value (reflected q L) L = value q L := by
    apply value_congr
    intro i hi
    exact (ha.2.2.2.1 i hi).symm
  have hc := carry_bounded q L ha.2.2.1 L (Nat.le_refl _)
  have ho := value_output q L
  have hb := reflected_output_carry q L
  rw [hr] at hb
  by_cases hz : carry q L = 0
  · have hn : nextColumns q L =
        fun i => output q i + reflected (output q) L i := by
      funext i
      exact if_pos hz
    rw [hn]
    simp only [nextWidth, if_pos hz]
    rw [value_add]
    rw [hz] at ho hb ⊢
    simp only [Nat.zero_mul, Nat.add_zero, Nat.one_mul] at ho hb ⊢
    omega
  · have hone : carry q L = 1 := by omega
    have he : value (extended q L) (L + 1) = value q L := by
      rw [value_extended]
      exact ho
    have hre := reflected_extended_value q L
    rw [hone] at hre
    have hn : nextColumns q L =
        fun i => extended q L i + reflected (extended q L) (L + 1) i := by
      funext i
      exact if_neg hz
    rw [hn]
    simp only [nextWidth, if_neg hz]
    rw [value_add, he, hre, hone]
    rw [hone] at hb
    simp only [Nat.mul_add]
    omega

/-- Every supplied original edge inherits the literal carry correction at
the same source word and its exact successor exponent. -/
theorem motif_edge_value_carry_correction {a b : Frame} (e : MotifEdge a b)
    (k : Nat) :
    let q := columns (a.word k)
    let L := width (a.word k)
    V (b.word (k + e.added)) +
      99 * ((if carry q L = 0 then 1 else 10) *
        value (reflected (carry q) L) L + carry q L) =
      (if carry q L = 0 then 2 else 11) * V (a.word k) := by
  have hs := motif_edge_sound e k
  have ha := ready_admissible hs.1
  have hstep := congrArg V hs.2
  change V (foldPrefix (nextWidth (columns (a.word k)) (width (a.word k)))
    (nextColumns (columns (a.word k)) (width (a.word k)))) =
      V (b.word (k + e.added)) at hstep
  rw [P196.OriginalArithmeticGuard.V_foldPrefix
    (NormalizationBridge.admissible_next _ _ ha)] at hstep
  have hb := hstep.symm
  dsimp only
  rw [hb]
  exact original_value_carry_correction _ _ ha

private def defectInput : Frame := ⟨[2,10], [6,12], [5], some 0⟩
private def defectOutput : Frame := ⟨[5,0], [14,4], [11], some 0⟩
private def defectPort : State := ⟨0, 1, 0, -1, true⟩
private def defectMiddle : State := ⟨0, 0, 1, -1, true⟩
private def defectFinish : State := ⟨0, 0, 0, -1, true⟩

private def defectEdge : MotifEdge defectInput defectOutput := by
  have h2 : Transition (initial 0) 2 defectMiddle := by decide
  have h10 : Transition defectMiddle 10 defectPort := by decide
  have h6 : Transition defectPort 6 defectMiddle := by decide
  have h12 : Transition defectMiddle 12 defectPort := by decide
  have h5 : Transition defectPort 5 defectFinish := by decide
  have he2 : emit (initial 0) 2 defectMiddle.high = 5 := by decide
  have he10 : emit defectMiddle 10 defectPort.high = 0 := by decide
  have he6 : emit defectPort 6 defectMiddle.high = 14 := by decide
  have he12 : emit defectMiddle 12 defectPort.high = 4 := by decide
  have he5 : emit defectPort 5 defectFinish.high = 11 := by decide
  have hpRaw := PairPath.cons h2 (PairPath.cons h10 (PairPath.nil defectPort))
  have hlRaw := PairPath.cons h6 (PairPath.cons h12 (PairPath.nil defectPort))
  have hsRaw := PairPath.cons h5 (PairPath.nil defectFinish)
  have hp : PairPath (initial 0) [2,10] [5,0] defectPort := by
    simpa only [he2, he10] using hpRaw
  have hl : PairPath defectPort [6,12] [14,4] defectPort := by
    simpa only [he6, he12] using hlRaw
  have hs : PairPath defectPort [5] [11] defectFinish := by
    simpa only [he5] using hsRaw
  exact {
    overflow := 0
    port := defectPort
    finish := defectFinish
    outLeft := [5,0]
    outMotif := [14,4]
    outRight := [11]
    bridge := []
    added := 0
    leftAdded := 0
    rightAdded := 0
    added_split := rfl
    start_valid := by decide
    prefixPath := hp
    loop := hl
    suffix := hs
    terminal := by decide
    left_layout := rfl
    bridge_layout := rfl
    right_layout := rfl
    center_layout := rfl
  }

/-- A complete nonconstant-motif edge disproves bare middle-defect
doubling. It retains the exact finite caps, port, finish and true center
for every exponent. No returned cycle or actual196 entry is asserted. -/
theorem full_cap_edge_not_bare_doubling :
    ∃ (a b : Frame) (e : MotifEdge a b),
      a = (⟨[2,10], [6,12], [5], some 0⟩ : Frame) ∧
      b = (⟨[5,0], [14,4], [11], some 0⟩ : Frame) ∧
      e.overflow = 0 ∧
      e.port = (⟨0,1,0,-1,true⟩ : State) ∧
      e.finish = (⟨0,0,0,-1,true⟩ : State) ∧
      e.added = 0 ∧
      centralDefect a = -21879 ∧ centralDefect b = -33957 ∧
      centralDefect b - 2 * centralDefect a = (99 : Int) * 99 ∧
      ∀ k : Nat, Ready (a.word k) ∧ stepWord (a.word k) = b.word k := by
  refine ⟨defectInput, defectOutput, defectEdge, rfl, rfl, rfl, rfl, rfl,
    rfl, by decide, by decide, by decide, ?_⟩
  intro k
  have h := motif_edge_sound defectEdge k
  simpa only [show defectEdge.added = 0 from rfl, Nat.add_zero] using h

#print axioms P196.OriginalMotifGeometricValue.frame_value_quadratic
#print axioms P196.OriginalMotifGeometricValue.reflected_output_carry
#print axioms P196.OriginalMotifGeometricValue.original_value_carry_correction
#print axioms P196.OriginalMotifGeometricValue.motif_edge_value_carry_correction
#print axioms P196.OriginalMotifGeometricValue.full_cap_edge_not_bare_doubling

end P196.OriginalMotifGeometricValue

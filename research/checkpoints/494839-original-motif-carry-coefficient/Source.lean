import P196.OriginalMotifGeometricValue
import P196.OriginalMotifCycleBudget

/-!
The original carry correction has a finite three-exponent middle coefficient.
The formula keeps its full right-cap carry term, without a cancellation claim.
Two complete edges with the same ports, centers, cap lengths and motif data
show that the correction is not a function of those interface fields alone.
SOURCE_ONLY_UNCOMPILED. No native evaluation or finite grid is reported.
-/
namespace P196.OriginalMotifCarryCoefficient

open DecimalDigits FoldedDecimal
open Agent107.FoldedTransducer
open Agent104.DFASafety.FinitePrefixCertificate
open P196.OriginalForwardImage P196.OriginalMotifCertificate
open P196.OriginalMotifGeometricValue
open P196.OriginalArithmeticGuard (V)

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 6000000

/-- A finite linear probe at three successive motif exponents. -/
def quadraticProbe (T : Int) (v : Nat → Int) : Int :=
  (T * T + 1) * v 1 - v 2 - T * T * v 0

/-- The literal reversed original carry value of the complete input word. -/
def reflectedCarryValue (f : Frame) (k : Nat) : Int :=
  let q := columns (f.word k)
  let L := width (f.word k)
  (value (reflected (carry q) L) L : Nat)

-- The following two private adapters are literal visibility copies of
-- OriginalMotifCertificate.path_append and loop_power; no new path semantics.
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

private theorem loop_power {s : State} {B C : List Nat}
    (h : PairPath s B C s) (n : Nat) :
    PairPath s (motifPower B n) (motifPower C n) s := by
  induction n with
  | zero => exact PairPath.nil s
  | succ n ih => exact path_append h ih

/-- The edge's declared overflow is the actual carry of its full input word,
for every exponent. This uses the accepted original trace uniqueness. -/
theorem motif_edge_carry {a b : Frame} (e : MotifEdge a b) (k : Nat) :
    carry (columns (a.word k)) (width (a.word k)) = e.overflow := by
  let w := a.word k
  let L := width w
  let q := columns w
  have hr : Ready w := (motif_edge_sound e k).1
  have hp : PairPath (initial e.overflow) w.pairs
      ((e.outLeft ++ motifPower e.outMotif (k + 1)) ++ e.outRight) e.finish :=
    path_append (path_append e.prefixPath (loop_power e.loop (k + 1))) e.suffix
  obtain ⟨p, h0, hend, htrans, _⟩ := hp.realization
  have hf : foldPrefix L q = w := ready_fold hr
  have hhalf : L / 2 = w.pairs.length := by
    have h := congrArg (fun z : Word => z.pairs.length) hf
    simpa only [foldPrefix, List.length_ofFn] using h
  have hcenter : inputCenter L q = w.center :=
    congrArg Word.center hf
  have hcolumns : ∀ j, j < L / 2 → q j = w.pairs.getD j 0 := by
    intro j hj
    have h := congrArg (fun z : Word => z.pairs.getD j 0) hf
    change (List.ofFn (fun i : Fin (L / 2) => q i.val)).getD j 0 =
      w.pairs.getD j 0 at h
    simpa only [List.getD_eq_getElem?_getD, List.getElem?_ofFn,
      dif_pos hj, Option.getD_some] using h
  have hp' : Accepts L q p := by
    refine ⟨⟨e.overflow, e.start_valid, h0⟩, ?_, ?_⟩
    · intro j hj
      rw [hcolumns j hj]
      apply htrans j
      simpa only [← hhalf] using hj
    · rw [hhalf, hend, hcenter]
      exact e.terminal
  have hc := (accepting_carries L q p (ready_admissible hr) hp').2 0
    (Nat.zero_le (L / 2))
  have h : e.overflow = carry q L := by
    simpa only [h0, initial, Nat.sub_zero] using hc
  exact h.symm

private theorem probe_scaled_quadratic
    (K T U a b c v0 v1 v2 : Int)
    (h0 : K * v0 = a + b * U + c * (U * U))
    (h1 : K * v1 = a + b * (U * T) + c * ((U * T) * (U * T)))
    (h2 : K * v2 = a + b * ((U * T) * T) +
      c * (((U * T) * T) * ((U * T) * T))) :
    K * ((T * T + 1) * v1 - v2 - T * T * v0) =
      b * U * T * ((T - 1) * (T - 1)) := by
  calc
    K * ((T * T + 1) * v1 - v2 - T * T * v0) =
        (T * T + 1) * (K * v1) - K * v2 - T * T * (K * v0) := by
      simp only [Int.mul_sub, Int.mul_assoc, Int.mul_left_comm, Int.mul_comm]
    _ = (T * T + 1) * (a + b * (U * T) + c * ((U * T) * (U * T))) -
        (a + b * ((U * T) * T) + c * (((U * T) * T) * ((U * T) * T))) -
        T * T * (a + b * U + c * (U * U)) := by rw [h0, h1, h2]
    _ = b * U * T * ((T - 1) * (T - 1)) := by
      simp only [Int.mul_add, Int.add_mul, Int.mul_sub, Int.sub_mul,
        Int.mul_one, Int.one_mul, Int.mul_assoc, Int.mul_left_comm, Int.mul_comm]
      omega

/-- The probe removes the constant and quadratic coefficients of the exact
single-denominator formula. The squared factor is the probe's annihilator. -/
theorem frame_middle_probe (f : Frame) (g : Nat) :
    let T : Int := 10 ^ f.motif.length
    (T - 1) * quadraticProbe T (fun j => (V (f.word (g + j)) : Int)) =
      (10 : Int) ^ f.left.length * centralDefect f *
        T ^ (g + 1) * T * ((T - 1) * (T - 1)) := by
  let T : Int := 10 ^ f.motif.length
  let A : Int := 10 ^ f.left.length
  let W : Int := 10 ^ width (⟨f.right, f.center⟩ : Word)
  let U : Int := T ^ (g + 1)
  let Z : Int := (T - 1) * coefficientValue f.left - A * coefficientValue f.motif
  let B : Int := A * centralDefect f
  let C : Int := A * W * (coefficientValue f.motif.reverse +
    (T - 1) * coefficientValue f.left.reverse)
  have hU1 : T ^ ((g + 1) + 1) = U * T := Int.pow_succ T (g + 1)
  have hU2 : T ^ ((g + 2) + 1) = (U * T) * T := by
    have hn : (g + 2) + 1 = ((g + 1) + 1) + 1 := by omega
    rw [hn, Int.pow_succ, hU1]
  have h0 : (T - 1) * (V (f.word (g + 0)) : Int) =
      Z + B * U + C * (U * U) := by
    simpa only [Nat.add_zero] using frame_value_quadratic f g
  have h1 := frame_value_quadratic f (g + 1)
  change (T - 1) * (V (f.word (g + 1)) : Int) =
    Z + B * T ^ ((g + 1) + 1) +
      C * (T ^ ((g + 1) + 1) * T ^ ((g + 1) + 1)) at h1
  simp only [hU1] at h1
  have h2 := frame_value_quadratic f (g + 2)
  change (T - 1) * (V (f.word (g + 2)) : Int) =
    Z + B * T ^ ((g + 2) + 1) +
      C * (T ^ ((g + 2) + 1) * T ^ ((g + 2) + 1)) at h2
  simp only [hU2] at h2
  exact probe_scaled_quadratic (T - 1) T U Z B C _ _ _ h0 h1 h2

private theorem probe_affine (T d h F : Int) (a b c : Nat → Int)
    (he : ∀ k, b k + 99 * (d * c k + h) = F * a k) :
    quadraticProbe T b + 99 * d * quadraticProbe T c =
      F * quadraticProbe T a := by
  have h0 := congrArg (fun z : Int => (T * T) * z) (he 0)
  have h1 := congrArg (fun z : Int => (T * T + 1) * z) (he 1)
  have h2 := he 2
  unfold quadraticProbe
  simp only [Int.mul_add, Int.add_mul, Int.mul_sub, Int.sub_mul,
    Int.mul_one, Int.one_mul, Int.mul_assoc, Int.mul_left_comm, Int.mul_comm] at h0 h1 h2 ⊢
  omega

/-- Three finite original carry values give the exact edge correction.
The constant overflow boundary cancels only inside this explicit probe. -/
theorem edge_probe_correction {a b : Frame} (e : MotifEdge a b) :
    let T : Int := 10 ^ a.motif.length
    let D : Int := (if e.overflow = 0 then 1 else 10 : Nat)
    let F : Int := (if e.overflow = 0 then 2 else 11 : Nat)
    quadraticProbe T (fun j => (V (b.word (e.added + j)) : Int)) +
      99 * D * quadraticProbe T (reflectedCarryValue a) =
        F * quadraticProbe T (fun j => (V (a.word j) : Int)) := by
  let T : Int := 10 ^ a.motif.length
  let D : Int := (if e.overflow = 0 then 1 else 10 : Nat)
  let F : Int := (if e.overflow = 0 then 2 else 11 : Nat)
  apply probe_affine T D (e.overflow : Int) F
  intro k
  have h := motif_edge_value_carry_correction e k
  dsimp only at h
  simp only [motif_edge_carry e k] at h
  rw [Nat.add_comm k e.added] at h
  have hc := congrArg Int.ofNat h
  simpa only [Int.ofNat_add, Int.ofNat_mul] using hc

/-- Exact transport of the arbitrary Frame's middle coefficient.
The full right-cap carry probe remains visible; no cycle telescope is assumed. -/
theorem motif_edge_middle_transport {a b : Frame} (e : MotifEdge a b) :
    let T : Int := 10 ^ a.motif.length
    let D : Int := (if e.overflow = 0 then 1 else 10 : Nat)
    let F : Int := (if e.overflow = 0 then 2 else 11 : Nat)
    (10 : Int) ^ b.left.length * centralDefect b *
        T ^ (e.added + 1) * T * ((T - 1) * (T - 1)) +
      99 * D * (T - 1) * quadraticProbe T (reflectedCarryValue a) =
        F * ((10 : Int) ^ a.left.length * centralDefect a *
          T * T * ((T - 1) * (T - 1))) := by
  let T : Int := 10 ^ a.motif.length
  let D : Int := (if e.overflow = 0 then 1 else 10 : Nat)
  let F : Int := (if e.overflow = 0 then 2 else 11 : Nat)
  have he := edge_probe_correction e
  change quadraticProbe T (fun j => (V (b.word (e.added + j)) : Int)) +
    99 * D * quadraticProbe T (reflectedCarryValue a) =
      F * quadraticProbe T (fun j => (V (a.word j) : Int)) at he
  have h := congrArg (fun z : Int => (T - 1) * z) he
  have hb := frame_middle_probe b e.added
  dsimp only at hb
  simp only [P196.OriginalMotifCycleBudget.edge_motif_length e] at hb
  have ha : (T - 1) * quadraticProbe T (fun j => (V (a.word j) : Int)) =
      (10 : Int) ^ a.left.length * centralDefect a *
        T * T * ((T - 1) * (T - 1)) := by
    simpa only [Nat.zero_add, Int.pow_succ, Int.pow_zero, Int.one_mul] using
      frame_middle_probe a 0
  have hx : (T - 1) *
      quadraticProbe T (fun j => (V (b.word (e.added + j)) : Int)) +
      99 * D * ((T - 1) * quadraticProbe T (reflectedCarryValue a)) =
        F * ((T - 1) * quadraticProbe T (fun j => (V (a.word j) : Int))) := by
    simpa only [Int.mul_add, Int.mul_assoc, Int.mul_left_comm, Int.mul_comm] using h
  rw [hb, ha] at hx
  simpa only [Int.mul_assoc] using hx

private def capPort : State := ⟨0, 1, 0, -1, true⟩
private def capMiddle : State := ⟨0, 0, 1, -1, true⟩
private def capFinish : State := ⟨0, 0, 0, -1, true⟩
private def capInput (R : List Nat) : Frame := ⟨[2,10], [6,12], R, some 0⟩
private def capOutput (R : List Nat) : Frame := ⟨[5,0], [14,4], R, some 0⟩

-- The prefix and nonconstant loop are the exact already-recorded constructor
-- design. Only the two explicit right-cap paths differ below.
private def capEdge {R S : List Nat}
    (hs : PairPath capPort R S capFinish) :
    MotifEdge (capInput R) (capOutput S) := by
  have h2 : Transition (initial 0) 2 capMiddle := by decide
  have h10 : Transition capMiddle 10 capPort := by decide
  have h6 : Transition capPort 6 capMiddle := by decide
  have h12 : Transition capMiddle 12 capPort := by decide
  have he2 : emit (initial 0) 2 capMiddle.high = 5 := by decide
  have he10 : emit capMiddle 10 capPort.high = 0 := by decide
  have he6 : emit capPort 6 capMiddle.high = 14 := by decide
  have he12 : emit capMiddle 12 capPort.high = 4 := by decide
  have hpRaw := PairPath.cons h2 (PairPath.cons h10 (PairPath.nil capPort))
  have hlRaw := PairPath.cons h6 (PairPath.cons h12 (PairPath.nil capPort))
  have hp : PairPath (initial 0) [2,10] [5,0] capPort := by
    simpa only [he2, he10] using hpRaw
  have hl : PairPath capPort [6,12] [14,4] capPort := by
    simpa only [he6, he12] using hlRaw
  exact {
    overflow := 0
    port := capPort
    finish := capFinish
    outLeft := [5,0]
    outMotif := [14,4]
    outRight := S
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
      change Terminal capFinish (some 0)
      decide
    left_layout := rfl
    bridge_layout := rfl
    right_layout := by
      change S ++ [] = S
      exact List.append_nil S
    center_layout := rfl
  }

private theorem suffix55 : PairPath capPort [5,5] [11,10] capFinish := by
  have h5 : Transition capPort 5 capFinish := by decide
  have h5' : Transition capFinish 5 capFinish := by decide
  have he5 : emit capPort 5 capFinish.high = 11 := by decide
  have he5' : emit capFinish 5 capFinish.high = 10 := by decide
  have h := PairPath.cons h5 (PairPath.cons h5' (PairPath.nil capFinish))
  simpa only [he5, he5'] using h

private theorem suffix95 : PairPath capPort [9,5] [9,11] capFinish := by
  have h9 : Transition capPort 9 capPort := by decide
  have h5 : Transition capPort 5 capFinish := by decide
  have he9 : emit capPort 9 capPort.high = 9 := by decide
  have he5 : emit capPort 5 capFinish.high = 11 := by decide
  have h := PairPath.cons h9 (PairPath.cons h5 (PairPath.nil capFinish))
  simpa only [he9, he5] using h

private def edge55 : MotifEdge (capInput [5,5]) (capOutput [11,10]) :=
  capEdge suffix55
private def edge95 : MotifEdge (capInput [9,5]) (capOutput [9,11]) :=
  capEdge suffix95

/-- Even equal ports, finish, true centers, motifs, left caps, gains, bridges
and right-cap lengths do not determine the middle correction or its sign.
Both witnesses are complete original all-exponent edges. Neither is asserted
to return as a full cycle or to have an actual196 entry. -/
theorem same_interface_opposite_middle_corrections :
    ∃ (a0 b0 a1 b1 : Frame) (e0 : MotifEdge a0 b0) (e1 : MotifEdge a1 b1),
      (a0 = (⟨[2,10], [6,12], [5,5], some 0⟩ : Frame) ∧
       b0 = (⟨[5,0], [14,4], [11,10], some 0⟩ : Frame) ∧
       a1 = (⟨[2,10], [6,12], [9,5], some 0⟩ : Frame) ∧
       b1 = (⟨[5,0], [14,4], [9,11], some 0⟩ : Frame) ∧
       e0.overflow = 0 ∧ e1.overflow = 0 ∧
       e0.port = (⟨0,1,0,-1,true⟩ : State) ∧ e1.port = e0.port ∧
       e0.finish = (⟨0,0,0,-1,true⟩ : State) ∧ e1.finish = e0.finish ∧
       e0.added = 0 ∧ e1.added = 0 ∧
       e0.leftAdded = 0 ∧ e1.leftAdded = 0 ∧
       e0.rightAdded = 0 ∧ e1.rightAdded = 0 ∧
       e0.bridge = [] ∧ e1.bridge = [] ∧
       a0.right.length = a1.right.length ∧
       b0.right.length = b1.right.length ∧
       centralDefect b0 - 2 * centralDefect a0 = 989901 ∧
       centralDefect b1 - 2 * centralDefect a1 = -8811099) ∧
      ∀ k : Nat,
        (Ready (a0.word k) ∧ stepWord (a0.word k) = b0.word k) ∧
        (Ready (a1.word k) ∧ stepWord (a1.word k) = b1.word k) := by
  refine ⟨capInput [5,5], capOutput [11,10], capInput [9,5], capOutput [9,11],
    edge55, edge95, ?_, ?_⟩
  · refine ⟨rfl, rfl, rfl, rfl, ?_⟩
    decide
  · intro k
    have h0 := motif_edge_sound edge55 k
    have h1 := motif_edge_sound edge95 k
    simpa only [show edge55.added = 0 from rfl,
      show edge95.added = 0 from rfl, Nat.add_zero] using And.intro h0 h1

#print axioms P196.OriginalMotifCarryCoefficient.motif_edge_carry
#print axioms P196.OriginalMotifCarryCoefficient.frame_middle_probe
#print axioms P196.OriginalMotifCarryCoefficient.edge_probe_correction
#print axioms P196.OriginalMotifCarryCoefficient.motif_edge_middle_transport
#print axioms P196.OriginalMotifCarryCoefficient.same_interface_opposite_middle_corrections

end P196.OriginalMotifCarryCoefficient

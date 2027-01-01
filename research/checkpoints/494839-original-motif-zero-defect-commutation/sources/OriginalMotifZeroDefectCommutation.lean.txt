import P196.OriginalMotifGeometricValue

/-!
Bounded reversal equality and literal central-block commutation.
The reversal argument compares the two symmetric doubled words and directly
uses the qualified ReverseAddInverse.symmetric_value_injective theorem.
No new carry induction, finite table, or actual recurrence is introduced.
The three coefficientValue adapters below are literal local reuse from
OriginalMotifGeometricValue, source 6a039101006590557ca5d80bf482deac4719b377.
They are not imported private declarations.
SOURCE_ONLY_UNCOMPILED. The original right cap and true Option center remain.
-/
namespace P196.OriginalMotifZeroDefectCommutation

open DecimalDigits
open Agent107.FoldedTransducer
open Agent104.DFASafety.FinitePrefixCertificate
open P196.OriginalArithmeticGuard (V)
open P196.OriginalMotifCertificate
open P196.OriginalMotifGeometricValue

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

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

private theorem getD_in_range (xs : List Nat) (i : Nat) (hi : i < xs.length) :
    xs.getD i 0 = xs[i] := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi,
    Option.getD_some]

private theorem getD_bound (xs : List Nat)
    (hb : ∀ q ∈ xs, q ≤ 18) (i : Nat) (hi : i < xs.length) :
    xs.getD i 0 ≤ 18 := by
  rw [getD_in_range xs i hi]
  exact hb _ (List.mem_iff_getElem.mpr ⟨i, hi, rfl⟩)

private theorem getD_symmetric (xs : List Nat)
    (hs : xs.reverse = xs) (i : Nat) (hi : i < xs.length) :
    xs.getD i 0 = xs.getD (xs.length - 1 - i) 0 := by
  have hir : i < xs.reverse.length := by
    simpa only [List.length_reverse] using hi
  have hj : xs.length - 1 - i < xs.length := by omega
  calc
    xs.getD i 0 = xs.reverse.getD i 0 :=
      congrArg (fun ys : List Nat => ys.getD i 0) hs.symm
    _ = xs.reverse[i] := getD_in_range xs.reverse i hir
    _ = xs[xs.length - 1 - i] := List.getElem_reverse hir
    _ = xs.getD (xs.length - 1 - i) 0 :=
      (getD_in_range xs (xs.length - 1 - i) hj).symm

private theorem symmetric_lists_value_injective
    (xs ys : List Nat) (hlen : xs.length = ys.length)
    (hxb : ∀ q ∈ xs, q ≤ 18) (hyb : ∀ q ∈ ys, q ≤ 18)
    (hxs : xs.reverse = xs) (hys : ys.reverse = ys)
    (hv : coefficientValue xs = coefficientValue ys) :
    xs = ys := by
  have hnat : value (fun i => xs.getD i 0) xs.length =
      value (fun i => ys.getD i 0) ys.length := Int.ofNat_inj.mp hv
  have hvalue : value (fun i => xs.getD i 0) xs.length =
      value (fun i => ys.getD i 0) xs.length := by
    simpa only [hlen] using hnat
  have hys' : ∀ i, i < xs.length →
      ys.getD i 0 = ys.getD (xs.length - 1 - i) 0 := by
    intro i hi
    have hj : i < ys.length := by omega
    simpa only [hlen] using getD_symmetric ys hys i hj
  have hd := ReverseAddInverse.symmetric_value_injective
    (fun i => xs.getD i 0) (fun i => ys.getD i 0) xs.length
    (getD_bound xs hxb)
    (fun i hi => getD_bound ys hyb i (by omega))
    (getD_symmetric xs hxs) hys' hvalue
  apply List.ext_getElem hlen
  intro i hi hj
  calc
    xs[i] = xs.getD i 0 := (getD_in_range xs i hi).symm
    _ = ys.getD i 0 := hd i hi
    _ = ys[i] := getD_in_range ys i hj

/-- Bounded coefficient words with equal forward and reversed values are
literally symmetric. The two doubled comparison words are both symmetric. -/
theorem bounded_reverse_value_eq_iff (xs : List Nat)
    (hBound : ∀ q ∈ xs, q ≤ 18) :
    coefficientValue xs = coefficientValue xs.reverse ↔ xs = xs.reverse := by
  constructor
  · intro hv
    let u := xs ++ xs.reverse
    let v := xs.reverse ++ xs
    have huBound : ∀ q ∈ u, q ≤ 18 := by
      intro q hq
      rcases List.mem_append.mp hq with h | h
      · exact hBound q h
      · exact hBound q (List.mem_reverse.mp h)
    have hvBound : ∀ q ∈ v, q ≤ 18 := by
      intro q hq
      rcases List.mem_append.mp hq with h | h
      · exact hBound q (List.mem_reverse.mp h)
      · exact hBound q h
    have huSym : u.reverse = u := by
      simp only [u, List.reverse_append, List.reverse_reverse]
    have hvSym : v.reverse = v := by
      simp only [v, List.reverse_append, List.reverse_reverse]
    have hlen : u.length = v.length := by
      simp only [u, v, List.length_append, List.length_reverse]
    have hvalue : coefficientValue u = coefficientValue v := by
      simp only [u, v, coefficientValue_append, List.length_reverse, hv]
    have huv := symmetric_lists_value_injective u v hlen
      huBound hvBound huSym hvSym hvalue
    apply List.ext_getElem (by simp only [List.length_reverse])
    intro i hi hj
    have hiu : i < u.length := by
      simp only [u, List.length_append, List.length_reverse]
      omega
    have hiv : i < v.length := by
      simp only [v, List.length_append, List.length_reverse]
      omega
    have he := congrArg (fun zs : List Nat => zs.getD i 0) huv
    have he' : u[i] = v[i] := by
      simpa only [getD_in_range u i hiu, getD_in_range v i hiv] using he
    calc
      xs[i] = u[i] := (List.getElem_append_left hi).symm
      _ = v[i] := he'
      _ = xs.reverse[i] := List.getElem_append_left hj
  · intro h
    exact congrArg coefficientValue h

private theorem fullCoefficients_reverse (w : Word) :
    (fullCoefficients w).reverse = fullCoefficients w := by
  have hc : w.center.toList.reverse = w.center.toList := by
    cases w.center <;> rfl
  simp only [fullCoefficients, List.reverse_append, List.reverse_reverse,
    hc, List.append_assoc]

private theorem coefficientValue_full (w : Word) :
    coefficientValue (fullCoefficients w) = (V w : Int) := rfl

private theorem centralDefect_eq_value_sub (f : Frame) :
    centralDefect f =
      coefficientValue
        (f.motif ++ fullCoefficients (⟨f.right, f.center⟩ : Word)) -
      coefficientValue
        (fullCoefficients (⟨f.right, f.center⟩ : Word) ++ f.motif.reverse) := by
  simp only [centralDefect, coefficientValue_append, coefficientValue_full,
    width, Int.sub_mul, Int.one_mul]
  omega

/-- Zero defect is literal commutation with the entire symmetric right-cap
word, under the exact original coefficient bound. -/
theorem centralDefect_zero_iff_commutation (f : Frame)
    (hBound : ∀ q ∈ f.motif ++
      fullCoefficients (⟨f.right, f.center⟩ : Word), q ≤ 18) :
    centralDefect f = 0 ↔
      f.motif ++ fullCoefficients (⟨f.right, f.center⟩ : Word) =
      fullCoefficients (⟨f.right, f.center⟩ : Word) ++ f.motif.reverse := by
  let M := fullCoefficients (⟨f.right, f.center⟩ : Word)
  have hrev : (f.motif ++ M).reverse = M ++ f.motif.reverse := by
    simp only [List.reverse_append, M, fullCoefficients_reverse]
  have hdef : centralDefect f =
      coefficientValue (f.motif ++ M) -
        coefficientValue (M ++ f.motif.reverse) :=
    centralDefect_eq_value_sub f
  constructor
  · intro hz
    have hv : coefficientValue (f.motif ++ M) =
        coefficientValue (M ++ f.motif.reverse) := by omega
    have hs : f.motif ++ M = (f.motif ++ M).reverse :=
      (bounded_reverse_value_eq_iff (f.motif ++ M) hBound).mp
        (by simpa only [hrev] using hv)
    exact hs.trans hrev
  · intro hs
    have hv := congrArg coefficientValue hs
    omega

private theorem ready_member_bound {w : Word} (hr : Ready w)
    (q : Nat) (hq : q ∈ fullCoefficients w) : q ≤ 18 := by
  obtain ⟨i, hi, he⟩ := List.mem_iff_getElem.mp hq
  have hb := hr.2.2.1 ⟨i, hi⟩
  change (fullCoefficients w).getD i 0 ≤ 18 at hb
  rw [getD_in_range (fullCoefficients w) i hi, he] at hb
  exact hb

private theorem central_block_mem (f : Frame) (q : Nat)
    (hq : q ∈ f.motif ++
      fullCoefficients (⟨f.right, f.center⟩ : Word)) :
    q ∈ fullCoefficients (f.word 0) := by
  simp only [Frame.word, motifPower, fullCoefficients, List.append_nil,
    List.mem_append, List.mem_reverse] at hq ⊢
  rcases hq with hB | ((hR | hC) | hR)
  · exact Or.inl (Or.inl (Or.inl (Or.inr hB)))
  · exact Or.inl (Or.inl (Or.inr hR))
  · exact Or.inl (Or.inr hC)
  · exact Or.inl (Or.inl (Or.inr hR))

/-- Every complete original MotifEdge supplies the coefficient bounds itself.
No phase return, actual-orbit entry, or nonempty-motif premise is needed. -/
theorem motif_edge_zero_defect_iff_commutation {a b : Frame}
    (e : MotifEdge a b) :
    centralDefect a = 0 ↔
      a.motif ++ fullCoefficients (⟨a.right, a.center⟩ : Word) =
      fullCoefficients (⟨a.right, a.center⟩ : Word) ++ a.motif.reverse := by
  apply centralDefect_zero_iff_commutation a
  intro q hq
  exact ready_member_bound (motif_edge_sound e 0).1 q
    (central_block_mem a q hq)

#print axioms P196.OriginalMotifZeroDefectCommutation.bounded_reverse_value_eq_iff
#print axioms P196.OriginalMotifZeroDefectCommutation.centralDefect_zero_iff_commutation
#print axioms P196.OriginalMotifZeroDefectCommutation.motif_edge_zero_defect_iff_commutation

end P196.OriginalMotifZeroDefectCommutation
